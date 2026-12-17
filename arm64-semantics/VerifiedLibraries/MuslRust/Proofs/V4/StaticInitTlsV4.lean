/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Generated.StaticInitTlsV4
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.V4.Arm64RulesAlu
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Effects.Hoare
import ProofLib.IPM
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomRules
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering for `static_init_tls` (`init_tlsAtom`)

Kernel-verified (`decide +kernel`) L0 → L1 (`checkMuslAtom` / `checkInitTlsSetup`) and L1 → L2
(`checkRaise`) lowering certificates for `init_tlsAtom` (`static_init_tls` / `__init_tls`, `108`
insns, `16`-byte frame + `80`-byte callee stack):
1. Whole-atom `init_tls_l2` and `init_tls_lower_l2` (`Arm64AbiLowerSoundTermTpidr`),
2. Pre-call setup segment `init_tls_setup_l2` (`+0x00 .. +0x188`, `98` insns across blocks `0..18`,
   stopping right before `adrp+add builtin_tls` / `bl __copy_tls` / `bl __init_tp`) with
   `tpidrOwn`-free lowering `init_tls_setup_reaches_v4` so `tpidrOwn .full oldTp` frames cleanly
   outside the scan/setup segment, and
3. Tail lowering `init_tls_tail_reaches_v4` (`+0x188 .. +0x1a0`: `adrp+add builtin_tls`,
   `bl __copy_tls`, `bl __init_tp` consuming `tpidrOwn .full oldTp`, and V4 epilogue `tbnz`/`ldp`/`ret`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

/-! ## 1. Shared Private Saved-Register Maps -/

private def initTlsSavedInReg : PreservedMap Arm64Loc :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def initTlsSavedSpilled : PreservedMap Arm64Loc :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-16) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

/-! ## 2. Exported Setup-Segment L2 V4 Function -/

public section

/-- Number of environment values pushed by a single V4 `Op` inside `init_tls` block `15`. -/
@[expose] def initTlsBlk15OpDefs : Op → Nat
  | .store _ _ _ | .storeAtm _ _ _ _ | .assert _ => 0
  | .call _ _ _ | .callInd _ _ _ => 0
  | _ => 1

/-- De Bruijn `VarId` of `x1` (`tls_size`, produced by the last `and x1, x1, #-8` at `+0x130`)
    at the end of block `15`. -/
@[expose] def initTlsBlk15X1Var (fn : V4Fn) : VarId :=
  match fn.blocks[15]? with
  | none => 0
  | some blk =>
      let afterLastAnd := blk.ops.reverse.takeWhile fun op =>
        match op with | .pure (.bin .and .w64) _ => false | _ => true
      afterLastAnd.foldl (fun acc op => acc + initTlsBlk15OpDefs op) 0

/-- Patch `init_tls` setup CFG so block `19` (`+0x188`, `builtin_tls` fast path) exits with `.ret []`
    and block `16` (`+0x140`, `SYS_mmap` slow path) exits with `.ret [0]` carrying `x1 = tls_size`. -/
@[expose] def patchInitTlsSetupFn (fn : V4Fn) : V4Fn :=
  let vX1 := initTlsBlk15X1Var fn
  let blks := (fn.blocks.take 19).mapIdx fun i b =>
    if i == 15 then
      match b.term with
      | .condBr c 19 [] 16 [] => { b with term := .condBr c 19 [] 16 [vX1] }
      | _ => b
    else if i == 16 then
      { params := [.int .w64], ops := [], term := .ret [0] }
    else b
  { fn with blocks := blks ++ [{ params := [], ops := [], term := .ret [] }] }

/-- Exported setup-segment L2 V4 CFG for `init_tlsAtom` (`+0x00 .. +0x188`, blocks `0..18`,
    terminating cleanly at block `19` right before `builtin_tls` / `__copy_tls` / `__init_tp`). -/
@[expose] def init_tls_setup_l2 : V4Fn :=
  { init_tls_l2 with
    blocks := init_tls_l2.blocks.take 19 ++ [{ params := [], ops := [], term := .ret [] }] }

/-- Exported dual-exit setup-segment L2 V4 CFG for `init_tlsAtom` (`+0x00 .. +0x188`, blocks `0..18`,
    terminating at block `19` [`+0x188`, `builtin_tls` fast path] with `[]` or at block `16`
    [`+0x140`, `SYS_mmap` slow path] with `[.int .w64 tlsSize]`). -/
@[expose] def init_tls_setup_split_l2 : V4Fn :=
  { init_tls_l2 with
    blocks :=
      init_tls_l2.blocks.take 15 ++
      [{ init_tls_l2.blocks[15]! with term := .condBr 0 19 [] 16 [6] },
       { params := [.int .w64], ops := [], term := .ret [0] }] ++
      (init_tls_l2.blocks.drop 17).take 2 ++
      [{ params := [], ops := [], term := .ret [] }] }

end -- public section

/-! ## 3. Private Whole-Atom Cert 1 + Cert 2 Certificates -/

private def init_tls_setup_l1 : V4Fn :=
  patchInitTlsSetupFn init_tls_l1

private def init_tls_setup_hints : MuslAtomHints :=
  let blks := (init_tls_hints.blocks.take 19).mapIdx fun i bh =>
    if i == 16 then
      { off := 0x140, insnsLen := 0, entryLocs := [(.x 1, 0)], spOff := -16,
        saved := initTlsSavedSpilled, retState := .spilled (-8) .w64,
        freeSlots := [], dead := false }
    else bh
  { init_tls_hints with
    callees := []
    dataRefs := init_tls_hints.dataRefs.take 3
    blocks := blks ++
      [{ off := 0x188, insnsLen := 0, entryLocs := [], spOff := -16,
         saved := initTlsSavedSpilled, retState := .spilled (-8) .w64,
         freeSlots := [], dead := false }] }

private theorem init_tls_setup_cert2 :
    checkRaise .erased init_tls_setup_l1 L2Hints.default init_tls_setup_split_l2 = true := by
  decide +kernel

/-! ## 4. Whole-Atom Lowering (`init_tls_lower_l2`) -/

private def initTlsMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == init_tlsAtom.id && (off == 0x190 || off == 0x194) then none
      else pl.veneerAt id off
    symAddr := fun s =>
      if s == "__copy_tls" then pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)
      else if s == "__init_tp" then pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)
      else pl.symAddr s }

private theorem initTls_relocs_props :
    ∀ r ∈ init_tlsAtom.relocs,
      ((r.kind = .adrGotPage ∨ r.kind = .ld64GotLo12Nc) ∧ r.target = .sym "_DYNAMIC" true) ∨
      ((r.kind = .adrpHi21 ∨ r.kind = .addLo12) ∧
        (r.target = .sym "__default_stacksize" false ∨
         r.target = .atom main_tlsAtomId 0 ∨
         r.target = .sym "__libc" false ∨
         r.target = .atom builtin_tlsAtomId 0)) ∨
      (r.kind = .call26 ∧ r.offset = 0x190 ∧ r.target = .sym "__copy_tls" false ∧ r.addend = 0) ∨
      (r.kind = .call26 ∧ r.offset = 0x194 ∧ r.target = .sym "__init_tp" false ∧ r.addend = 0) := by
  decide

private theorem initTls_pair_mask (off : Nat) :
    (relaxableAdrpAddAt init_tlsAtom off = none ∨ off = 0x188) ∧
    relaxableGotPairAt init_tlsAtom off = none ∧
    relaxableTlsIePairAt init_tlsAtom off = none := by
  cases hrel : relocSiteAt init_tlsAtom.relocs off with
  | none =>
      exact ⟨Or.inl (by unfold relaxableAdrpAddAt; simp [hrel]),
        by unfold relaxableGotPairAt; simp [hrel],
        by unfold relaxableTlsIePairAt; simp [hrel]⟩
  | some r =>
      have ⟨hmem, hoff⟩ := relocSiteAt_some hrel
      subst hoff
      have hAll : ∀ r ∈ init_tlsAtom.relocs,
          (relaxableAdrpAddAt init_tlsAtom r.offset = none ∨ r.offset = 0x188) ∧
          relaxableGotPairAt init_tlsAtom r.offset = none ∧
          relaxableTlsIePairAt init_tlsAtom r.offset = none := by
        decide +kernel
      exact hAll r hmem

private theorem initTls_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt init_tlsAtom.relocs off = some r) :
    singleRelocRealizesWord init_tlsAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord init_tlsAtom.id (initTlsMaskPl pl) pc off w0 wElf0 r := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  subst hoff
  rcases initTls_relocs_props r hmem with ⟨hk, ht⟩ | ⟨hk, ht⟩ | ⟨hk, h190, ht, hadd⟩ | ⟨hk, h194, ht, hadd⟩
  · rcases hk with hk | hk <;>
      simp [singleRelocRealizesWord, hk, ht, initTlsMaskPl]
  · rcases hk with hk | hk <;> rcases ht with ht | ht | ht | ht <;>
      simp [singleRelocRealizesWord, hk, ht, initTlsMaskPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hk, h190, ht, hadd, initTlsMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      LinkPlacement.callTarget]
  · simp [singleRelocRealizesWord, hk, h194, ht, hadd, initTlsMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      LinkPlacement.callTarget]

private theorem initTls_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords init_tlsAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords init_tlsAtom (initTlsMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
      simp only [codeAtomRealizesWords]
      cases h : relocSiteAt init_tlsAtom.relocs off with
      | none => rfl
      | some r => exact initTls_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
      have ⟨ha, hg, ht⟩ := initTls_pair_mask off
      rcases ha with ha | rfl
      · simp only [codeAtomRealizesWords, ha, hg, ht]
        congr 1
        · cases h : relocSiteAt init_tlsAtom.relocs off with
          | none => rfl
          | some r => exact initTls_singleReloc_mask pl _ off _ _ h
        · exact initTls_realizesWords_mask pl base (k' + 1) (off + 4) _ _
      · have hpair : relaxableAdrpAddAt init_tlsAtom 0x188 =
            some (0#32, { offset := 0x188, kind := .adrpHi21, target := .atom builtin_tlsAtomId 0, addend := 0 }) := by
          decide
        simp only [codeAtomRealizesWords, hpair, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase, initTlsMaskPl]
        congr 1
        exact initTls_realizesWords_mask pl base k' (0x188 + 8) _ _

private theorem initTls_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded init_tlsAtom pl ⊢ CodeAtomLoaded init_tlsAtom (initTlsMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold codeAtomRealizesSlice at hreal ⊢
  simpa [initTlsMaskPl, initTls_realizesWords_mask pl (pl.atomAddr init_tlsAtom.id)] using hreal

private theorem initTls_veneers_mask (pl : LinkPlacement) :
    emp ⊢ AtomVeneersLoaded init_tlsAtom (initTlsMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  rcases initTls_relocs_props r hr with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, h190, _, _⟩ | ⟨_, h194, _, _⟩
  · rcases hk with hk | hk <;> rcases hkind with h1 | h1 <;> rw [hk] at h1 <;> cases h1
  · rcases hk with hk | hk <;> rcases hkind with h1 | h1 <;> rw [hk] at h1 <;> cases h1
  · simp [initTlsMaskPl, h190]
  · simp [initTlsMaskPl, h194]

public section

/-- Placement-generic whole-atom V4 lowering theorem (L0 → L1 → L2) for `init_tlsAtom`. -/
theorem init_tls_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hStackSz : envCtx.symAddr 2 = pl.symAddr "__default_stacksize")
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hBuiltinTls : envCtx.symAddr 5 = pl.atomAddr builtin_tlsAtomId)
    (hDyn : envCtx.symAddr 6 = pl.symAddr "_DYNAMIC")
    (hDynPage : envCtx.symAddr 7 = Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true)))
    (hCopy : ∀ spec, envCtx.calls 0 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
        (V4CallSpec.toCallSpec (CallSig.c 1 1 80 .sysv) spec))
    (hInitTp : ∀ spec, envCtx.calls 1 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr init_tlsAtom.id) ctx envCtx
      cc1_0 96 .sysv init_tls_l2 := by
  have hCode' : ctx ⊢ CodeAtomLoaded init_tlsAtom (initTlsMaskPl pl) :=
    Entails.trans hCode (initTls_codeAtom_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded init_tlsAtom (initTlsMaskPl pl) :=
    Entails.trans (affine_elim ctx) (initTls_veneers_mask pl)
  have hLower1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr init_tlsAtom.id) ctx envCtx
      cc1_0 96 .sysv init_tls_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit init_tlsAtom (initTlsMaskPl pl) ctx muslCcTable
      cc1_0 init_tls_hints init_tls_l1 envCtx rfl (fun _ h => h) hCode' hVen' init_tls_cert1
      (by
        intro d calleeCc sig spec hd hcc hsig hcall
        simp only [init_tls_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
          rw [callConvToCallSig?_cc1_1] at hsig
          injection hsig with hsigEq; subst hsigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, initTlsMaskPl]
              using hCopy spec hcall⟩
        · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
          rw [callConvToCallSig?_cc1_1] at hsig
          injection hsig with hsigEq; subst hsigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, initTlsMaskPl]
              using hInitTp spec hcall⟩)
      (hDataRefs := by
        intro desc hd
        simp only [init_tls_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, initTlsMaskPl, hStackSz]
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, initTlsMaskPl, hMainTls]; rfl
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, initTlsMaskPl, hLibc]
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, initTlsMaskPl, hBuiltinTls]; rfl)
      (hGotRefs := by
        intro desc hd
        simp only [init_tls_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        refine ⟨?_, ?_, ?_⟩
        · simp [LinkPlacement.targetBase, initTlsMaskPl, hDyn]
        · simp [initTlsMaskPl, hDynPage]
        · exact Entails.trans hGot (GotSlotFrozen.transport rfl
            (by simp [LinkPlacement.targetBase, initTlsMaskPl])))
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_tls_l2 init_tls_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_tls_l1 init_tls_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default]) init_tls_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := init_tls_l1) rfl (Entails.refl _) hRef hLower1

end -- public section

/-! ## 5. Setup-Segment Cert 1 + Lowering (`+0x00 .. +0x188`, Blocks `0..18`) -/

private theorem findArm64MemExtInsnSplitAux_sound (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState) :
    ∀ (revPref rest ops1 ops2 : List Op),
      findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref rest = some (st', ops1, ops2) →
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧
        revPref.reverse ++ rest = ops1 ++ ops2
  | revPref, [], ops1, ops2, h => by
      simp only [findArm64MemExtInsnSplitAux] at h
      cases hChk : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | none => simp [hChk] at h
      | some st1 =>
          simp only [hChk] at h
          cases h
          exact ⟨hChk, by simp⟩
  | revPref, op :: more, ops1, ops2, h => by
      simp only [findArm64MemExtInsnSplitAux] at h
      cases hChk : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | some st1 =>
          simp only [hChk] at h
          cases h
          exact ⟨hChk, rfl⟩
      | none =>
          simp only [hChk] at h
          have ⟨h1, h2⟩ := findArm64MemExtInsnSplitAux_sound cc localBaseOff? insn st st'
            (op :: revPref) more ops1 ops2 h
          exact ⟨h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩

private theorem findArm64MemExtInsnSplit_sound (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64MemExtInsnSplit cc localBaseOff? insn st ops = some (st', ops1, ops2)) :
    checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧ ops = ops1 ++ ops2 :=
  findArm64MemExtInsnSplitAux_sound cc localBaseOff? insn st st' [] ops ops1 ops2 h

private theorem checkArm64Insn_pcIrrel (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hIrrel : insnPcIrrel insn = true) :
    checkArm64Insn lm cc 0#64 insn st ops = checkArm64Insn lm cc pc insn st ops := by
  unfold checkArm64Insn
  cases checkArm64AluInsn lm cc insn st ops with
  | some _ => rfl
  | none =>
      cases checkArm64FlagsInsn lm cc insn st ops with
      | some _ => rfl
      | none =>
          cases insn with
          | adr _ _ _ => simp [insnPcIrrel] at hIrrel
          | stp w _ _ _ => cases w <;> rfl
          | addSubImm w _ rd rn _ _ => cases w <;> cases rd <;> cases rn <;> rfl
          | ldarStlr _ isLoad _ _ => cases isLoad <;> rfl
          | _ => rfl

private def setupMcfg (base : BitVec 64) : MachCFG Instr :=
  { entry := 0
    blocks := init_tls_setup_hints.blocks.map fun h =>
      { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] } }

private theorem setupMcfg_getElem? (base : BitVec 64) (tgt : BlockId) :
    (setupMcfg base).blocks[tgt]? =
      (init_tls_setup_hints.blocks[tgt]?).map
        (fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] }) := by
  simp [setupMcfg]

private theorem setupBranchTarget_shiftBase (base : BitVec 64)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState) (expectedOff : BitVec 64)
    (tgt : BlockId) (argVars : List VarId)
    (h : checkBranchTarget (setupMcfg 0#64) entryLocs blkSpOff blkSaved blkRetState
      locMap st expectedOff tgt argVars = true) :
    checkBranchTarget (setupMcfg base) entryLocs blkSpOff blkSaved blkRetState
      locMap st (base + expectedOff) tgt argVars = true := by
  simp only [checkBranchTarget, setupMcfg_getElem?] at h ⊢
  cases hGet : init_tls_setup_hints.blocks[tgt]? with
  | none => rw [hGet] at h; simp at h
  | some bh =>
      rw [hGet] at h
      simp only [Option.map_some, BitVec.zero_add, Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨⟨⟨⟨?_, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
      rw [h.1.1.1.1]

private theorem setupFallthrough_shiftBase (base : BitVec 64)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (nextOff : BitVec 64) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Fallthrough (setupMcfg 0#64) entryLocs blkSpOff blkSaved blkRetState
      nextOff st ops term = true) :
    checkArm64Fallthrough (setupMcfg base) entryLocs blkSpOff blkSaved blkRetState
      (base + nextOff) st ops term = true := by
  cases ops with
  | cons _ _ => simp [checkArm64Fallthrough] at h
  | nil =>
      cases term with
      | br tgt args =>
          simp only [checkArm64Fallthrough] at h ⊢
          exact setupBranchTarget_shiftBase base entryLocs blkSpOff blkSaved blkRetState
            st.locMap st nextOff tgt args h
      | _ => simp [checkArm64Fallthrough] at h

private theorem setupTerm_shiftBase (base : BitVec 64)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (offBv : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Term cc1_0 (setupMcfg 0#64) entryLocs blkSpOff blkSaved blkRetState
      offBv insn st ops term = true) :
    checkArm64Term cc1_0 (setupMcfg base) entryLocs blkSpOff blkSaved blkRetState
      (base + offBv) insn st ops term = true := by
  cases term with
  | unreachable =>
      cases insn with
      | system isHalt imm =>
          cases isHalt with
          | true => cases ops <;> exact h
          | false =>
              by_cases himm : imm = 0#16
              · subst himm; cases ops <;> exact h
              · cases ops with
                | nil => exact h
                | cons _ _ => simp [checkArm64Term, himm] at h
      | _ => cases ops <;> exact h
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | switch _ _ _ =>
      cases insn with
      | ret rn => cases rn <;> cases ops <;> exact h
      | system isHalt imm => cases isHalt <;> cases ops <;> simp [checkArm64Term] at h ⊢
      | _ => cases ops <;> exact h
  | br tgt argVars =>
      cases ops with
      | cons _ _ =>
          cases insn with
          | system isHalt imm => cases isHalt <;> simp [checkArm64Term] at h ⊢
          | _ => exact h
      | nil =>
          cases insn with
          | b offset =>
              simp only [checkArm64Term] at h ⊢
              rw [BitVec.add_assoc]
              exact setupBranchTarget_shiftBase base entryLocs blkSpOff blkSaved blkRetState
                st.locMap st (offBv + offset) tgt argVars h
          | _ => exact h
  | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      cases insn with
      | bCond cond offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64CondOps cond st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact setupBranchTarget_shiftBase base entryLocs blkSpOff blkSaved blkRetState
                  _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact setupBranchTarget_shiftBase base entryLocs blkSpOff blkSaved blkRetState
                  _ st _ elseBlk elseArgs h.2
      | cbz w isNZ rt offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64CbzOps w isNZ rt st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact setupBranchTarget_shiftBase base entryLocs blkSpOff blkSaved blkRetState
                  _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact setupBranchTarget_shiftBase base entryLocs blkSpOff blkSaved blkRetState
                  _ st _ elseBlk elseArgs h.2
      | tbz w isNZ rt bitPos offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64TbzOps isNZ rt bitPos st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact setupBranchTarget_shiftBase base entryLocs blkSpOff blkSaved blkRetState
                  _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact setupBranchTarget_shiftBase base entryLocs blkSpOff blkSaved blkRetState
                  _ st _ elseBlk elseArgs h.2
      | _ => simp [checkArm64Term] at h

private def setupEntryLocs (b : BlockId) : LocMap Arm64Loc :=
  (init_tls_setup_hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
private def setupBlkSpOff (b : BlockId) : Int :=
  (init_tls_setup_hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
private def setupBlkSaved (b : BlockId) : PreservedMap Arm64Loc :=
  (init_tls_setup_hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
private def setupBlkRetState (b : BlockId) : SavedLocState :=
  (init_tls_setup_hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg

private def checkSetupTermSpilled (spilled : Bool) (term : Term) : Bool :=
  match term with
  | .br tgt _ =>
      match init_tls_setup_hints.blocks[tgt]? with
      | some bh => spilled && bh.freeSlots.isEmpty
      | none => false
  | .condBr _ t _ e _ =>
      match init_tls_setup_hints.blocks[t]?, init_tls_setup_hints.blocks[e]? with
      | some bht, some bhe => spilled && bht.freeSlots.isEmpty && bhe.freeSlots.isEmpty
      | _, _ => false
  | .unreachable => true
  | _ => false

private def checkSetupBlockInsns (term : Term) :
    Nat → Nat → Arm64StepState → Bool → List Op → Bool
  | 0, curOff, st, spilled, remOps =>
      checkArm64Fallthrough (setupMcfg 0#64) setupEntryLocs setupBlkSpOff setupBlkSaved
        setupBlkRetState (BitVec.ofNat 64 curOff) st remOps term &&
      checkSetupTermSpilled spilled term
  | n + 1, curOff, st, spilled, remOps =>
      match relocSiteAt init_tlsAtom.relocs curOff with
      | some _ =>
          if !spilled then false
          else match checkMuslAtomSingleAdrp init_tlsAtom cc1_0 init_tls_setup_hints curOff st remOps with
          | some (st', opsRest) => checkSetupBlockInsns term n (curOff + 4) st' true opsRest
          | none =>
            match checkMuslAtomSingleAdrpGot init_tlsAtom cc1_0 init_tls_setup_hints curOff st remOps with
            | some (st', opsRest) => checkSetupBlockInsns term n (curOff + 4) st' true opsRest
            | none =>
              match checkMuslAtomSingleAddLo12 init_tlsAtom cc1_0 init_tls_setup_hints curOff st remOps with
              | some (st', opsRest) => checkSetupBlockInsns term n (curOff + 4) st' true opsRest
              | none =>
                match checkMuslAtomSingleGotLdr init_tlsAtom cc1_0 init_tls_setup_hints curOff st remOps with
                | some (st', opsRest) => checkSetupBlockInsns term n (curOff + 4) st' true opsRest
                | none => false
      | none =>
          if decide (curOff % 4 = 0) && decide (curOff + 4 ≤ init_tlsAtom.bytes.length) then
            match Arm64.decode (word32OfBytesLE init_tlsAtom.bytes curOff) with
            | none => false
            | some insn =>
                if n == 0 &&
                    checkArm64Term cc1_0 (setupMcfg 0#64) setupEntryLocs setupBlkSpOff
                      setupBlkSaved setupBlkRetState (BitVec.ofNat 64 curOff) insn st remOps term &&
                    checkSetupTermSpilled spilled term then
                  true
                else
                  match checkArm64PrologueStpSpill cc1_0 insn st with
                  | some (eaOff, st') =>
                      (!spilled) && (eaOff == -16) && (st.spOffset % 16 == 0) &&
                        checkSetupBlockInsns term n (curOff + 4) st' true remOps
                  | none =>
                      if insnPcIrrel insn then
                        match findArm64InsnSplit .erased cc1_0 0#64 insn st remOps with
                        | some (st', _, opsRest) =>
                            checkSetupBlockInsns term n (curOff + 4) st' spilled opsRest
                        | none =>
                            match findArm64MemExtInsnSplit cc1_0
                                (some (frameChunksLocalBaseOff 16 [.saved, .saved])) insn st remOps with
                            | some (st', _, opsRest) =>
                                checkSetupBlockInsns term n (curOff + 4) st' spilled opsRest
                            | none => false
                      else false
          else false

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_emp : arm64V4Arch.logic.emp = emp := rfl
private theorem v4_pers (P : SepProp) : arm64V4Arch.logic.pers P = □ P := rfl

private theorem checkSetupTermSpilled_jump {spilled : Bool} {term : Term} {tgt : BlockId}
    {bh : Arm64AtomBlockHint}
    (hChk : checkSetupTermSpilled spilled term = true)
    (hMem : tgt ∈ termTargets term)
    (hBh : init_tls_setup_hints.blocks[tgt]? = some bh) :
    bh.freeSlots.isEmpty = true := by
  cases term with
  | br t _ =>
      simp only [termTargets, List.mem_singleton] at hMem
      subst hMem
      simp only [checkSetupTermSpilled, hBh, Bool.and_eq_true] at hChk
      exact hChk.2
  | condBr _ t _ e _ =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      simp only [checkSetupTermSpilled] at hChk
      cases hgt : init_tls_setup_hints.blocks[t]? with
      | none => simp [hgt] at hChk
      | some bht =>
          cases hge : init_tls_setup_hints.blocks[e]? with
          | none => simp [hgt, hge] at hChk
          | some bhe =>
              simp only [hgt, hge, Bool.and_eq_true] at hChk
              rcases hMem with rfl | rfl
              · rw [hgt] at hBh; injection hBh with hEq; subst hEq; exact hChk.1.2
              · rw [hge] at hBh; injection hBh with hEq; subst hEq; exact hChk.2
  | switch _ _ _ => simp [checkSetupTermSpilled] at hChk
  | _ => simp [termTargets] at hMem

private def checkSetupBlock (h : Arm64AtomBlockHint) (blk : V4Block) : Bool :=
  if h.dead then
    h.insnsLen == 0 && blk.ops.isEmpty &&
      (match blk.term with | .unreachable => true | _ => false)
  else
    match blk.term with
    | .ret [] =>
        h.off == 0x188 && h.insnsLen == 0 && blk.ops.isEmpty
    | .ret [0] =>
        h.off == 0x140 && h.insnsLen == 0 && blk.ops.isEmpty
    | _ =>
        checkSetupBlockInsns blk.term h.insnsLen h.off
          { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
            retState := h.retState, spills := [] }
          h.freeSlots.isEmpty blk.ops

private def checkSetupBlocksAux : List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs => checkSetupBlock h b && checkSetupBlocksAux hs bs
  | _, _ => false

private theorem init_tls_setup_cert1 :
    checkSetupBlocksAux init_tls_setup_hints.blocks init_tls_setup_l1.blocks = true := by
  decide +kernel

private theorem init_tls_setup_block_of_off_0x188 :
    ∀ (b : BlockId) (bh : Arm64AtomBlockHint),
      init_tls_setup_hints.blocks[b]? = some bh → bh.off = 0x188 →
      bh = { off := 0x188, insnsLen := 0, entryLocs := [], spOff := -16,
             saved := initTlsSavedSpilled, retState := .spilled (-8) .w64,
             freeSlots := [], dead := false } := by
  intro b bh hBh hOff
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
      simp [init_tls_setup_hints, init_tls_hints] at hBh; subst hBh; simp at hOff
  | 19 =>
      simp [init_tls_setup_hints, init_tls_hints] at hBh; exact hBh.symm
  | n + 20 =>
      simp [init_tls_setup_hints, init_tls_hints] at hBh

private theorem init_tls_setup_block_of_off_0x140 :
    ∀ (b : BlockId) (bh : Arm64AtomBlockHint),
      init_tls_setup_hints.blocks[b]? = some bh → bh.off = 0x140 →
      bh = { off := 0x140, insnsLen := 0, entryLocs := [(.x 1, 0)], spOff := -16,
             saved := initTlsSavedSpilled, retState := .spilled (-8) .w64,
             freeSlots := [], dead := false } := by
  intro b bh hBh hOff
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 17 | 18 | 19 =>
      simp [init_tls_setup_hints, init_tls_hints] at hBh; subst hBh; simp at hOff
  | 16 =>
      simp [init_tls_setup_hints, init_tls_hints] at hBh; exact hBh.symm
  | n + 20 =>
      simp [init_tls_setup_hints, init_tls_hints] at hBh

private theorem checkSetupBlocksAux_getElem? :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block) (idx : Nat)
      (h : Arm64AtomBlockHint) (b : V4Block),
      checkSetupBlocksAux hs bs = true →
      hs[idx]? = some h → bs[idx]? = some b →
      checkSetupBlock h b = true
  | [], _, _, _, _, _, hh, _ => by simp at hh
  | _, [], _, _, _, _, _, hb => by simp at hb
  | h0 :: hs, b0 :: bs, 0, h, b, hchk, hh, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hh hb
      subst hh; subst hb
      simp only [checkSetupBlocksAux, Bool.and_eq_true] at hchk
      exact hchk.1
  | h0 :: hs, b0 :: bs, idx + 1, h, b, hchk, hh, hb => by
      simp only [List.getElem?_cons_succ] at hh hb
      simp only [checkSetupBlocksAux, Bool.and_eq_true] at hchk
      exact checkSetupBlocksAux_getElem? hs bs idx h b hchk.2 hh hb

private def setupSpillRes (sp0 : BitVec 64) (spilled : Bool) : SepProp :=
  if spilled then emp else ptsToUninit (sp0 + intToBv64 (-16)) 8 ∗ ptsToUninit (sp0 + intToBv64 (-8)) 8

private def checkNoBadSvcAux : Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | k + 1, bs =>
      (match Arm64.decode (word32OfBytesLE bs 0) with
       | some (.system false 0#16) => word32OfBytesLE bs 0 == AtomSep.svc0InstrWord
       | _ => true) && checkNoBadSvcAux k (bs.drop 4)

private theorem checkNoBadSvcAux_ok : checkNoBadSvcAux 108 init_tlsAtom.bytes = true := by
  decide +kernel

private theorem word32OfBytesLE_drop_add (bs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE bs (off + 4) = word32OfBytesLE (bs.drop 4) off := by
  unfold word32OfBytesLE
  simp [List.getD, List.getElem?_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem checkNoBadSvcAux_get : ∀ (n k : Nat) (bs : List (BitVec 8)),
    k < n → checkNoBadSvcAux n bs = true →
    Arm64.decode (word32OfBytesLE bs (4 * k)) = some (.system false 0#16) →
    word32OfBytesLE bs (4 * k) = AtomSep.svc0InstrWord
  | 0, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | n + 1, 0, bs, _, hchk, hdec => by
      simp only [checkNoBadSvcAux, Bool.and_eq_true] at hchk
      have h1 := hchk.1
      rw [show (4 * 0 : Nat) = 0 from rfl] at hdec ⊢
      rw [hdec] at h1
      exact beq_iff_eq.mp h1
  | n + 1, k + 1, bs, hlt, hchk, hdec => by
      simp only [checkNoBadSvcAux, Bool.and_eq_true] at hchk
      have hdrop : word32OfBytesLE bs (4 * (k + 1)) = word32OfBytesLE (bs.drop 4) (4 * k) := by
        rw [show 4 * (k + 1) = 4 * k + 4 by omega, word32OfBytesLE_drop_add]
      rw [hdrop] at hdec ⊢
      exact checkNoBadSvcAux_get n k (bs.drop 4) (by omega) hchk.2 hdec

private theorem setup_codeAtomLoaded_decoded {pl : LinkPlacement} {off : Nat} {insn : Instr}
    (hAl : off % 4 = 0) (hBnd : off + 4 ≤ init_tlsAtom.bytes.length)
    (hNone : relocSiteAt init_tlsAtom.relocs off = none)
    (hDec : Arm64.decode (word32OfBytesLE init_tlsAtom.bytes off) = some insn) :
    CodeAtomLoaded init_tlsAtom pl ⊢
      arm64DecodedAt (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 off) insn := by
  have hAtomAl : Nat.max init_tlsAtom.align 4 % 4 = 0 := by decide
  refine Entails.trans (codeAtomLoaded_word_noReloc hAl hBnd hNone hAtomAl) ?_
  refine pure_sepConj_elim_left fun hPcAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE init_tlsAtom.bytes off))
  refine pure_sepConj_intro_left ⟨hPcAl, hDec, fun hSvc => ?_⟩ Entails.rfl
  subst hSvc
  have hLen : init_tlsAtom.bytes.length = 432 := by decide +kernel
  have heq : 4 * (off / 4) = off := by omega
  rw [← heq] at hDec ⊢
  exact checkNoBadSvcAux_get 108 (off / 4) init_tlsAtom.bytes (by omega) checkNoBadSvcAux_ok hDec

private theorem setup_l1Ctx_dup_step {ctx : SepProp} {pc : BitVec 64} {insn : Instr}
    (hCode : ctx ⊢ arm64DecodedAt pc insn) :
    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) := by
  dsimp only [l1Ctx]
  have hDup : (□ (effErased ∗ ctx)) ⊢
      (□ (effErased ∗ ctx) ∗ □ (effErased ∗ ctx) ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) := by
    have h1 := Entails.of_eq (pers_dup (□ (effErased ∗ ctx)))
    have h2 : (□ (effErased ∗ ctx)) ⊢ (□ (effErased ∗ ctx) ∗ (effErased ∗ ctx)) :=
      Entails.trans h1 (sepConj_mono (Entails.refl _) (pers_elim _))
    have h3 : (effErased ∗ ctx) ⊢ (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) :=
      sepConj_mono effErased_to_channels hCode
    exact Entails.trans h1 (sepConj_mono (Entails.refl _) (Entails.trans h2 (sepConj_mono (Entails.refl _) h3)))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ (effErased ∗ ctx) ∗ □ (effErased ∗ ctx) ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) ∗ emp) ⊢
    ((□ (effErased ∗ ctx) ∗ emp) ∗ (□ (effErased ∗ ctx) ∗ emp) ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn)
  sep_perm

private theorem setup_sp_aligned {sp0 : BitVec 64} (hSpAl : sp0.toNat % 16 = 0)
    {off : Int} (hOff : off % 16 = 0) :
    ((sp0 + intToBv64 off) &&& 0xf#64) == 0#64 := by
  have hToNat : (sp0 + intToBv64 off).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]
    unfold intToBv64
    change (sp0.toNat + (off % (2 ^ 64 : Int)).toNat) % 2 ^ 64 % 16 = 0
    omega
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (sp0 + intToBv64 off).toNat &&& 15 = 0
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact hToNat

private theorem setupBlockInsns_sound
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (rb0 : MachineRegs) (tp : BitVec 64) (fs : FrameState Arm64Loc)
    (blkId : BlockId) (term : Term)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (cont : BitVec 64 → SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ init_tls_setup_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ init_tls_setup_hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hFsSp : fs.entrySp = rb0.sp)
    (hFsAb : fs.ab 0 = fs.entrySp + intToBv64 (frameChunksLocalBaseOff 16 [.saved, .saved]))
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      init_tls_setup_hints.blocks[tgt]? = some bh →
      bh.freeSlots.isEmpty = true →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs.withSpOffset bh.spOff)
          bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 bh.off) cont) :
    ∀ (count curOff : Nat) (st : Arm64StepState) (spilled : Bool) (remOps : List Op)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      checkSetupBlockInsns term count curOff st spilled remOps = true →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        setupSpillRes rb0.sp spilled ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env (fun env' =>
            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 curOff) cont := by
  let base := pl.atomAddr init_tlsAtom.id
  let mcfg := setupMcfg base
  have hAtomAl : Nat.max init_tlsAtom.align 4 % 4 = 0 := by decide
  intro count
  induction count with
  | zero =>
      intro curOff st spilled remOps env tr s hChk
      simp only [checkSetupBlockInsns, Bool.and_eq_true] at hChk
      rcases hChk with ⟨hFall0, hSpillChk⟩
      have hFall := setupFallthrough_shiftBase base setupEntryLocs setupBlkSpOff setupBlkSaved
        setupBlkRetState (BitVec.ofNat 64 curOff) st remOps term hFall0
      have hSpilledTrue : spilled = true := by
        cases term <;> simp [checkSetupTermSpilled] at hSpillChk
        · rename_i tgt _; cases hg : init_tls_setup_hints.blocks[tgt]? <;> simp [hg] at hSpillChk
          exact hSpillChk.1
        · rename_i _ t _ e _
          cases hgt : init_tls_setup_hints.blocks[t]? <;> cases hge : init_tls_setup_hints.blocks[e]? <;>
            simp [hgt, hge] at hSpillChk
          exact hSpillChk.1.1
        · cases remOps <;> simp [checkArm64Fallthrough] at hFall0
      subst hSpilledTrue
      have hSim := checkArm64Fallthrough_sound .erased (effErased ∗ ctx) cc1_0 mcfg
        setupEntryLocs setupBlkSpOff setupBlkSaved setupBlkRetState blkId (base + BitVec.ofNat 64 curOff)
        st remOps term hFall envCtx { tlsBase := tp } fs post tailPost
        (fun out _ => onExit out) jump cont env tr s
        (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
          rw [setupMcfg_getElem?, Option.map_eq_some_iff] at hMb
          rcases hMb with ⟨bh, hBh, rfl⟩
          have hFsEmpty : bh.freeSlots.isEmpty = true :=
            checkSetupTermSpilled_jump hSpillChk hMem hBh
          have hE : setupEntryLocs tgt = bh.entryLocs := by simp [setupEntryLocs, hBh]
          have hS : setupBlkSpOff tgt = bh.spOff := by simp [setupBlkSpOff, hBh]
          have hV : setupBlkSaved tgt = bh.saved := by simp [setupBlkSaved, hBh]
          have hR : setupBlkRetState tgt = bh.retState := by simp [setupBlkRetState, hBh]
          rw [hE, hS, hV, hR]
          exact hJump tgt tgtArgs bh tr' s' hBh hFsEmpty)
      simp only [arm64L0Machine_wpAtEff_eq] at hSim
      refine Entails.trans ?_ hSim
      dsimp only [setupSpillRes]
      sep_perm
  | succ n ih =>
      intro curOff st spilled remOps env tr s hChk
      have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
      let termK : List Val → SepProp := fun env' =>
        wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'
      unfold checkSetupBlockInsns at hChk
      cases hRel : relocSiteAt init_tlsAtom.relocs curOff with
      | some r =>
          simp only [hRel] at hChk
          cases spilled with
          | false => simp at hChk
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
            have hClean : (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs.withSpOffset st.spOffset)
                  st.locMap st.savedMap st.retState env tr s ∗
                setupSpillRes rb0.sp true ∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  remOps env termK) ⊢
                (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    remOps env termK) := by
              simp only [setupSpillRes, ↓reduceIte]; sep_perm
            refine Entails.trans hClean ?_
            cases hAdrp : checkMuslAtomSingleAdrp init_tlsAtom cc1_0 init_tls_setup_hints curOff st remOps with
            | some res =>
                rcases res with ⟨st', opsRest⟩
                simp only [hAdrp] at hChk
                exact checkMuslAtomSingleAdrp_step hAtomAl hCode hDataRefs hAdrp
                  (fun s' env' => by
                    rw [hNextPc]
                    refine Entails.trans ?_ (ih (curOff + 4) st' true opsRest env' tr s' hChk)
                    simp only [setupSpillRes, ↓reduceIte, termK]; sep_perm)
            | none =>
              simp only [hAdrp] at hChk
              cases hAdrpGot : checkMuslAtomSingleAdrpGot init_tlsAtom cc1_0 init_tls_setup_hints curOff st remOps with
              | some res =>
                  rcases res with ⟨st', opsRest⟩
                  simp only [hAdrpGot] at hChk
                  exact checkMuslAtomSingleAdrpGot_step hAtomAl hCode hGotRefs hAdrpGot
                    (fun s' env' => by
                      rw [hNextPc]
                      refine Entails.trans ?_ (ih (curOff + 4) st' true opsRest env' tr s' hChk)
                      simp only [setupSpillRes, ↓reduceIte, termK]; sep_perm)
              | none =>
                simp only [hAdrpGot] at hChk
                cases hAddLo : checkMuslAtomSingleAddLo12 init_tlsAtom cc1_0 init_tls_setup_hints curOff st remOps with
                | some res =>
                    rcases res with ⟨st', opsRest⟩
                    simp only [hAddLo] at hChk
                    exact checkMuslAtomSingleAddLo12_step hAtomAl hCode hDataRefs hAddLo
                      (fun s' env' => by
                        rw [hNextPc]
                        refine Entails.trans ?_ (ih (curOff + 4) st' true opsRest env' tr s' hChk)
                        simp only [setupSpillRes, ↓reduceIte, termK]; sep_perm)
                | none =>
                  simp only [hAddLo] at hChk
                  cases hGotLdr : checkMuslAtomSingleGotLdr init_tlsAtom cc1_0 init_tls_setup_hints curOff st remOps with
                  | some res =>
                      rcases res with ⟨st', opsRest⟩
                      simp only [hGotLdr] at hChk
                      exact checkMuslAtomSingleGotLdr_step hAtomAl hCode hGotRefs hGotLdr
                        (fun s' env' => by
                          rw [hNextPc]
                          refine Entails.trans ?_ (ih (curOff + 4) st' true opsRest env' tr s' hChk)
                          simp only [setupSpillRes, ↓reduceIte, termK]; sep_perm)
                  | none => simp only [hGotLdr] at hChk; cases hChk
      | none =>
          simp only [hRel] at hChk
          split at hChk
          · rename_i hOffOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hOffOk
            rcases hOffOk with ⟨hOffAl, hOffBnd⟩
            cases hDec : Arm64.decode (word32OfBytesLE init_tlsAtom.bytes curOff) with
            | none => simp [hDec] at hChk
            | some insn =>
                simp only [hDec] at hChk
                have hCodeAt : ctx ⊢ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn :=
                  Entails.trans hCode (setup_codeAtomLoaded_decoded hOffAl hOffBnd hRel hDec)
                split at hChk
                · rename_i hTermAll
                  simp only [Bool.and_eq_true, beq_iff_eq] at hTermAll
                  rcases hTermAll with ⟨⟨hN0, hTerm0⟩, hSpillChk⟩
                  subst hN0
                  have hTerm := setupTerm_shiftBase base setupEntryLocs setupBlkSpOff setupBlkSaved
                    setupBlkRetState (BitVec.ofNat 64 curOff) insn st remOps term hTerm0
                  have hNoExit : ∀ env',
                      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env' =
                      wpTerm arm64V4Arch .erased envCtx blkId jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) term env' := by
                    intro env'
                    cases term <;> simp [checkSetupTermSpilled] at hSpillChk <;> rfl
                  have hSim := checkArm64Term_sound .erased (effErased ∗ ctx) cc1_0 mcfg
                    setupEntryLocs setupBlkSpOff setupBlkSaved setupBlkRetState blkId
                    (base + BitVec.ofNat 64 curOff) insn st remOps term hTerm
                    envCtx { tlsBase := tp } fs (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                    (fun out _ => onExit out) jump cont env tr s
                    (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
                      rw [setupMcfg_getElem?, Option.map_eq_some_iff] at hMb
                      rcases hMb with ⟨bh, hBh, rfl⟩
                      have hFsEmpty : bh.freeSlots.isEmpty = true :=
                        checkSetupTermSpilled_jump hSpillChk hMem hBh
                      have hE : setupEntryLocs tgt = bh.entryLocs := by simp [setupEntryLocs, hBh]
                      have hS : setupBlkSpOff tgt = bh.spOff := by simp [setupBlkSpOff, hBh]
                      have hV : setupBlkSaved tgt = bh.saved := by simp [setupBlkSaved, hBh]
                      have hR : setupBlkRetState tgt = bh.retState := by simp [setupBlkRetState, hBh]
                      rw [hE, hS, hV, hR]
                      exact hJump tgt tgtArgs bh tr' s' hBh hFsEmpty)
                    (fun _ => by
                      simp only [L1ExitRel, L1TailRel]
                      refine sepOr_elim ?_ ?_
                      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
                          pure_sepConj_elim_left fun _ => by
                            simp only [v4_sepConj]
                            exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
                      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
                          pure_sepConj_elim_left fun _ => by
                            simp only [v4_sepConj]
                            exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim))
                  simp only [arm64L0Machine_wpAtEff_eq] at hSim
                  refine Entails.trans (sepConj_mono_left _ (setup_l1Ctx_dup_step hCodeAt)) ?_
                  refine Entails.trans
                    (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs.withSpOffset st.spOffset)
                          st.locMap st.savedMap st.retState env tr s ∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          remOps env (fun env' =>
                            wpTerm arm64V4Arch .erased envCtx blkId jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) term env')) ∗
                      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ setupSpillRes rb0.sp spilled))
                    (by
                      have hEq : (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env') =
                          (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) term env') :=
                        funext hNoExit
                      rw [hEq]; sep_perm) ?_
                  exact Entails.trans (sepConj_elim_left _ _) hSim
                · cases hStp : checkArm64PrologueStpSpill cc1_0 insn st with
                  | some p =>
                      rcases p with ⟨eaOff, st'⟩
                      simp only [hStp, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hChk
                      rcases hChk with ⟨⟨⟨hNotSp, hEa⟩, hSpMod⟩, hRec⟩
                      subst hNotSp; subst hEa
                      have hExtractSp :
                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs.withSpOffset st.spOffset)
                            st.locMap st.savedMap st.retState env tr s ⊢
                          ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
                            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs.withSpOffset st.spOffset)
                              st.locMap st.savedMap st.retState env tr s := by
                        unfold L1StepRel
                        simp only [v4_sepConj, v4_pure, FrameState.withSpOffset, FrameState.currentSp]
                        refine pure_sepConj_elim_left fun hP =>
                          pure_sepConj_intro_left hP.2.1 (pure_sepConj_intro_left hP Entails.rfl)
                      refine Entails.trans
                        (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
                          (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs.withSpOffset st.spOffset)
                              st.locMap st.savedMap st.retState env tr s ∗
                            setupSpillRes rb0.sp false ∗
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              remOps env termK))
                        (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hExtractSp)) (by sep_perm))
                        (pure_sepConj_elim_left fun hSsp => ?_)
                      have hSAl : (s.sp &&& 0xf#64) == 0#64 := by
                        rw [hSsp, hFsSp]; exact setup_sp_aligned hSp0Al hSpMod
                      have hSimStp := checkArm64PrologueStpSpill_sound .erased (effErased ∗ ctx)
                        { tlsBase := tp } cc1_0 (fun out _ => onExit out)
                        (base + BitVec.ofNat 64 curOff) insn st st' (-16) fs env tr s hStp hSAl
                      let FrameStep :=
                        l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          remOps env termK
                      refine L0Machine.wpAtEffAt_bind arm64L0Machine
                        (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                        (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0
                            { fs with spOffset := st'.spOffset }
                            st'.locMap st'.savedMap st'.retState env tr' s') ∗ FrameStep) ?_ ?_
                      · refine Entails.trans (sepConj_mono_left _ (setup_l1Ctx_dup_step hCodeAt)) ?_
                        have hW1 : ptsToUninit (rb0.sp + intToBv64 (-16)) 8 ⊢
                            wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (-16)) 8 := by
                          rw [hFsSp]; exact sepOr_intro_left _ _
                        have hW2 : ptsToUninit (rb0.sp + intToBv64 (-8)) 8 ⊢
                            wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (-16 + 8)) 8 := by
                          rw [hFsSp, show (-16 + 8 : Int) = -8 from rfl]; exact sepOr_intro_left _ _
                        refine Entails.trans
                          (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                              arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                              emp ∗
                              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0
                                { fs with spOffset := st.spOffset }
                                st.locMap st.savedMap st.retState env tr s ∗
                              ptsToUninit (rb0.sp + intToBv64 (-16)) 8 ∗
                              ptsToUninit (rb0.sp + intToBv64 (-8)) 8) ∗ FrameStep)
                          (by simp only [FrameStep, setupSpillRes, Bool.false_eq_true, ↓reduceIte, FrameState.withSpOffset, termK]; sep_perm) ?_
                        refine Entails.trans (sepConj_mono_left FrameStep
                          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hW1 hW2))))))) ?_
                        exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimStp
                      · rw [hNextPc]
                        simp only [sepExists_sepConj_left]
                        refine sepExists_elim fun s' => sepExists_elim fun tr' => ?_
                        refine Entails.trans ?_
                          (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' true remOps env tr' s' hRec)
                        simp only [FrameStep, setupSpillRes, ↓reduceIte, FrameState.withSpOffset, termK]; sep_perm
                  | none =>
                      simp only [hStp] at hChk
                      split at hChk
                      · rename_i hPcIrr
                        cases hSplit : findArm64InsnSplit .erased cc1_0 0#64 insn st remOps with
                        | some r =>
                            rcases r with ⟨st', ops1, opsRest⟩
                            simp only [hSplit] at hChk
                            have ⟨hInsn0, hApp⟩ := findArm64InsnSplit_sound .erased cc1_0 0#64 insn st st' remOps ops1 opsRest hSplit
                            have hInsnPc : checkArm64Insn .erased cc1_0 (base + BitVec.ofNat 64 curOff) insn st ops1 = some st' := by
                              rw [← checkArm64Insn_pcIrrel .erased cc1_0 (base + BitVec.ofNat 64 curOff) insn st ops1 hPcIrr]
                              exact hInsn0
                            have hSimInsn := checkArm64Insn_sound .erased (effErased ∗ ctx) cc1_0
                              (base + BitVec.ofNat 64 curOff) insn st st' ops1 hInsnPc
                              envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                              (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                (fun out _ => onExit out) opsRest env' termK)
                            let FrameStep :=
                              l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ setupSpillRes rb0.sp spilled
                            refine L0Machine.wpAtEffAt_bind arm64L0Machine
                              (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                              (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0
                                  (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                                  st'.retState env' tr' s' ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                  (fun out _ => onExit out) opsRest env' termK) ∗ FrameStep) ?_ ?_
                            · have hWpApp := wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                (fun out _ => onExit out) ops1 opsRest env termK
                              rw [← hApp, hWpApp]
                              refine Entails.trans (sepConj_mono_left _ (setup_l1Ctx_dup_step hCodeAt)) ?_
                              refine Entails.trans
                                (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0
                                    { fs with spOffset := st.spOffset } st.locMap st.savedMap
                                    st.retState env tr s ∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) ops1 env (fun env' =>
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) opsRest env' termK)) ∗ FrameStep)
                                (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
                              exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimInsn
                            · rw [hNextPc]
                              simp only [sepExists_sepConj_left]
                              refine sepExists_elim fun s' => sepExists_elim fun env' => sepExists_elim fun tr' => ?_
                              refine Entails.trans ?_
                                (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' spilled opsRest env' tr' s' hChk)
                              dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm
                        | none =>
                            simp only [hSplit] at hChk
                            cases hExt : findArm64MemExtInsnSplit cc1_0
                                (some (frameChunksLocalBaseOff 16 [.saved, .saved])) insn st remOps with
                            | none => simp [hExt] at hChk
                            | some r =>
                                rcases r with ⟨st', ops1, opsRest⟩
                                simp only [hExt] at hChk
                                have ⟨hExt0, hApp⟩ := findArm64MemExtInsnSplit_sound cc1_0
                                  (some (frameChunksLocalBaseOff 16 [.saved, .saved]))
                                  insn st st' remOps ops1 opsRest hExt
                                have hSimExt := checkArm64MemExtInsn_sound .erased (effErased ∗ ctx) cc1_0
                                  (some (frameChunksLocalBaseOff 16 [.saved, .saved]))
                                  (base + BitVec.ofNat 64 curOff) insn st st' ops1 hExt0
                                  envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                  (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) opsRest env' termK)
                                  (by
                                    intro baseOff hEqB
                                    injection hEqB with hEqB'; subst hEqB'
                                    exact ⟨hFsAb, by rw [hFsSp]; exact hSp0Al⟩)
                                let FrameStep :=
                                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ setupSpillRes rb0.sp spilled
                                refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                  (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                  (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                    ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0
                                      (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                                      st'.retState env' tr' s' ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsRest env' termK) ∗ FrameStep) ?_ ?_
                                · have hWpApp := wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) ops1 opsRest env termK
                                  rw [hApp, hWpApp]
                                  refine Entails.trans (sepConj_mono_left _ (setup_l1Ctx_dup_step hCodeAt)) ?_
                                  refine Entails.trans
                                    (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                      arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0
                                        { fs with spOffset := st.spOffset } st.locMap st.savedMap
                                        st.retState env tr s ∗
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) ops1 env (fun env' =>
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) opsRest env' termK)) ∗ FrameStep)
                                    (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
                                  exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimExt
                                · rw [hNextPc]
                                  simp only [sepExists_sepConj_left]
                                  refine sepExists_elim fun s' => sepExists_elim fun env' => sepExists_elim fun tr' => ?_
                                  refine Entails.trans ?_
                                    (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' spilled opsRest env' tr' s' hChk)
                                  dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm
                      · simp at hChk
          · simp at hChk

private theorem setup_preserved_and_ret_at_0x188
    (rb0 : MachineRegs) (fs0 : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (hFsSp : fs0.entrySp = rb0.sp)
    (hFsRet : fs0.retAddr = rb0.x30)
    (hFsPres : fs0.savedPreserved = Arm64Loc.readMachineRegs rb0)
    (hSpS : s.sp = rb0.sp - 16#64) :
    (PreservedMap.interp arm64L0Machine (fs0.withSpOffset (-16)) initTlsSavedSpilled s ∗
      retAddrRes arm64L0Machine cc1_0 (fs0.withSpOffset (-16)) (.spilled (-8) .w64) s) ⊢
    (⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := (MachineRegs.ofState s).x29 }
        (MachineRegs.ofState s)⌝ ∗
      ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)) := by
  have hOff16 : rb0.sp + intToBv64 (-16) = rb0.sp - 16#64 := by unfold intToBv64; bv_omega
  have hOff8 : rb0.sp + intToBv64 (-8) = (rb0.sp - 16#64) + 8#64 := by unfold intToBv64; bv_omega
  dsimp only [initTlsSavedSpilled, PreservedMap.interp, PreservedMap.entryRes, retAddrRes,
    cc1_0, aapcs64CallConv, arm64L0Machine, FrameState.withSpOffset]
  rw [hFsSp, hFsRet, hFsPres, hOff16, hOff8]
  have hLocEq : ∀ l : Arm64Loc, Arm64Loc.readLoc s l = Arm64Loc.readMachineRegs (MachineRegs.ofState s) l :=
    fun l => (Arm64Loc.readMachineRegs_ofState s l).symm
  simp only [hLocEq, Arm64Loc.readMachineRegs, Val.encodeLE, v4_sepConj, v4_pure, v4_emp]
  let rb := MachineRegs.ofState s
  change
    ((⌜Val.int .w64 rb.x19 = Val.int .w64 rb0.x19⌝ ∗
      ⌜Val.int .w64 rb.x20 = Val.int .w64 rb0.x20⌝ ∗
      ⌜Val.int .w64 rb.x21 = Val.int .w64 rb0.x21⌝ ∗
      ⌜Val.int .w64 rb.x22 = Val.int .w64 rb0.x22⌝ ∗
      ⌜Val.int .w64 rb.x23 = Val.int .w64 rb0.x23⌝ ∗
      ⌜Val.int .w64 rb.x24 = Val.int .w64 rb0.x24⌝ ∗
      ⌜Val.int .w64 rb.x25 = Val.int .w64 rb0.x25⌝ ∗
      ⌜Val.int .w64 rb.x26 = Val.int .w64 rb0.x26⌝ ∗
      ⌜Val.int .w64 rb.x27 = Val.int .w64 rb0.x27⌝ ∗
      ⌜Val.int .w64 rb.x28 = Val.int .w64 rb0.x28⌝ ∗
      ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
      ⌜Val.v128 rb.simd.v8 = Val.v128 rb0.simd.v8⌝ ∗
      ⌜Val.v128 rb.simd.v9 = Val.v128 rb0.simd.v9⌝ ∗
      ⌜Val.v128 rb.simd.v10 = Val.v128 rb0.simd.v10⌝ ∗
      ⌜Val.v128 rb.simd.v11 = Val.v128 rb0.simd.v11⌝ ∗
      ⌜Val.v128 rb.simd.v12 = Val.v128 rb0.simd.v12⌝ ∗
      ⌜Val.v128 rb.simd.v13 = Val.v128 rb0.simd.v13⌝ ∗
      ⌜Val.v128 rb.simd.v14 = Val.v128 rb0.simd.v14⌝ ∗
      ⌜Val.v128 rb.simd.v15 = Val.v128 rb0.simd.v15⌝ ∗
      emp) ∗
     ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ⊢ _
  refine Entails.trans
    (Q := ⌜Val.int .w64 rb.x19 = Val.int .w64 rb0.x19⌝ ∗
      ⌜Val.int .w64 rb.x20 = Val.int .w64 rb0.x20⌝ ∗
      ⌜Val.int .w64 rb.x21 = Val.int .w64 rb0.x21⌝ ∗
      ⌜Val.int .w64 rb.x22 = Val.int .w64 rb0.x22⌝ ∗
      ⌜Val.int .w64 rb.x23 = Val.int .w64 rb0.x23⌝ ∗
      ⌜Val.int .w64 rb.x24 = Val.int .w64 rb0.x24⌝ ∗
      ⌜Val.int .w64 rb.x25 = Val.int .w64 rb0.x25⌝ ∗
      ⌜Val.int .w64 rb.x26 = Val.int .w64 rb0.x26⌝ ∗
      ⌜Val.int .w64 rb.x27 = Val.int .w64 rb0.x27⌝ ∗
      ⌜Val.int .w64 rb.x28 = Val.int .w64 rb0.x28⌝ ∗
      ⌜Val.v128 rb.simd.v8 = Val.v128 rb0.simd.v8⌝ ∗
      ⌜Val.v128 rb.simd.v9 = Val.v128 rb0.simd.v9⌝ ∗
      ⌜Val.v128 rb.simd.v10 = Val.v128 rb0.simd.v10⌝ ∗
      ⌜Val.v128 rb.simd.v11 = Val.v128 rb0.simd.v11⌝ ∗
      ⌜Val.v128 rb.simd.v12 = Val.v128 rb0.simd.v12⌝ ∗
      ⌜Val.v128 rb.simd.v13 = Val.v128 rb0.simd.v13⌝ ∗
      ⌜Val.v128 rb.simd.v14 = Val.v128 rb0.simd.v14⌝ ∗
      ⌜Val.v128 rb.simd.v15 = Val.v128 rb0.simd.v15⌝ ∗
      (ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
       ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun h19 => pure_sepConj_elim_left fun h20 =>
    pure_sepConj_elim_left fun h21 => pure_sepConj_elim_left fun h22 =>
    pure_sepConj_elim_left fun h23 => pure_sepConj_elim_left fun h24 =>
    pure_sepConj_elim_left fun h25 => pure_sepConj_elim_left fun h26 =>
    pure_sepConj_elim_left fun h27 => pure_sepConj_elim_left fun h28 =>
    pure_sepConj_elim_left fun hv8 => pure_sepConj_elim_left fun hv9 =>
    pure_sepConj_elim_left fun hv10 => pure_sepConj_elim_left fun hv11 =>
    pure_sepConj_elim_left fun hv12 => pure_sepConj_elim_left fun hv13 =>
    pure_sepConj_elim_left fun hv14 => pure_sepConj_elim_left fun hv15 => ?_
  have hCs : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb.x29 } rb := by
    injection h19 with _ e19; injection h20 with _ e20; injection h21 with _ e21
    injection h22 with _ e22; injection h23 with _ e23; injection h24 with _ e24
    injection h25 with _ e25; injection h26 with _ e26; injection h27 with _ e27
    injection h28 with _ e28
    injection hv8 with ev8; injection hv9 with ev9; injection hv10 with ev10
    injection hv11 with ev11; injection hv12 with ev12; injection hv13 with ev13
    injection hv14 with ev14; injection hv15 with ev15
    exact ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, rfl, hSpS,
      congrArg (BitVec.truncate 64) ev8, congrArg (BitVec.truncate 64) ev9,
      congrArg (BitVec.truncate 64) ev10, congrArg (BitVec.truncate 64) ev11,
      congrArg (BitVec.truncate 64) ev12, congrArg (BitVec.truncate 64) ev13,
      congrArg (BitVec.truncate 64) ev14, congrArg (BitVec.truncate 64) ev15⟩
  refine pure_sepConj_intro_left hCs ?_
  have hJoin := ptsTo_append (addr := rb0.sp - 16#64) (dq := .full)
    (bs1 := leBytes64 rb0.x29) (bs2 := leBytes64 rb0.x30)
    (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide)
  rw [AtomSep.Pure.leBytes64_length] at hJoin
  exact Entails.of_eq hJoin.symm

private theorem arm64WpSyscall_frame_local (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp) :
    (R ∗ arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64V4Arch.wpSyscall lm cfg onExit nr args (fun r => R ∗ k r) :=
  arm64WpSyscall_frame lm cfg onExit R nr args k

public section

/-- `tpidrOwn`-free V4 lowering of the entire setup & phdr-scan segment of `init_tlsAtom`
    (`+0x00 .. +0x188`, `98` insns across blocks `0..18`), verified by `checkSetupBlocksAux` +
    `checkRaise` (`decide +kernel`), stopping at EITHER:
    - `+0x188` (`builtin_tls` fast path, block `19`, returning `[]`) with `postFast`, or
    - `+0x140` (`SYS_mmap` slow path, block `16`, returning `[.int .w64 rb1.x1]`) with
      `postMmap rb1.x1`. -/
theorem init_tls_setup_split_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (rb0 : MachineRegs) (cap : Nat) (pre postFast : SepProp) (postMmap : BitVec 64 → SepProp)
    [SepNoTpidr pre] [SepNoTpidr postFast] [∀ v, SepNoTpidr (postMmap v)]
    (hCode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hStackSz : envCtx.symAddr 2 = pl.symAddr "__default_stacksize")
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hDyn : envCtx.symAddr 6 = pl.symAddr "_DYNAMIC")
    (hDynPage : envCtx.symAddr 7 = Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true)))
    (hSpAl : rb0.sp.toNat % 16 = 0)
    (hCap : 16 ≤ cap)
    (hWp : ∀ (tp : BitVec 64) (ab : AllocaId → BitVec 64),
      pre ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_tls_setup_split_l2
        ab (fun rets =>
          match rets with
          | [] => |==> postFast
          | [.int .w64 tlsSz] => |==> postMmap tlsSz
          | _ => ⌜False⌝)
        (fun _ => ⌜False⌝)
        (fun out _ => onExit out) [.int .w64 rb0.x0]) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ pre)
      (fun pc' =>
        ∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ((⌜pc' = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ postFast) ∨ₛ
           (⌜pc' = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗ postMmap rb1.x1))) := by
  let wpPost : List Val → SepProp := fun rets =>
    match rets with
    | [] => |==> postFast
    | [.int .w64 tlsSz] => |==> postMmap tlsSz
    | _ => ⌜False⌝
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ∃ₛ rb1 : MachineRegs,
      ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
      regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
      ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ((⌜pc' = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ postFast) ∨ₛ
       (⌜pc' = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗ postMmap rb1.x1))
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_tls_setup_split_l2 init_tls_setup_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_tls_setup_l1 init_tls_setup_split_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default]) init_tls_setup_cert2
  have hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ init_tls_setup_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
    intro desc hd
    simp only [init_tls_setup_hints, init_tls_hints, List.take_succ_cons, List.take_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hStackSz]
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hMainTls]; rfl
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hLibc]
  have hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ init_tls_setup_hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by
    intro desc hd
    simp only [init_tls_setup_hints, init_tls_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact ⟨by simp [LinkPlacement.targetBase, hDyn], hDynPage, hGot⟩
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  -- Carve 16 bytes from `StackBelow rb0.sp cap` into two 8-byte spill slots
  refine Entails.trans
    (Q := StackBelow rb0.sp cap ∗
      (effErased ∗ ctx ∗ regsOwn rb0 ∗ tpidrOwn .discarded tp ∗ pre))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hCap)) ?_
  refine Entails.trans
    (Q := ⌜16 ≤ rb0.sp.toNat⌝ ∗
      (StackBelow (rb0.sp - 16#64) (cap - 16) ∗ ptsToUninit (rb0.sp - 16#64) 16 ∗
        effErased ∗ ctx ∗ regsOwn rb0 ∗ tpidrOwn .discarded tp ∗ pre))
    (by sep_perm) (pure_sepConj_elim_left fun hSp16 => ?_)
  have hSplit16 :
      ptsToUninit (rb0.sp - 16#64) 16 ⊢ setupSpillRes rb0.sp false := by
    simp only [setupSpillRes, Bool.false_eq_true, ↓reduceIte]
    have h1 := ptsToUninit_split (rb0.sp - 16#64) 8 8 (by decide)
    have hA1 : rb0.sp - 16#64 = rb0.sp + intToBv64 (-16) := by unfold intToBv64; bv_omega
    have hA2 : (rb0.sp - 16#64) + BitVec.ofNat 64 8 = rb0.sp + intToBv64 (-8) := by
      unfold intToBv64; bv_omega
    rw [hA2] at h1
    rw [show ptsToUninit (rb0.sp - 16#64) 8 = ptsToUninit (rb0.sp + intToBv64 (-16)) 8 from
      congrArg (fun a => ptsToUninit a 8) hA1] at h1
    exact Entails.of_eq h1
  let s0 : _root_.Arm64.State := arm64ApplyRegs rb0 { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + intToBv64 (frameChunksLocalBaseOff 16 [.saved, .saved])
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb0.sp, spOffset := 0, ab := ab0, retAddr := rb0.x30,
      savedPreserved := Arm64Loc.readMachineRegs rb0 }
  let innerTarget : BitVec 64 → SepProp := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp
  let Φ : BlockId → List Val → SepProp := fun b vs =>
    ∀ₛ (bh : Arm64AtomBlockHint), ∀ₛ (s : _root_.Arm64.State), ∀ₛ (tr : List (AsmCore.Effect RegWidth)),
      ⌜init_tls_setup_hints.blocks[b]? = some bh⌝ -∗
      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) -∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset bh.spOff)
        bh.entryLocs bh.saved bh.retState vs.reverse tr s -∗
      StackBelow (rb0.sp - 16#64) (cap - 16) -∗
      setupSpillRes rb0.sp bh.freeSlots.isEmpty -∗
      WpAtEff (fun out _ => onExit out) (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 bh.off) innerTarget
  have hIndStep : ∀ (b : BlockId) (vs : List Val),
      wpBlockStep arm64V4Arch .erased envCtx { tlsBase := tp } init_tls_setup_l1 ab0
        wpPost (fun _ => ⌜False⌝) (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
    intro b vs
    dsimp only [Φ]
    refine sepForall_intro fun bh => sepForall_intro fun s => sepForall_intro fun tr =>
      sepImp_intro (pure_sepConj_elim_right fun hBh => ?_)
    refine sepImp_intro ?_; refine sepImp_intro ?_; refine sepImp_intro ?_; refine sepImp_intro ?_
    unfold wpBlockStep
    cases hBlk : init_tls_setup_l1.blocks[b]? with
    | none =>
        dsimp only
        simp only [v4_pure]
        exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
    | some blk =>
        dsimp only
        rw [arm64V4Arch_emitLeak_erased]
        have hBlkOk : checkSetupBlock bh blk = true :=
          checkSetupBlocksAux_getElem? init_tls_setup_hints.blocks init_tls_setup_l1.blocks
            b bh blk init_tls_setup_cert1 hBh hBlk
        unfold checkSetupBlock at hBlkOk
        split at hBlkOk
        · -- Dead block (`blk.ops = []`, `blk.term = .unreachable`)
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hBlkOk
          rcases hBlkOk with ⟨⟨_, hOpsNil⟩, hTermU⟩
          have hU : blk.term = .unreachable := by
            cases ht : blk.term <;> simp [ht] at hTermU; rfl
          rw [hOpsNil, hU]
          simp only [wpOps, wpTerm, v4_sepConj, v4_pure]
          exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
        · split at hBlkOk
          · -- Block 19 exit (`off = 0x188`, `ops = []`, `term = .ret []`)
            rename_i _ hRetTerm
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hBlkOk
            rcases hBlkOk with ⟨⟨hOff, _⟩, hOpsNil⟩
            have hBh19 := init_tls_setup_block_of_off_0x188 b bh hBh hOff
            subst hBh19
            rw [hOpsNil, hRetTerm]
            simp only [wpOps, wpTerm, envGetList, List.map_nil, wpPost, v4_sepConj]
            refine L0Machine.wpAtEff_bupd_left arm64L0Machine ?_
              (Entails.trans (wpAtEff_of_reachesEff (ReachesEff.refl (P := innerTarget (pl.atomAddr init_tlsAtom.id + 0x188#64))))
                (wpAtEff_mono fun pc' => pure_sepConj_elim_left fun hpc => by rw [hpc]; exact Entails.refl _))
            refine Entails.trans
              (Q := ((|==> postFast) ∗
                  (L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset (-16))
                    [] initTlsSavedSpilled (.spilled (-8) .w64) vs.reverse tr s ∗
                    StackBelow (rb0.sp - 16#64) (cap - 16))) ∗
                (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ emp ∗ setupSpillRes rb0.sp true))
              (by sep_perm) ?_
            refine Entails.trans (sepConj_elim_left _ _) ?_
            refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
            dsimp only [L1StepRel, arm64L0Machine, arm64StateOwn, innerTarget, finalPost]
            simp only [v4_sepConj, v4_pure]
            refine Entails.trans
              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  [] vs.reverse s ∧
                  s.sp = (fs0.withSpOffset (-16)).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                (regsOwn (MachineRegs.ofState s) ∗ tpidrOwn .discarded s.tpidrEl0) ∗
                (PreservedMap.interp arm64L0Machine (fs0.withSpOffset (-16)) initTlsSavedSpilled s ∗
                  retAddrRes arm64L0Machine cc1_0 (fs0.withSpOffset (-16)) (.spilled (-8) .w64) s) ∗
                StackBelow (rb0.sp - 16#64) (cap - 16) ∗ postFast)
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨_, hSsp, hStp⟩ => ?_
            have hSsp' : s.sp = rb0.sp - 16#64 := by
              rw [hSsp]; simp [FrameState.withSpOffset, FrameState.currentSp, fs0, intToBv64]; bv_omega
            rw [hStp]
            have hPres := setup_preserved_and_ret_at_0x188 rb0 fs0 s rfl rfl rfl hSsp'
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPres)) ?_
            refine Entails.trans
              (Q := ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := (MachineRegs.ofState s).x29 }
                  (MachineRegs.ofState s)⌝ ∗
                (regsOwn (MachineRegs.ofState s) ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
                  ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ postFast) ∗
                tpidrOwn .discarded tp)
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun hCs => ?_
            refine sepConj_mono_left _ ?_
            refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s))
            refine pure_sepConj_intro_left hCs ?_
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
            exact Entails.trans (pure_sepConj_intro_left trivial (Entails.refl _)) (sepOr_intro_left _ _)
          · -- Block 16 exit (`off = 0x140`, `ops = []`, `term = .ret [0]`, `entryLocs = [(.x 1, 0)]`)
            rename_i _ hRetTerm
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hBlkOk
            rcases hBlkOk with ⟨⟨hOff, _⟩, hOpsNil⟩
            have hBh16 := init_tls_setup_block_of_off_0x140 b bh hBh hOff
            subst hBh16
            rw [hOpsNil, hRetTerm]
            simp only [wpOps, wpTerm, envGetList, List.map_cons, List.map_nil, v4_sepConj]
            refine L0Machine.wpAtEff_bupd_left arm64L0Machine ?_
              (Entails.trans (wpAtEff_of_reachesEff (ReachesEff.refl (P := innerTarget (pl.atomAddr init_tlsAtom.id + 0x140#64))))
                (wpAtEff_mono fun pc' => pure_sepConj_elim_left fun hpc => by rw [hpc]; exact Entails.refl _))
            refine Entails.trans
              (Q := (L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset (-16))
                    [(.x 1, 0)] initTlsSavedSpilled (.spilled (-8) .w64) vs.reverse tr s ∗
                  wpPost [envGet vs.reverse 0] ∗
                  StackBelow (rb0.sp - 16#64) (cap - 16)) ∗
                (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ emp ∗ setupSpillRes rb0.sp true))
              (by sep_perm) ?_
            refine Entails.trans (sepConj_elim_left _ _) ?_
            dsimp only [L1StepRel, arm64L0Machine, arm64StateOwn, innerTarget, finalPost]
            simp only [v4_sepConj, v4_pure]
            refine Entails.trans
              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  [(.x 1, 0)] vs.reverse s ∧
                  s.sp = (fs0.withSpOffset (-16)).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                wpPost [envGet vs.reverse 0] ∗
                (regsOwn (MachineRegs.ofState s) ∗ tpidrOwn .discarded s.tpidrEl0) ∗
                (PreservedMap.interp arm64L0Machine (fs0.withSpOffset (-16)) initTlsSavedSpilled s ∗
                  retAddrRes arm64L0Machine cc1_0 (fs0.withSpOffset (-16)) (.spilled (-8) .w64) s) ∗
                StackBelow (rb0.sp - 16#64) (cap - 16))
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨hMatch, hSsp, hStp⟩ => ?_
            have hX1Val : envGet vs.reverse 0 = .int .w64 (MachineRegs.ofState s).x1 := by
              have hLook : LocMap.lookup (Loc := Arm64Loc) [(.x 1, 0)] (.x 1) = some 0 := rfl
              have hEq := hMatch (.x 1) 0 hLook
              rw [← Arm64Loc.readMachineRegs_ofState s (.x 1)] at hEq
              exact hEq.symm
            rw [hX1Val]
            dsimp only [wpPost]
            refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
            have hSsp' : s.sp = rb0.sp - 16#64 := by
              rw [hSsp]; simp [FrameState.withSpOffset, FrameState.currentSp, fs0, intToBv64]; bv_omega
            rw [hStp]
            have hPres := setup_preserved_and_ret_at_0x188 rb0 fs0 s rfl rfl rfl hSsp'
            refine Entails.trans
              (Q := (PreservedMap.interp arm64L0Machine (fs0.withSpOffset (-16)) initTlsSavedSpilled s ∗
                  retAddrRes arm64L0Machine cc1_0 (fs0.withSpOffset (-16)) (.spilled (-8) .w64) s) ∗
                regsOwn (MachineRegs.ofState s) ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
                postMmap (MachineRegs.ofState s).x1 ∗ tpidrOwn .discarded tp)
              (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ hPres) ?_
            refine Entails.trans
              (Q := ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := (MachineRegs.ofState s).x29 }
                  (MachineRegs.ofState s)⌝ ∗
                (regsOwn (MachineRegs.ofState s) ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
                  ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  postMmap (MachineRegs.ofState s).x1) ∗
                tpidrOwn .discarded tp)
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun hCs => ?_
            refine sepConj_mono_left _ ?_
            refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s))
            refine pure_sepConj_intro_left hCs ?_
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
            exact Entails.trans (pure_sepConj_intro_left trivial (Entails.refl _)) (sepOr_intro_right _ _)
          · -- Live non-exit block: dispatch to `setupBlockInsns_sound`
            have hSim := setupBlockInsns_sound pl ctx envCtx rb0 tp fs0 b blk.term
              (fun tgt tgtArgs => StackBelow (rb0.sp - 16#64) (cap - 16) ∗ Φ tgt tgtArgs)
              (fun rv => StackBelow (rb0.sp - 16#64) (cap - 16) ∗ wpPost rv)
              (fun _ => StackBelow (rb0.sp - 16#64) (cap - 16) ∗ ⌜False⌝)
              innerTarget hCode hDataRefs hGotRefs hSpAl rfl rfl
              (fun tgt tgtArgs bhT tr' s' hBhT hFsT => by
                have hElim : Φ tgt tgtArgs ⊢
                    (⌜init_tls_setup_hints.blocks[tgt]? = some bhT⌝ -∗
                      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) -∗
                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset bhT.spOff)
                        bhT.entryLocs bhT.saved bhT.retState tgtArgs.reverse tr' s' -∗
                      StackBelow (rb0.sp - 16#64) (cap - 16) -∗
                      setupSpillRes rb0.sp bhT.freeSlots.isEmpty -∗
                      WpAtEff (fun out _ => onExit out)
                        (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 bhT.off) innerTarget) :=
                  Entails.trans (sepForall_elim _ bhT)
                    (Entails.trans (sepForall_elim _ s') (sepForall_elim _ tr'))
                refine Entails.trans
                  (Q := ((((Φ tgt tgtArgs ∗ ⌜init_tls_setup_hints.blocks[tgt]? = some bhT⌝) ∗
                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset bhT.spOff)
                      bhT.entryLocs bhT.saved bhT.retState tgtArgs.reverse tr' s') ∗
                    StackBelow (rb0.sp - 16#64) (cap - 16)) ∗
                    setupSpillRes rb0.sp bhT.freeSlots.isEmpty)
                  (by
                    rw [hFsT]; simp only [setupSpillRes, ↓reduceIte]
                    refine Entails.trans (by sep_perm : _ ⊢
                      (((((Φ tgt tgtArgs ∗ emp) ∗
                        l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset bhT.spOff)
                          bhT.entryLocs bhT.saved bhT.retState tgtArgs.reverse tr' s') ∗
                        StackBelow (rb0.sp - 16#64) (cap - 16)) ∗ emp)) ?_
                    exact sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
                      (sepConj_mono_left _ (sepConj_mono_right _ (pure_intro hBhT)))))) ?_
                refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
                  (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hElim) (sepImp_mp _ _)))))) ?_
                refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _)))) ?_
                refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _))) ?_
                refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
                exact sepImp_mp _ _)
              bh.insnsLen bh.off
              { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                retState := bh.retState, spills := [] }
              bh.freeSlots.isEmpty blk.ops vs.reverse tr s hBlkOk
            have hFrameWp :
                (StackBelow (rb0.sp - 16#64) (cap - 16) ∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun out _ => onExit out)
                    blk.ops vs.reverse (fun env' =>
                      wpTerm arm64V4Arch .erased envCtx b Φ wpPost (fun _ => ⌜False⌝) blk.term env')) ⊢
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs0.ab (fun out _ => onExit out)
                  blk.ops vs.reverse (fun env' =>
                    wpTerm arm64V4Arch .erased envCtx b
                      (fun tgt tgtArgs => StackBelow (rb0.sp - 16#64) (cap - 16) ∗ Φ tgt tgtArgs)
                      (fun rv => StackBelow (rb0.sp - 16#64) (cap - 16) ∗ wpPost rv)
                      (fun _ => StackBelow (rb0.sp - 16#64) (cap - 16) ∗ ⌜False⌝) blk.term env') :=
              Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } ab0
                (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
                  arm64WpSyscall_frame_local .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                (StackBelow (rb0.sp - 16#64) (cap - 16)) blk.ops vs.reverse _)
                (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun _ _ h => h)
                  blk.ops vs.reverse (fun env' =>
                    wpTerm_frame_l arm64V4Arch .erased envCtx b Φ wpPost (fun _ => ⌜False⌝)
                      (StackBelow (rb0.sp - 16#64) (cap - 16)) blk.term env'))
            refine Entails.trans ?_ hSim
            simp only [v4_sepConj]
            refine Entails.trans
              (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset bh.spOff)
                  bh.entryLocs bh.saved bh.retState vs.reverse tr s ∗
                setupSpillRes rb0.sp bh.freeSlots.isEmpty ∗
                (StackBelow (rb0.sp - 16#64) (cap - 16) ∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun out _ => onExit out)
                    blk.ops vs.reverse (fun env' =>
                      wpTerm arm64V4Arch .erased envCtx b Φ wpPost (fun _ => ⌜False⌝) blk.term env')))
              (by sep_perm) ?_
            exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFrameWp))
  have hWpInd := wpBlockTerm_ind arm64V4Arch .erased envCtx { tlsBase := tp } init_tls_setup_l1
    ab0 wpPost (fun _ => ⌜False⌝) (fun out _ => onExit out)
    Φ hIndStep 0 [.int .w64 rb0.x0]
  have hWpL1 : (ctx ∗ pre) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_tls_setup_l1 ab0
        wpPost (fun _ => ⌜False⌝) (fun out _ => onExit out) 0 [.int .w64 rb0.x0] :=
    Entails.trans (sepConj_mono (SepPersistent.persistent (P := ctx)) (hWp tp ab0))
      (hRef envCtx { tlsBase := tp } ab0 wpPost (fun _ => ⌜False⌝)
        (fun out _ => onExit out) [.int .w64 rb0.x0])
  -- Construct entry `L1StepRel` for block 0
  have hRb0Eq : MachineRegs.ofState s0 = rb0 := arm64ApplyRegs_ofState _ _
  have hS0Read : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb0 l := by
    intro l; rw [← Arm64Loc.readMachineRegs_ofState s0, hRb0Eq]
  have hS0Sp : s0.sp = rb0.sp := by
    have := congrArg MachineRegs.sp hRb0Eq; simpa [MachineRegs.ofState] using this
  have hS0Tls : s0.tpidrEl0 = tp := by simp [s0, arm64ApplyRegs_tpidr]
  have hEh0 : init_tls_setup_hints.blocks[0]? = some
      { off := 0, insnsLen := 15, entryLocs := [(.x 0, 0)], spOff := 0,
        saved := initTlsSavedInReg, retState := .inReg, freeSlots := [-16, -8], dead := false } := rfl
  have hEntryMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      [(.x 0, 0)] [.int .w64 rb0.x0].reverse s0 := by
    intro l v hLook
    simp only [LocMap.lookup] at hLook
    split at hLook
    · rename_i heq; subst heq; cases hLook
      rw [hS0Read]; rfl
    · cases hLook
  have hEntrySaved : (emp : SepProp) ⊢ PreservedMap.interp arm64L0Machine fs0 initTlsSavedInReg s0 := by
    have hEq : initTlsSavedInReg = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1_0 := rfl
    rw [hEq]
    exact PreservedMap.of_preservedMatch arm64L0Machine cc1_0 fs0 s0 (fun l _ _ => hS0Read l)
  have hEntryRet : (emp : SepProp) ⊢ retAddrRes arm64L0Machine cc1_0 fs0 .inReg s0 := by
    simp only [retAddrRes, arm64L0Machine, cc1_0, aapcs64CallConv, v4_pure, fs0]
    exact pure_intro (by rw [hS0Read]; rfl)
  have hEntryStepRel : (regsOwn rb0 ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
        [(.x 0, 0)] initTlsSavedInReg .inReg [.int .w64 rb0.x0].reverse [] s0 := by
    have hFs0 : fs0.withSpOffset 0 = fs0 := by simp [FrameState.withSpOffset, fs0]
    rw [hFs0]
    simp only [L1StepRel, arm64L0Machine, v4_sepConj, v4_pure]
    refine pure_sepConj_intro_left ⟨hEntryMatch, ?_, hS0Tls⟩ ?_
    · simp only [FrameState.currentSp, fs0, intToBv64]; rw [hS0Sp]; bv_omega
    · have hSt : arm64StateOwn s0 = (regsOwn rb0 ∗ tpidrOwn .discarded tp) := by
        simp [arm64StateOwn, hRb0Eq, hS0Tls]
      rw [hSt]
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (sepConj_mono (Entails.of_eq rfl) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
            (sepConj_mono hEntrySaved hEntryRet)))))
  have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx arm64L0Machine .erased (effErased ∗ ctx) := by
    simp only [l1Ctx, arm64L0Machine_ditCtx_erased, v4_sepConj, v4_pers]
    exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx))
      (Entails.of_eq (sepConj_emp _).symm)
  have hDupCtx : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  have hAddr0 : pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 0 = pl.atomAddr init_tlsAtom.id := by simp
  rw [← hAddr0]
  have hElim : Φ 0 [.int .w64 rb0.x0] ⊢
      (⌜init_tls_setup_hints.blocks[0]? = some
          { off := 0, insnsLen := 15, entryLocs := [(.x 0, 0)], spOff := 0,
            saved := initTlsSavedInReg, retState := .inReg, freeSlots := [-16, -8], dead := false }⌝ -∗
        l1Ctx arm64L0Machine .erased (effErased ∗ ctx) -∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
          [(.x 0, 0)] initTlsSavedInReg .inReg [.int .w64 rb0.x0].reverse [] s0 -∗
        StackBelow (rb0.sp - 16#64) (cap - 16) -∗
        setupSpillRes rb0.sp false -∗
        WpAtEff (fun out _ => onExit out) (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 0) innerTarget) :=
    Entails.trans (sepForall_elim _ _)
      (Entails.trans (sepForall_elim _ s0) (sepForall_elim _ []))
  refine Entails.trans
    (Q := ((((Φ 0 [.int .w64 rb0.x0] ∗ ⌜init_tls_setup_hints.blocks[0]? = some
          { off := 0, insnsLen := 15, entryLocs := [(.x 0, 0)], spOff := 0,
            saved := initTlsSavedInReg, retState := .inReg, freeSlots := [-16, -8], dead := false }⌝) ∗
      l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
        [(.x 0, 0)] initTlsSavedInReg .inReg [.int .w64 rb0.x0].reverse [] s0) ∗
      StackBelow (rb0.sp - 16#64) (cap - 16)) ∗
      setupSpillRes rb0.sp false)
    ?_ ?_
  · refine Entails.trans
      (Q := (((((ctx ∗ pre) ∗ emp) ∗ (effErased ∗ ctx)) ∗ (regsOwn rb0 ∗ tpidrOwn .discarded tp)) ∗
        StackBelow (rb0.sp - 16#64) (cap - 16)) ∗ ptsToUninit (rb0.sp - 16#64) 16)
      ?_ ?_
    · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hDupCtx)))) ?_
      sep_perm
    · exact sepConj_mono (sepConj_mono (sepConj_mono (sepConj_mono
        (sepConj_mono (Entails.trans hWpL1 hWpInd) (pure_intro hEh0)) hL1Ctx) hEntryStepRel) (Entails.refl _)) hSplit16
  · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hElim) (sepImp_mp _ _)))))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _)))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
    exact sepImp_mp _ _

private theorem init_tls_setup_l2_blocks_eq (b : Nat) (h15 : b ≠ 15) (h16 : b ≠ 16) :
    init_tls_setup_l2.blocks[b]? = init_tls_setup_split_l2.blocks[b]? := by
  have h19 : b < 20 ∨ 20 ≤ b := Nat.lt_or_ge b 20
  rcases h19 with hlt | hge
  · have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨
      b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 17 ∨ b = 18 ∨ b = 19 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hlen1 : init_tls_setup_l2.blocks.length = 20 := by decide
    have hlen2 : init_tls_setup_split_l2.blocks.length = 20 := by decide
    rw [List.getElem?_eq_none (hlen1 ▸ hge), List.getElem?_eq_none (hlen2 ▸ hge)]

private theorem init_tls_setup_l2_to_split_l2
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : SepProp) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) :
    wpFnTerm arm64V4Arch .erased envCtx cfg init_tls_setup_l2 ab
      (fun _ => |==> post) (fun _ => ⌜False⌝) onExit entryArgs ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab
      (fun rets => match rets with | [] => |==> post | [.int .w64 _] => |==> ⌜False⌝ | _ => ⌜False⌝)
      (fun _ => ⌜False⌝) onExit entryArgs := by
  let splitPost : List Val → SepProp := fun rets =>
    match rets with | [] => |==> post | [.int .w64 _] => |==> ⌜False⌝ | _ => ⌜False⌝
  let Φ : BlockId → List Val → SepProp := fun b args =>
    if b = 16 then ⌜False⌝
    else wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab splitPost
      (fun _ => ⌜False⌝) onExit b args
  have hΦ_le : ∀ b args,
      Φ b args ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab splitPost
        (fun _ => ⌜False⌝) onExit b args := fun b args => by
    dsimp only [Φ]
    split
    · exact pure_elim False.elim
    · exact Entails.refl _
  have hStep : ∀ b args,
      wpBlockStep arm64V4Arch .erased envCtx cfg init_tls_setup_l2 ab (fun _ => |==> post)
        (fun _ => ⌜False⌝) onExit Φ b args ⊢ Φ b args := by
    intro b args
    by_cases h16 : b = 16
    · subst h16
      dsimp only [Φ, wpBlockStep]
      have hBlk16 : init_tls_setup_l2.blocks[16]? = some { params := [], ops := [], term := .unreachable } := by
        decide
      rw [hBlk16]
      simp only [↓reduceIte, arm64V4Arch_emitLeak_erased, wpOps, wpTerm, v4_sepConj, v4_pure, emp_sepConj]
      exact Entails.refl _
    · by_cases h15 : b = 15
      · subst h15
        dsimp only [Φ]
        simp only [show ¬ (15 = 16) by decide, ↓reduceIte]
        refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg
          init_tls_setup_split_l2 ab splitPost (fun _ => ⌜False⌝) onExit 15 args)
        dsimp only [wpBlockStep]
        have hBlk15a : init_tls_setup_l2.blocks[15]? =
            some { init_tls_l2.blocks[15]! with term := .condBr 0 19 [] 16 [] } := by decide
        have hBlk15b : init_tls_setup_split_l2.blocks[15]? =
            some { init_tls_l2.blocks[15]! with term := .condBr 0 19 [] 16 [6] } := by decide
        rw [hBlk15a, hBlk15b]
        simp only [arm64V4Arch_emitLeak_erased, v4_sepConj, emp_sepConj]
        refine wpOps_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) _ _ fun env' => ?_
        simp only [wpTerm, arm64V4Arch_emitLeak_erased, v4_sepConj, emp_sepConj]
        cases (envGet env' 0).asBool
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact pure_elim False.elim
        · simp only [↓reduceIte]; exact hΦ_le 19 _
      · dsimp only [Φ]
        simp only [h16, ↓reduceIte]
        refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg
          init_tls_setup_split_l2 ab splitPost (fun _ => ⌜False⌝) onExit b args)
        dsimp only [wpBlockStep]
        rw [init_tls_setup_l2_blocks_eq b h15 h16]
        cases hBlk : init_tls_setup_split_l2.blocks[b]? with
        | none => exact Entails.refl _
        | some blk =>
            simp only [arm64V4Arch_emitLeak_erased, v4_sepConj, emp_sepConj]
            refine wpOps_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) _ _ fun env' => ?_
            have hTermKind : match blk.term with
                | .ret [] | .br _ _ | .condBr _ _ _ _ _ | .unreachable => true
                | _ => false := by
              have hAll : ∀ (i : Nat), i < 20 → i ≠ 15 → i ≠ 16 →
                  match init_tls_setup_split_l2.blocks[i]? with
                  | some bl => match bl.term with
                      | .ret [] | .br _ _ | .condBr _ _ _ _ _ | .unreachable => true
                      | _ => false
                  | none => true := by
                intro i hi hi15 hi16
                have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
                  i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              have hlt : b < 20 := by
                have hlen : init_tls_setup_split_l2.blocks.length = 20 := by decide
                exact Classical.byContradiction fun hge => by
                  have hge' : 20 ≤ b := Nat.le_of_not_lt hge
                  have hNone := List.getElem?_eq_none (l := init_tls_setup_split_l2.blocks) (i := b) (hlen ▸ hge')
                  rw [hNone] at hBlk; cases hBlk
              have hM := hAll b hlt h15 h16
              rw [hBlk] at hM; exact hM
            cases hT : blk.term with
            | ret rs =>
                cases rs with
                | nil => simp only [wpTerm, envGetList, splitPost]; exact Entails.refl _
                | cons _ _ => rw [hT] at hTermKind; cases hTermKind
            | br tgt targs =>
                simp only [wpTerm]; exact hΦ_le tgt (envGetList env' targs)
            | condBr c t targs f fargs =>
                simp only [wpTerm, arm64V4Arch_emitLeak_erased, v4_sepConj, emp_sepConj]
                cases (envGet env' c).asBool
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact hΦ_le f (envGetList env' fargs)
                · simp only [↓reduceIte]; exact hΦ_le t (envGetList env' targs)
            | switch _ _ _ => rw [hT] at hTermKind; cases hTermKind
            | tailCall _ _ _ => rw [hT] at hTermKind; cases hTermKind
            | tailCallInd _ _ _ => rw [hT] at hTermKind; cases hTermKind
            | unreachable => exact Entails.refl _
  exact wpBlockTerm_ind arm64V4Arch .erased envCtx cfg init_tls_setup_l2 ab
    (fun _ => |==> post) (fun _ => ⌜False⌝) onExit Φ hStep 0 entryArgs

/-- `tpidrOwn`-free V4 lowering of the entire setup & phdr-scan segment of `init_tlsAtom`
    (`+0x00 .. +0x188`, `98` insns across blocks `0..18`), verified by `checkSetupBlocksAux` +
    `checkRaise` (`decide +kernel`), stopping right at `+0x188` before `builtin_tls` /
    `__copy_tls` / `__init_tp` so `tpidrOwn .full oldTp` can be framed cleanly outside. -/
theorem init_tls_setup_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (rb0 : MachineRegs) (cap : Nat) (pre post : SepProp)
    [SepNoTpidr pre] [SepNoTpidr post]
    (hCode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hStackSz : envCtx.symAddr 2 = pl.symAddr "__default_stacksize")
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hDyn : envCtx.symAddr 6 = pl.symAddr "_DYNAMIC")
    (hDynPage : envCtx.symAddr 7 = Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true)))
    (hSpAl : rb0.sp.toNat % 16 = 0)
    (hCap : 16 ≤ cap)
    (hWp : ∀ (tp : BitVec 64) (ab : AllocaId → BitVec 64),
      pre ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_tls_setup_l2
        ab (fun _ => |==> post) (fun _ => ⌜False⌝)
        (fun out _ => onExit out) [.int .w64 rb0.x0]) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ pre)
      (fun pc' =>
        ⌜pc' = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          post) := by
  refine Reaches.mono_post (fun pc' => ?_)
    (init_tls_setup_split_reaches_v4 pl ctx envCtx rb0 cap pre post (fun _ => ⌜False⌝)
      hCode hGot hStackSz hMainTls hLibc hDyn hDynPage hSpAl hCap
      (fun tp ab => Entails.trans (hWp tp ab)
        (init_tls_setup_l2_to_split_l2 envCtx { tlsBase := tp } ab post (fun out _ => onExit out)
          [.int .w64 rb0.x0])))
  refine sepExists_elim fun rb1 => ?_
  refine Entails.trans
    (Q := ((⌜pc' = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ post) ∨ₛ
        (⌜pc' = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗ ⌜False⌝)) ∗
      (⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)))
    (by sep_perm) ?_
  refine Entails.trans (Entails.of_eq (sepOr_sepConj_left _ _ _)) (sepOr_elim ?_ ?_)
  · refine Entails.trans
      (Q := ⌜pc' = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗
        (⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ post))
      (by sep_perm) ?_
    exact sepConj_mono_right _
      (sepExists_intro
        (fun rb1 : MachineRegs =>
          ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ post)
        rb1)
  · exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)

/-- `tpidrOwn`-free V4 lowering of the setup & phdr-scan segment of `init_tlsAtom` stopping on the
    large-`PT_TLS` `SYS_mmap` slow path at `+0x140` (`block 16`, returning `rb1.x1 = tlsSz`). -/
theorem init_tls_setup_mmap_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (rb0 : MachineRegs) (cap : Nat) (pre : SepProp) (postMmap : BitVec 64 → SepProp)
    [SepNoTpidr pre] [∀ v, SepNoTpidr (postMmap v)]
    (hCode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hStackSz : envCtx.symAddr 2 = pl.symAddr "__default_stacksize")
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hDyn : envCtx.symAddr 6 = pl.symAddr "_DYNAMIC")
    (hDynPage : envCtx.symAddr 7 = Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true)))
    (hSpAl : rb0.sp.toNat % 16 = 0)
    (hCap : 16 ≤ cap)
    (hWp : ∀ (tp : BitVec 64) (ab : AllocaId → BitVec 64),
      pre ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_tls_setup_split_l2
        ab (fun rets =>
          match rets with
          | [.int .w64 tlsSz] => |==> postMmap tlsSz
          | _ => ⌜False⌝)
        (fun _ => ⌜False⌝)
        (fun out _ => onExit out) [.int .w64 rb0.x0]) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ pre)
      (fun pc' =>
        ⌜pc' = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          postMmap rb1.x1) := by
  refine Reaches.mono_post (fun pc' => ?_)
    (init_tls_setup_split_reaches_v4 pl ctx envCtx rb0 cap pre ⌜False⌝ postMmap
      hCode hGot hStackSz hMainTls hLibc hDyn hDynPage hSpAl hCap
      (fun tp ab => Entails.trans (hWp tp ab)
        (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := tp } init_tls_setup_split_l2 ab
          (fun rets => by
            cases rets with
            | nil => exact bupd_intro _
            | cons a rest =>
                cases a with
                | int w v =>
                    cases w with
                    | w64 =>
                        cases rest with
                        | nil => exact Entails.refl _
                        | cons _ _ => exact Entails.refl _
                    | _ => exact Entails.refl _
                | _ => exact Entails.refl _)
          (fun _ => Entails.refl _)
          (fun _ _ h => h)
          [.int .w64 rb0.x0])))
  refine sepExists_elim fun rb1 => ?_
  refine Entails.trans
    (Q := ((⌜pc' = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ ⌜False⌝) ∨ₛ
        (⌜pc' = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗ postMmap rb1.x1)) ∗
      (⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)))
    (by sep_perm) ?_
  refine Entails.trans (Entails.of_eq (sepOr_sepConj_left _ _ _)) (sepOr_elim ?_ ?_)
  · exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
  · refine Entails.trans
      (Q := ⌜pc' = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗
        (⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ postMmap rb1.x1))
      (by sep_perm) ?_
    exact sepConj_mono_right _
      (sepExists_intro
        (fun rb1 : MachineRegs =>
          ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ postMmap rb1.x1)
        rb1)

end -- public section

/-! ## 6. Tail & Epilogue Lowering (`+0x188 .. +0x1a0`) -/

private theorem init_tls_epilogue_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb0 rb : MachineRegs) (cap : Nat)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hSp16 : 16 ≤ rb0.sp.toNat)
    (hCap : 16 ≤ cap)
    (hCs : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb.x29 } rb)
    (hX0 : rb.x0 = 0#64) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x198#64)
      (CodeAtomLoaded init_tlsAtom pl ∗ regsOwn rb ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap) := by
  let base := pl.atomAddr init_tlsAtom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp cap
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ CodeAtomLoaded init_tlsAtom pl
  -- Decode the 3 epilogue instructions: `+0x198` (`tbnz w0, #0x1f, 0x1a4`), `+0x19c` (`ldp x29, x30, [sp], #0x10`), `+0x1a0` (`ret`)
  let insnTbnz : Instr := .tbz .W32 true (.gpr 0#5) 31 0xc#64
  let insnLdp : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16)
  let insnRet : Instr := .ret (.gpr 30#5)
  have hDecTbnz : Arm64.decode (word32OfBytesLE init_tlsAtom.bytes 0x198) = some insnTbnz := by decide +kernel
  have hDecLdp : Arm64.decode (word32OfBytesLE init_tlsAtom.bytes 0x19c) = some insnLdp := by decide +kernel
  have hDecRet : Arm64.decode (word32OfBytesLE init_tlsAtom.bytes 0x1a0) = some insnRet := by decide +kernel
  have hCodeTbnz : CodeAtomLoaded init_tlsAtom pl ⊢ arm64DecodedAt (base + 0x198#64) insnTbnz :=
    setup_codeAtomLoaded_decoded (by decide) (by decide +kernel) (by decide) hDecTbnz
  have hCodeLdp : CodeAtomLoaded init_tlsAtom pl ⊢ arm64DecodedAt (base + 0x19c#64) insnLdp :=
    setup_codeAtomLoaded_decoded (by decide) (by decide +kernel) (by decide) hDecLdp
  have hCodeRet : CodeAtomLoaded init_tlsAtom pl ⊢ arm64DecodedAt (base + 0x1a0#64) insnRet :=
    setup_codeAtomLoaded_decoded (by decide) (by decide +kernel) (by decide) hDecRet
  -- Setup V4 L1 states at `+0x198`, `+0x19c`, `+0x1a0`
  let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  let rbSaved : MachineRegs := { rb with x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb0.sp, spOffset := -16, ab := fun _ => 0#64, retAddr := rb0.x30,
      savedPreserved := Arm64Loc.readMachineRegs rbSaved }
  let st0 : Arm64StepState :=
    { locMap := [(.x 0, 0)], spOffset := -16, savedMap := initTlsSavedSpilled,
      retState := .spilled (-8) .w64, spills := [] }
  let st1 : Arm64StepState :=
    { locMap := [], spOffset := -16, savedMap := initTlsSavedSpilled,
      retState := .spilled (-8) .w64, spills := [] }
  let st2 : Arm64StepState :=
    { locMap := [], spOffset := 0, savedMap := initTlsSavedInReg,
      retState := .inReg, spills := [] }
  let epiMcfg : MachCFG Instr :=
    { entry := 0
      blocks := [
        { addr := base + 0x198#64, insns := [], staticPcs := [] },
        { addr := base + 0x19c#64, insns := [], staticPcs := [] },
        { addr := base + 0x1a4#64, insns := [], staticPcs := [] }] }
  let epiLocs : BlockId → LocMap Arm64Loc := fun _ => []
  let epiSpOff : BlockId → Int := fun _ => -16
  let epiSaved : BlockId → PreservedMap Arm64Loc := fun _ => initTlsSavedSpilled
  let epiRetSt : BlockId → SavedLocState := fun _ => .spilled (-8) .w64
  let tbnzOps : List Op :=
    [.pure (.const .w64 0x80000000#64) [],
     .pure (.bin .and .w64) [1, 0],
     .pure (.const .w64 0#64) [],
     .pure (.cmp .ne .w64) [1, 0]]
  have hTbnzChk : checkArm64Term cc1_0 epiMcfg epiLocs epiSpOff epiSaved epiRetSt
      (base + 0x198#64) insnTbnz st0 tbnzOps (.condBr 0 2 [] 1 []) = true := by
    simp only [checkArm64Term, insnTbnz, arm64TbzOps, st0, arm64Lookup, LocMap.lookup,
      tbnzOps, checkBranchTarget, epiMcfg, epiLocs, epiSpOff, epiSaved, epiRetSt,
      checkTargetArgs, arm64SavedMapEq, SavedLocState.beq, initTlsSavedSpilled]
    have h1 : (base + 0x198#64) + 0xc#64 = base + 0x1a4#64 := by bv_omega
    have h2 : (base + 0x198#64) + 4#64 = base + 0x19c#64 := by bv_omega
    rw [h1, h2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, beq_self_eq_true]
    decide
  have hLdpChk : checkArm64EpilogueLdpReload cc1_0 insnLdp st1 = some (-16, st2) := rfl
  have hRetChk : checkArm64Term cc1_0 epiMcfg epiLocs epiSpOff epiSaved epiRetSt
      (base + 0x1a0#64) insnRet st2 [] (.ret []) = true := by
    simp only [checkArm64Term, insnRet, st2, cc1_0, aapcs64CallConv,
      SavedLocState.beq, initTlsSavedInReg]
    decide
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let target : BitVec 64 → SepProp := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp
  -- Step 3 (`+0x1a0`: `ret`)
  have hStepRet : ∀ (s2 : _root_.Arm64.State) (tr2 : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
          [] initTlsSavedInReg .inReg [] tr2 s2 ∗
        StackBelow rb0.sp cap) ⊢
      WpAtEff (fun out _ => onExit out) (base + 0x1a0#64) target := by
    intro s2 tr2
    have hSimRet := checkArm64Term_sound .erased ctxEff cc1_0 epiMcfg
      epiLocs epiSpOff epiSaved epiRetSt 1 (base + 0x1a0#64) insnRet st2 [] (.ret []) hRetChk
      envCtx0 { tlsBase := tp } fs0 (fun _ => StackBelow rb0.sp cap) (fun _ => ⌜False⌝)
      (fun out _ => onExit out) (fun _ _ => ⌜False⌝) target [] tr2 s2
      (fun _ _ _ _ _ hMem => by simp [termTargets] at hMem)
      (fun pc' => by
        simp only [L1ExitRel, L1TailRel, L1RetRel, v4_sepConj, v4_pure]
        refine sepOr_elim ?_ ?_
        · refine sepExists_elim fun sRet => sepExists_elim fun retVals => sepExists_elim fun trRet =>
            pure_sepConj_elim_left fun ⟨hPcRet, _, hPresRet, hSpRet, hTlsRet⟩ => ?_
          simp only [arm64L0Machine, arm64StateOwn, target, finalPost]
          let rb' := MachineRegs.ofState sRet
          have hSpEq : rb'.sp = rb0.sp := by
            have hCrs : cc1_0.callerReturnSlot = false := rfl
            rw [hCrs] at hSpRet
            simpa [rb', MachineRegs.ofState, arm64L0Machine, fs0] using hSpRet
          have hCsRet : CalleeSavedPreserved rb0 rb' := by
            have hGet : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ≠ .sp →
                Arm64Loc.readMachineRegs rb' l = Arm64Loc.readMachineRegs rbSaved l := by
              intro l hl hne
              exact (Arm64Loc.readMachineRegs_ofState sRet l).trans (hPresRet l hl hne)
            have hx : ∀ (i : Fin 31), (Arm64Loc.x i) ∈ Arm64Loc.aapcs64Preserved →
                rb'.readGpr (BitVec.ofNat 5 i.val) = rbSaved.readGpr (BitVec.ofNat 5 i.val) := by
              intro i hi
              have h := hGet (.x i) hi (by intro h; cases h)
              simpa [Arm64Loc.readMachineRegs] using h
            have hv : ∀ (i : Fin 32), (Arm64Loc.v i) ∈ Arm64Loc.aapcs64Preserved →
                rb'.readVReg128 (BitVec.ofNat 5 i.val) = rbSaved.readVReg128 (BitVec.ofNat 5 i.val) := by
              intro i hi
              have h := hGet (.v i) hi (by intro h; cases h)
              simpa [Arm64Loc.readMachineRegs] using h
            exact ⟨(show rb'.x19 = rb.x19 from hx 19 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x19_eq,
              (show rb'.x20 = rb.x20 from hx 20 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x20_eq,
              (show rb'.x21 = rb.x21 from hx 21 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x21_eq,
              (show rb'.x22 = rb.x22 from hx 22 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x22_eq,
              (show rb'.x23 = rb.x23 from hx 23 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x23_eq,
              (show rb'.x24 = rb.x24 from hx 24 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x24_eq,
              (show rb'.x25 = rb.x25 from hx 25 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x25_eq,
              (show rb'.x26 = rb.x26 from hx 26 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x26_eq,
              (show rb'.x27 = rb.x27 from hx 27 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x27_eq,
              (show rb'.x28 = rb.x28 from hx 28 (by simp [Arm64Loc.aapcs64Preserved])).trans hCs.x28_eq,
              (show rb'.x29 = rb0.x29 from hx 29 (by simp [Arm64Loc.aapcs64Preserved])), hSpEq,
              (congrArg (BitVec.truncate 64) (show rb'.simd.v8 = rb.simd.v8 from hv 8 (by simp [Arm64Loc.aapcs64Preserved]))).trans hCs.d8_eq,
              (congrArg (BitVec.truncate 64) (show rb'.simd.v9 = rb.simd.v9 from hv 9 (by simp [Arm64Loc.aapcs64Preserved]))).trans hCs.d9_eq,
              (congrArg (BitVec.truncate 64) (show rb'.simd.v10 = rb.simd.v10 from hv 10 (by simp [Arm64Loc.aapcs64Preserved]))).trans hCs.d10_eq,
              (congrArg (BitVec.truncate 64) (show rb'.simd.v11 = rb.simd.v11 from hv 11 (by simp [Arm64Loc.aapcs64Preserved]))).trans hCs.d11_eq,
              (congrArg (BitVec.truncate 64) (show rb'.simd.v12 = rb.simd.v12 from hv 12 (by simp [Arm64Loc.aapcs64Preserved]))).trans hCs.d12_eq,
              (congrArg (BitVec.truncate 64) (show rb'.simd.v13 = rb.simd.v13 from hv 13 (by simp [Arm64Loc.aapcs64Preserved]))).trans hCs.d13_eq,
              (congrArg (BitVec.truncate 64) (show rb'.simd.v14 = rb.simd.v14 from hv 14 (by simp [Arm64Loc.aapcs64Preserved]))).trans hCs.d14_eq,
              (congrArg (BitVec.truncate 64) (show rb'.simd.v15 = rb.simd.v15 from hv 15 (by simp [Arm64Loc.aapcs64Preserved]))).trans hCs.d15_eq⟩
          have hTlsEq : sRet.tpidrEl0 = tp := hTlsRet
          rw [hTlsEq]
          refine Entails.trans
            (Q := (regsOwn rb' ∗ StackBelow rb0.sp cap) ∗ tpidrOwn .discarded tp)
            (by sep_perm) ?_
          refine sepConj_mono_left _ ?_
          refine pure_sepConj_intro_left hPcRet ?_
          refine Entails.trans ?_ (sepExists_intro _ rb')
          exact pure_sepConj_intro_left hCsRet (Entails.refl _)
        · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
            pure_sepConj_elim_left fun _ =>
              Entails.trans (sepConj_elim_right _ _)
                (Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))))
    simp only [arm64L0Machine_wpAtEff_eq, wpOps, wpTerm] at hSimRet
    refine Entails.trans (sepConj_mono_left _ (setup_l1Ctx_dup_step hCodeRet)) ?_
    refine Entails.trans
      (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
          arm64ModeCtx .erased ∗ arm64DecodedAt (base + 0x1a0#64) insnRet ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
            [] initTlsSavedInReg .inReg [] tr2 s2 ∗ StackBelow rb0.sp cap) ∗
        l1Ctx arm64L0Machine .erased ctxEff)
      (by sep_perm) ?_
    exact Entails.trans (sepConj_elim_left _ _) hSimRet
  -- Step 2 (`+0x19c`: `ldp x29, x30, [sp], #0x10`)
  have hStepLdp : ∀ (vs1 : List Val) (s1 : _root_.Arm64.State) (tr1 : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset (-16))
          [] initTlsSavedSpilled (.spilled (-8) .w64) vs1 tr1 s1 ∗
        StackBelow (rb0.sp - 16#64) (cap - 16)) ⊢
      WpAtEff (fun out _ => onExit out) (base + 0x19c#64) target := by
    intro vs1 s1 tr1
    have hExtractSp :
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset (-16))
          [] initTlsSavedSpilled (.spilled (-8) .w64) vs1 tr1 s1 ⊢
        ⌜s1.sp = rb0.sp + intToBv64 (-16)⌝ ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset (-16))
            [] initTlsSavedSpilled (.spilled (-8) .w64) vs1 tr1 s1 := by
      unfold L1StepRel
      simp only [v4_sepConj, v4_pure, FrameState.withSpOffset, FrameState.currentSp, fs0]
      refine pure_sepConj_elim_left fun hP =>
        pure_sepConj_intro_left hP.2.1 (pure_sepConj_intro_left hP Entails.rfl)
    refine Entails.trans
      (Q := ⌜s1.sp = rb0.sp + intToBv64 (-16)⌝ ∗
        (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset (-16))
            [] initTlsSavedSpilled (.spilled (-8) .w64) vs1 tr1 s1 ∗
          StackBelow (rb0.sp - 16#64) (cap - 16)))
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hExtractSp)) (by sep_perm))
      (pure_sepConj_elim_left fun hS1Sp => ?_)
    have hS1Al : (s1.sp &&& 0xf#64) == 0#64 := by
      rw [hS1Sp]; exact setup_sp_aligned hSp0Al (by decide)
    have hSimLdp := checkArm64EpilogueLdpReload_sound .erased ctxEff { tlsBase := tp } cc1_0
      (fun out _ => onExit out) (base + 0x19c#64) insnLdp st1 st2 (-16) fs0 vs1 tr1 s1 hLdpChk hS1Al
      (fun l => by cases l <;> rfl)
    let FrameLdp := l1Ctx arm64L0Machine .erased ctxEff ∗ StackBelow (rb0.sp - 16#64) (cap - 16)
    refine L0Machine.wpAtEffAt_bind arm64L0Machine
      (pc1 := (base + 0x19c#64) + 4#64)
      (mid := (∃ₛ s2 : _root_.Arm64.State, ∃ₛ tr2 : List (AsmCore.Effect RegWidth),
        ∃ₛ bs1 : List (BitVec 8), ∃ₛ bs2 : List (BitVec 8),
        ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 { fs0 with spOffset := 0 }
          [] initTlsSavedInReg .inReg vs1 tr2 s2 ∗
        ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs1 ∗
        ptsTo (fs0.entrySp + intToBv64 (-16 + 8)) .full bs2) ∗ FrameLdp) ?_ ?_
    · refine Entails.trans (sepConj_mono_left _ (setup_l1Ctx_dup_step hCodeLdp)) ?_
      refine Entails.trans
        (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
          arm64ModeCtx .erased ∗ arm64DecodedAt (base + 0x19c#64) insnLdp ∗ emp ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 { fs0 with spOffset := -16 }
            [] initTlsSavedSpilled (.spilled (-8) .w64) vs1 tr1 s1) ∗ FrameLdp)
        (by dsimp only [FrameLdp, FrameState.withSpOffset]; sep_perm) ?_
      exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameLdp hSimLdp
    · have hPc1a0 : (base + 0x19c#64) + 4#64 = base + 0x1a0#64 := by bv_omega
      rw [hPc1a0]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun s2 => sepExists_elim fun tr2 =>
        sepExists_elim fun bs1 => sepExists_elim fun bs2 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hl1, hl2⟩ => ?_
      refine L0Machine.wpAtEff_bupd_left arm64L0Machine
        (P' := l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
            [] initTlsSavedInReg .inReg [] tr2 s2 ∗
          StackBelow rb0.sp cap) ?_
        (by rw [arm64L0Machine_wpAtEff_eq]; exact hStepRet s2 tr2)
      have hRelNil :
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
            [] initTlsSavedInReg .inReg vs1 tr2 s2 ⊢
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
            [] initTlsSavedInReg .inReg [] tr2 s2 := by
        unfold L1StepRel
        simp only [v4_sepConj, v4_pure]
        refine pure_sepConj_elim_left fun ⟨_, hSp, hTls⟩ =>
          pure_sepConj_intro_left ⟨fun _ _ h => by simp [LocMap.lookup] at h, hSp, hTls⟩ (Entails.refl _)
      have hFree16 :
          (StackBelow (rb0.sp - 16#64) (cap - 16) ∗
            ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs1 ∗
            ptsTo (fs0.entrySp + intToBv64 (-16 + 8)) .full bs2) ⊢
          |==> StackBelow rb0.sp cap := by
        have hA1 : fs0.entrySp + intToBv64 (-16) = rb0.sp - 16#64 := by
          dsimp only [fs0]; unfold intToBv64; bv_omega
        have hA2 : fs0.entrySp + intToBv64 (-16 + 8) = (rb0.sp - 16#64) + BitVec.ofNat 64 8 := by
          dsimp only [fs0]; unfold intToBv64; bv_omega
        rw [hA1, hA2]
        have hu1 : ptsTo (rb0.sp - 16#64) .full bs1 ⊢ |==> ptsToUninit (rb0.sp - 16#64) 8 := by
          rw [← hl1]; exact ptsTo_uninit_of_full _ _
        have hu2 : ptsTo ((rb0.sp - 16#64) + BitVec.ofNat 64 8) .full bs2 ⊢
            |==> ptsToUninit ((rb0.sp - 16#64) + BitVec.ofNat 64 8) 8 := by
          rw [← hl2]; exact ptsTo_uninit_of_full _ _
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono hu1 hu2)) ?_
        refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
        refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
        have hMerge := (ptsToUninit_split (rb0.sp - 16#64) 8 8 (by decide)).symm
        rw [hMerge]
        have hCapEq : cap - 16 + 16 = cap := by omega
        exact Entails.of_eq (by simpa [hCapEq] using stackBelow_free_uninit (rem := cap - 16) hSp16)
      refine Entails.trans
        (Q := (StackBelow (rb0.sp - 16#64) (cap - 16) ∗
            ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs1 ∗
            ptsTo (fs0.entrySp + intToBv64 (-16 + 8)) .full bs2) ∗
          (l1Ctx arm64L0Machine .erased ctxEff ∗
            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset 0)
              [] initTlsSavedInReg .inReg vs1 tr2 s2))
        (by dsimp only [FrameLdp, FrameState.withSpOffset]; sep_perm) ?_
      refine Entails.trans (sepConj_mono hFree16 (sepConj_mono_right _ hRelNil)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  -- Step 1 (`+0x198`: `tbnz w0, #0x1f, 0x1a4`, not taken since `rb.x0 = 0#64`)
  have hSimTbnz := checkArm64Term_sound .erased ctxEff cc1_0 epiMcfg
    epiLocs epiSpOff epiSaved epiRetSt 0 (base + 0x198#64) insnTbnz st0 tbnzOps
    (.condBr 0 2 [] 1 []) hTbnzChk
    envCtx0 { tlsBase := tp } fs0 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
    (fun out _ => onExit out)
    (fun tgt _ => if tgt == 1 then StackBelow (rb0.sp - 16#64) (cap - 16) else ⌜False⌝)
    target [.int .w64 0#64] [] s0
    (fun tgt tgtArgs tgtMb tr1 s1 hMem hMb => by
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simp only [show ((2 : BlockId) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
      · simp only [epiMcfg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hMb
        subst hMb
        simp only [beq_self_eq_true, ↓reduceIte, epiLocs, epiSpOff, epiSaved, epiRetSt]
        rw [arm64L0Machine_wpAtEff_eq]
        exact hStepLdp tgtArgs.reverse s1 tr1)
    (fun _ => by
      simp only [L1ExitRel, L1TailRel]
      refine sepOr_elim ?_ ?_
      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun _ => by
            simp only [v4_sepConj]
            exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun _ => by
            simp only [v4_sepConj]
            exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim))
  have hWpTbnz : StackBelow (rb0.sp - 16#64) (cap - 16) ⊢
      wpOps arm64V4Arch .erased envCtx0 { tlsBase := tp } fs0.ab (fun out _ => onExit out)
        tbnzOps [.int .w64 0#64] (fun env' =>
          wpTerm arm64V4Arch .erased envCtx0 0
            (fun tgt _ => if tgt == 1 then StackBelow (rb0.sp - 16#64) (cap - 16) else ⌜False⌝)
            (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (.condBr 0 2 [] 1 []) env') := by
    dsimp only [tbnzOps]
    wp_erased_pure
    dsimp only [wpOps]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by decide) ?_
    exact Entails.refl _
  -- Build entry `L1StepRel` at `+0x198` from `regsOwn rb ∗ tpidrOwn .discarded tp ∗ ptsTo (rb0.sp - 16) ...`
  have hRbEq : MachineRegs.ofState s0 = rb := arm64ApplyRegs_ofState _ _
  have hS0Read : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb l := by
    intro l; rw [← Arm64Loc.readMachineRegs_ofState s0, hRbEq]
  have hS0Sp : s0.sp = rb0.sp + intToBv64 (-16) := by
    have hs : s0.sp = rb.sp := by have := congrArg MachineRegs.sp hRbEq; simpa [MachineRegs.ofState] using this
    rw [hs, hCs.sp_eq]; unfold intToBv64; bv_omega
  have hS0Tls : s0.tpidrEl0 = tp := by simp [s0, arm64ApplyRegs_tpidr]
  have hMatch0 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      [(.x 0, 0)] [.int .w64 0#64] s0 := by
    intro l v hLook
    simp only [LocMap.lookup] at hLook
    split at hLook
    · rename_i heq; subst heq; cases hLook
      rw [hS0Read]; simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hX0]
    · cases hLook
  have hSplitSaved :
      ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ⊢
      (PreservedMap.interp arm64L0Machine (fs0.withSpOffset (-16)) initTlsSavedSpilled s0 ∗
        retAddrRes arm64L0Machine cc1_0 (fs0.withSpOffset (-16)) (.spilled (-8) .w64) s0) := by
    have hOff16 : rb0.sp + intToBv64 (-16) = rb0.sp - 16#64 := by unfold intToBv64; bv_omega
    have hOff8 : rb0.sp + intToBv64 (-8) = (rb0.sp - 16#64) + 8#64 := by unfold intToBv64; bv_omega
    have hSplit := ptsTo_append (addr := rb0.sp - 16#64) (dq := .full)
      (bs1 := leBytes64 rb0.x29) (bs2 := leBytes64 rb0.x30)
      (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide)
    rw [AtomSep.Pure.leBytes64_length] at hSplit
    rw [hSplit]
    dsimp only [initTlsSavedSpilled, PreservedMap.interp, PreservedMap.entryRes, retAddrRes,
      cc1_0, aapcs64CallConv, arm64L0Machine, FrameState.withSpOffset, fs0, rbSaved]
    rw [hOff16, hOff8]
    simp only [hS0Read, Arm64Loc.readMachineRegs, Val.encodeLE, v4_sepConj, v4_pure, v4_emp]
    change _ ⊢
      ((⌜Val.int .w64 rb.x19 = Val.int .w64 rb.x19⌝ ∗
        ⌜Val.int .w64 rb.x20 = Val.int .w64 rb.x20⌝ ∗
        ⌜Val.int .w64 rb.x21 = Val.int .w64 rb.x21⌝ ∗
        ⌜Val.int .w64 rb.x22 = Val.int .w64 rb.x22⌝ ∗
        ⌜Val.int .w64 rb.x23 = Val.int .w64 rb.x23⌝ ∗
        ⌜Val.int .w64 rb.x24 = Val.int .w64 rb.x24⌝ ∗
        ⌜Val.int .w64 rb.x25 = Val.int .w64 rb.x25⌝ ∗
        ⌜Val.int .w64 rb.x26 = Val.int .w64 rb.x26⌝ ∗
        ⌜Val.int .w64 rb.x27 = Val.int .w64 rb.x27⌝ ∗
        ⌜Val.int .w64 rb.x28 = Val.int .w64 rb.x28⌝ ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
        ⌜Val.v128 rb.simd.v8 = Val.v128 rb.simd.v8⌝ ∗
        ⌜Val.v128 rb.simd.v9 = Val.v128 rb.simd.v9⌝ ∗
        ⌜Val.v128 rb.simd.v10 = Val.v128 rb.simd.v10⌝ ∗
        ⌜Val.v128 rb.simd.v11 = Val.v128 rb.simd.v11⌝ ∗
        ⌜Val.v128 rb.simd.v12 = Val.v128 rb.simd.v12⌝ ∗
        ⌜Val.v128 rb.simd.v13 = Val.v128 rb.simd.v13⌝ ∗
        ⌜Val.v128 rb.simd.v14 = Val.v128 rb.simd.v14⌝ ∗
        ⌜Val.v128 rb.simd.v15 = Val.v128 rb.simd.v15⌝ ∗
        emp) ∗
       ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30))
    refine Entails.trans (by sep_perm : _ ⊢
      (emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
        emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp) ∗
      ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ?_
    refine sepConj_mono_left _ ?_
    exact sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl)
      (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl)
      (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl)
      (sepConj_mono (pure_intro rfl) (sepConj_mono (Entails.refl _)
      (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl)
      (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl)
      (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl) (Entails.refl _)))))))))))))))))))
  have hStepRel0 :
      (regsOwn rb ∗ tpidrOwn .discarded tp ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset (-16))
        [(.x 0, 0)] initTlsSavedSpilled (.spilled (-8) .w64) [.int .w64 0#64] [] s0 := by
    simp only [L1StepRel, arm64L0Machine, arm64StateOwn, FrameState.withSpOffset,
      FrameState.currentSp, fs0, v4_sepConj, v4_pure, hRbEq, hS0Tls]
    refine pure_sepConj_intro_left ⟨hMatch0, hS0Sp, rfl⟩ ?_
    refine Entails.trans
      (Q := (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30))
      (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ hSplitSaved)
  have hL1Ctx : ctxEff ⊢ l1Ctx arm64L0Machine .erased ctxEff := by
    simp only [l1Ctx, arm64L0Machine_ditCtx_erased, v4_sepConj, v4_pers]
    exact Entails.trans (SepPersistent.persistent (P := ctxEff)) (Entails.of_eq (sepConj_emp _).symm)
  simp only [arm64L0Machine_wpAtEff_eq] at hSimTbnz
  refine Entails.trans
    (Q := ctxEff ∗
      (regsOwn rb ∗ tpidrOwn .discarded tp ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)) ∗
      StackBelow (rb0.sp - 16#64) (cap - 16))
    (by dsimp only [ctxEff]; sep_perm) ?_
  refine Entails.trans (sepConj_mono hL1Ctx (sepConj_mono hStepRel0 hWpTbnz)) ?_
  refine Entails.trans (sepConj_mono_left _ (setup_l1Ctx_dup_step hCodeTbnz)) ?_
  refine Entails.trans
    (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt (base + 0x198#64) insnTbnz ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_0 (fs0.withSpOffset (-16))
          [(.x 0, 0)] initTlsSavedSpilled (.spilled (-8) .w64) [.int .w64 0#64] [] s0 ∗
        wpOps arm64V4Arch .erased envCtx0 { tlsBase := tp } fs0.ab (fun out _ => onExit out)
          tbnzOps [.int .w64 0#64] (fun env' =>
            wpTerm arm64V4Arch .erased envCtx0 0
              (fun tgt _ => if tgt == 1 then StackBelow (rb0.sp - 16#64) (cap - 16) else ⌜False⌝)
              (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (.condBr 0 2 [] 1 []) env')) ∗
      l1Ctx arm64L0Machine .erased ctxEff)
    (by sep_perm) ?_
  exact Entails.trans (sepConj_elim_left _ _) hSimTbnz

private theorem sp_sub16_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) :
    (sp - 16#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 16 + sp.toNat) % 2 ^ 64 % 16 = 0
  omega

public section

/-- Shared lowering of the post-allocation tail (`+0x190 .. +0x1a0`) of `init_tlsAtom`:
    `bl __copy_tls` (with arbitrary TLS buffer `x0 = rb1.x0`), `bl __init_tp`, and the V4
    epilogue (`tbnz`/`ldp`/`ret`). Used by both the `builtin_tls` fast path (`+0x188`) and
    the `SYS_mmap` slow path (`+0x140`). -/
theorem init_tls_after_alloc_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb1 : MachineRegs) (cap : Nat)
    (copySpec initTpSpec' : AbiSpec)
    (Rcopy : SepProp) (Rinit : MachineRegs → SepProp) (Rpost : SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hSp16 : 16 ≤ rb0.sp.toNat)
    (hCap : 16 ≤ cap)
    (hCopyStack : copySpec.stackNeed ≤ cap - 16)
    (hInitStack : initTpSpec'.stackNeed ≤ cap - 16)
    (hCs1 : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1)
    (hCopy : AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx copySpec)
    (hInitTp : AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx initTpSpec')
    (hAfterCopy : ∀ rb2 : MachineRegs,
      (copySpec.post
        { rb1 with x30 := pl.atomAddr init_tlsAtom.id + 0x194#64 } rb2 ∗ Rcopy) ⊢
      initTpSpec'.pre { rb2 with x30 := pl.atomAddr init_tlsAtom.id + 0x198#64 } ∗ Rinit rb2)
    (hAfterInit : ∀ rb2 rb3 : MachineRegs,
      (initTpSpec'.post { rb2 with x30 := pl.atomAddr init_tlsAtom.id + 0x198#64 } rb3 ∗ Rinit rb2) ⊢
      ⌜rb3.x0 = 0#64⌝ ∗ Rpost) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x190#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        copySpec.pre { rb1 with x30 := pl.atomAddr init_tlsAtom.id + 0x194#64 } ∗
        Rcopy)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Rpost) := by
  have hSp1Eq : rb1.sp = rb0.sp - 16#64 := hCs1.sp_eq
  have hSp1Al : rb1.sp.toNat % 16 = 0 := by rw [hSp1Eq]; exact sp_sub16_mod16 hSp0Al
  have hStk1 : StackBelow rb1.sp (cap - 16) = StackBelow (rb0.sp - 16#64) (cap - 16) :=
    congrArg (fun s => StackBelow s (cap - 16)) hSp1Eq
  have hPc194 : (pl.atomAddr init_tlsAtom.id + 0x190#64) + 4#64 = pl.atomAddr init_tlsAtom.id + 0x194#64 := by bv_omega
  have hPc198 : (pl.atomAddr init_tlsAtom.id + 0x194#64) + 4#64 = pl.atomAddr init_tlsAtom.id + 0x198#64 := by bv_omega
  -- `+0x190`: `bl __copy_tls`
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp (cap - 16) ∗
      copySpec.pre { rb1 with x30 := (pl.atomAddr init_tlsAtom.id + 0x190#64) + 4#64 } ∗
      (ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ Rcopy))
    (by
      rw [hStk1, hPc194]
      sep_perm) ?_
  refine step_atom_call26 (atom := init_tlsAtom) (pl := pl) (off := 0x190)
    (r := { offset := 0x190, kind := .call26, target := .sym "__copy_tls" false, addend := 0 })
    (cap := cap - 16) (spec := copySpec) (flavor := .sysv)
    hCode (by decide) rfl rfl rfl rfl (by decide) hSp1Al hCopyStack hCopy
    (R := ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ Rcopy)
    fun rb2 hCs2 => ?_
  rw [hPc194]
  have hSp2Eq : rb2.sp = rb0.sp - 16#64 := hCs2.sp_eq.trans hSp1Eq
  have hSp2Al : rb2.sp.toNat % 16 = 0 := by rw [hSp2Eq]; exact sp_sub16_mod16 hSp0Al
  have hStk2 : StackBelow rb2.sp (cap - 16) = StackBelow (rb0.sp - 16#64) (cap - 16) :=
    congrArg (fun s => StackBelow s (cap - 16)) hSp2Eq
  -- `+0x194`: `bl __init_tp`
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb2 ∗ StackBelow rb2.sp (cap - 16) ∗
      initTpSpec'.pre { rb2 with x30 := (pl.atomAddr init_tlsAtom.id + 0x194#64) + 4#64 } ∗
      (ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ Rinit rb2))
    (by
      rw [hStk1, hStk2, hPc198]
      refine Entails.trans
        (Q := (copySpec.post { rb1 with x30 := pl.atomAddr init_tlsAtom.id + 0x194#64 } rb2 ∗ Rcopy) ∗
          (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (hAfterCopy rb2)) ?_
      sep_perm) ?_
  refine step_atom_call26 (atom := init_tlsAtom) (pl := pl) (off := 0x194)
    (r := { offset := 0x194, kind := .call26, target := .sym "__init_tp" false, addend := 0 })
    (cap := cap - 16) (spec := initTpSpec') (flavor := .sysv)
    hCode (by decide) rfl rfl rfl rfl (by decide) hSp2Al hInitStack hInitTp
    (R := ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ Rinit rb2)
    fun rb3 hCs3 => ?_
  rw [hPc198]
  refine Reaches.mono_pre
    (P' := ⌜rb3.x0 = 0#64⌝ ∗
      ((CodeAtomLoaded init_tlsAtom pl ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)) ∗ Rpost))
    (by
      rw [hStk2]
      refine Entails.trans
        (Q := ctx ∗ (initTpSpec'.post { rb2 with x30 := pl.atomAddr init_tlsAtom.id + 0x198#64 } rb3 ∗ Rinit rb2) ∗
          (regsOwn rb3 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono hCode (sepConj_mono_left _ (hAfterInit rb2 rb3))) ?_
      sep_perm)
    (Reaches.pure_left fun hX0 => ?_)
  have hCs3_0 : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb3.x29 } rb3 :=
    ⟨hCs3.x19_eq.trans (hCs2.x19_eq.trans hCs1.x19_eq),
     hCs3.x20_eq.trans (hCs2.x20_eq.trans hCs1.x20_eq),
     hCs3.x21_eq.trans (hCs2.x21_eq.trans hCs1.x21_eq),
     hCs3.x22_eq.trans (hCs2.x22_eq.trans hCs1.x22_eq),
     hCs3.x23_eq.trans (hCs2.x23_eq.trans hCs1.x23_eq),
     hCs3.x24_eq.trans (hCs2.x24_eq.trans hCs1.x24_eq),
     hCs3.x25_eq.trans (hCs2.x25_eq.trans hCs1.x25_eq),
     hCs3.x26_eq.trans (hCs2.x26_eq.trans hCs1.x26_eq),
     hCs3.x27_eq.trans (hCs2.x27_eq.trans hCs1.x27_eq),
     hCs3.x28_eq.trans (hCs2.x28_eq.trans hCs1.x28_eq),
     rfl, hCs3.sp_eq.trans hSp2Eq,
     hCs3.d8_eq.trans (hCs2.d8_eq.trans hCs1.d8_eq),
     hCs3.d9_eq.trans (hCs2.d9_eq.trans hCs1.d9_eq),
     hCs3.d10_eq.trans (hCs2.d10_eq.trans hCs1.d10_eq),
     hCs3.d11_eq.trans (hCs2.d11_eq.trans hCs1.d11_eq),
     hCs3.d12_eq.trans (hCs2.d12_eq.trans hCs1.d12_eq),
     hCs3.d13_eq.trans (hCs2.d13_eq.trans hCs1.d13_eq),
     hCs3.d14_eq.trans (hCs2.d14_eq.trans hCs1.d14_eq),
     hCs3.d15_eq.trans (hCs2.d15_eq.trans hCs1.d15_eq)⟩
  have hEpi := Reaches.frame (R := Rpost)
    (init_tls_epilogue_reaches_v4 (onExit := onExit) pl rb0 rb3 cap hSp0Al hSp16 hCap hCs3_0 hX0)
  refine Reaches.mono_post (fun pc' => ?_) hEpi
  refine Entails.trans
    (Q := ⌜pc' = rb0.x30⌝ ∗
      ((∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap) ∗ Rpost))
    (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  sep_perm

/-- Lowering of the 7-instruction tail (`+0x188 .. +0x1a0`) of `init_tlsAtom`:
    `adrp+add builtin_tls`, `bl __copy_tls`, `bl __init_tp` (consuming `tpidrOwn .full oldTp` and
    producing `tpidrOwn .discarded tp ∗ ErrnoOwn`), and the V4 epilogue (`tbnz`/`ldp`/`ret`). -/
theorem init_tls_tail_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb1 : MachineRegs) (cap : Nat)
    (copySpec initTpSpec' : AbiSpec)
    (Rcopy : SepProp) (Rinit : MachineRegs → SepProp) (Rpost : SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hSp16 : 16 ≤ rb0.sp.toNat)
    (hCap : 16 ≤ cap)
    (hCopyStack : copySpec.stackNeed ≤ cap - 16)
    (hInitStack : initTpSpec'.stackNeed ≤ cap - 16)
    (hCs1 : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1)
    (hCopy : AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx copySpec)
    (hInitTp : AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx initTpSpec')
    (hAfterCopy : ∀ rb2 : MachineRegs,
      (copySpec.post
        { rb1 with x0 := pl.atomAddr builtin_tlsAtomId, x30 := pl.atomAddr init_tlsAtom.id + 0x194#64 } rb2 ∗ Rcopy) ⊢
      initTpSpec'.pre { rb2 with x30 := pl.atomAddr init_tlsAtom.id + 0x198#64 } ∗ Rinit rb2)
    (hAfterInit : ∀ rb2 rb3 : MachineRegs,
      (initTpSpec'.post { rb2 with x30 := pl.atomAddr init_tlsAtom.id + 0x198#64 } rb3 ∗ Rinit rb2) ⊢
      ⌜rb3.x0 = 0#64⌝ ∗ Rpost) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x188#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        copySpec.pre { rb1 with x0 := pl.atomAddr builtin_tlsAtomId, x30 := pl.atomAddr init_tlsAtom.id + 0x194#64 } ∗
        Rcopy)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Rpost) := by
  let base := pl.atomAddr init_tlsAtom.id
  have hPair : relaxableAdrpAddAt init_tlsAtom 0x188 =
      some (0#32, { offset := 0x188, kind := .adrpHi21, target := .atom builtin_tlsAtomId 0, addend := 0 }) := by
    decide
  -- `+0x188..+0x18c`: `adrp+add x0, builtin_tls`
  refine step_atom_adrpAdd (atom := init_tlsAtom) (pl := pl) (off := 0x188) hCode hPair (by decide) ?_
  have hPc190 : (base + BitVec.ofNat 64 0x188) + 8#64 = base + 0x190#64 := by bv_omega
  rw [hPc190]
  have hRb1' : rb1.writeReg64 (Reg.fromZRBits ((0#32).setWidth 5))
      (pl.resolveTarget (.atom builtin_tlsAtomId 0) 0) =
      { rb1 with x0 := pl.atomAddr builtin_tlsAtomId } := by
    simp [MachineRegs.writeReg64, MachineRegs.writeGpr, Reg.fromZRBits,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hRb1']
  let rb1' : MachineRegs := { rb1 with x0 := pl.atomAddr builtin_tlsAtomId }
  have hCs1' : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1'.x29 } rb1' :=
    ⟨hCs1.x19_eq, hCs1.x20_eq, hCs1.x21_eq, hCs1.x22_eq, hCs1.x23_eq, hCs1.x24_eq, hCs1.x25_eq,
     hCs1.x26_eq, hCs1.x27_eq, hCs1.x28_eq, hCs1.x29_eq, hCs1.sp_eq,
     hCs1.d8_eq, hCs1.d9_eq, hCs1.d10_eq, hCs1.d11_eq, hCs1.d12_eq, hCs1.d13_eq, hCs1.d14_eq, hCs1.d15_eq⟩
  exact init_tls_after_alloc_reaches_v4 pl ctx rb0 rb1' cap copySpec initTpSpec' Rcopy Rinit Rpost
    hCode hSp0Al hSp16 hCap hCopyStack hInitStack hCs1' hCopy hInitTp hAfterCopy hAfterInit

/-- Lowering of the large-`PT_TLS` `SYS_mmap` slow-path tail (`+0x140 .. +0x15c` → `+0x190 .. +0x1a0`)
    of `init_tlsAtom`: sets `x8 = 222` (`SYS_mmap`), `x0 = 0`, `x2 = 3` (`PROT_READ|PROT_WRITE`),
    `x3 = 0x22` (`MAP_PRIVATE|MAP_ANONYMOUS`), `x4 = -1`, `x5 = 0`, invokes `svc #0` via the
    caller-supplied syscall hypothesis `hMmap` (supporting both bounded `physMem ∗ vaSlotsAt vg 2`
    and `.oomAllowed`), branches to `+0x190`, and runs `bl __copy_tls`, `bl __init_tp`, and the
    V4 epilogue (`tbnz`/`ldp`/`ret`). -/
theorem init_tls_mmap_tail_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb1 : MachineRegs) (cap : Nat)
    (mmapPre Rshared : SepProp)
    (mmapPost : BitVec 64 → SepProp)
    (copySpec : BitVec 64 → AbiSpec)
    (initTpSpec' : BitVec 64 → AbiSpec)
    (Rcopy : BitVec 64 → SepProp)
    (Rinit : BitVec 64 → MachineRegs → SepProp)
    (Rpost : SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hSp16 : 16 ≤ rb0.sp.toNat)
    (hCap : 16 ≤ cap)
    (hCopyStack : ∀ mem, (copySpec mem).stackNeed ≤ cap - 16)
    (hInitStack : ∀ mem, (initTpSpec' mem).stackNeed ≤ cap - 16)
    (hCs1 : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1)
    (hMmap :
      let rbSvc : MachineRegs :=
        { rb1 with x8 := SYS_MMAP, x0 := 0#64, x2 := MMAP_PROT_RW,
                   x3 := MMAP_FLAGS_PRIVATE_ANON, x4 := 0xffffffffffffffff#64, x5 := 0#64 }
      (pl.atomAddr init_tlsAtom.id + 0x158#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x158#64)
        (codeAt (pl.atomAddr init_tlsAtom.id + 0x158#64) (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rbSvc ∗ mmapPre)
        (fun pc' => ⌜pc' = (pl.atomAddr init_tlsAtom.id + 0x158#64) + 4#64⌝ ∗
          ∃ₛ mem : BitVec 64, regsOwn { rbSvc with x0 := mem } ∗ mmapPost mem))
    (hCopy : ∀ mem, AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx (copySpec mem))
    (hInitTp : ∀ mem, AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx (initTpSpec' mem))
    (hAfterMmap : ∀ mem : BitVec 64,
      let rbM : MachineRegs :=
        { rb1 with x8 := SYS_MMAP, x0 := mem, x2 := MMAP_PROT_RW,
                   x3 := MMAP_FLAGS_PRIVATE_ANON, x4 := 0xffffffffffffffff#64, x5 := 0#64,
                   x30 := pl.atomAddr init_tlsAtom.id + 0x194#64 }
      (mmapPost mem ∗ Rshared) ⊢ (copySpec mem).pre rbM ∗ Rcopy mem)
    (hAfterCopy : ∀ (mem : BitVec 64) (rb2 : MachineRegs),
      let rbM : MachineRegs :=
        { rb1 with x8 := SYS_MMAP, x0 := mem, x2 := MMAP_PROT_RW,
                   x3 := MMAP_FLAGS_PRIVATE_ANON, x4 := 0xffffffffffffffff#64, x5 := 0#64,
                   x30 := pl.atomAddr init_tlsAtom.id + 0x194#64 }
      ((copySpec mem).post rbM rb2 ∗ Rcopy mem) ⊢
      (initTpSpec' mem).pre { rb2 with x30 := pl.atomAddr init_tlsAtom.id + 0x198#64 } ∗ Rinit mem rb2)
    (hAfterInit : ∀ (mem : BitVec 64) (rb2 rb3 : MachineRegs),
      ((initTpSpec' mem).post { rb2 with x30 := pl.atomAddr init_tlsAtom.id + 0x198#64 } rb3 ∗ Rinit mem rb2) ⊢
      ⌜rb3.x0 = 0#64⌝ ∗ Rpost) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        mmapPre ∗ Rshared)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Rpost) := by
  let base := pl.atomAddr init_tlsAtom.id
  -- `+0x140`: `movz x8, #0xde` (`SYS_mmap = 222`)
  refine step_atom_pure_noReloc (atom := init_tlsAtom) (pl := pl) (off := 0x140) hCode
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (inst := .moveWide .W64 .MOVZ (Reg.gpr 8) 0xde#16 0) (rb' := { rb1 with x8 := SYS_MMAP })
    (by decide +kernel) (by rfl) ?_
  rw [show (base + BitVec.ofNat 64 0x140) + 4#64 = base + BitVec.ofNat 64 0x144 by bv_omega]
  -- `+0x144`: `movz x0, #0x0`
  refine step_atom_pure_noReloc (atom := init_tlsAtom) (pl := pl) (off := 0x144) hCode
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (inst := .moveWide .W64 .MOVZ (Reg.gpr 0) 0#16 0) (rb' := { rb1 with x8 := SYS_MMAP, x0 := 0#64 })
    (by decide +kernel) (by rfl) ?_
  rw [show (base + BitVec.ofNat 64 0x144) + 4#64 = base + BitVec.ofNat 64 0x148 by bv_omega]
  -- `+0x148`: `movz x2, #0x3` (`MMAP_PROT_RW`)
  refine step_atom_pure_noReloc (atom := init_tlsAtom) (pl := pl) (off := 0x148) hCode
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (inst := .moveWide .W64 .MOVZ (Reg.gpr 2) 3#16 0)
    (rb' := { rb1 with x8 := SYS_MMAP, x0 := 0#64, x2 := MMAP_PROT_RW })
    (by decide +kernel) (by rfl) ?_
  rw [show (base + BitVec.ofNat 64 0x148) + 4#64 = base + BitVec.ofNat 64 0x14c by bv_omega]
  -- `+0x14c`: `movz x3, #0x22` (`MMAP_FLAGS_PRIVATE_ANON`)
  refine step_atom_pure_noReloc (atom := init_tlsAtom) (pl := pl) (off := 0x14c) hCode
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (inst := .moveWide .W64 .MOVZ (Reg.gpr 3) 0x22#16 0)
    (rb' := { rb1 with x8 := SYS_MMAP, x0 := 0#64, x2 := MMAP_PROT_RW, x3 := MMAP_FLAGS_PRIVATE_ANON })
    (by decide +kernel) (by rfl) ?_
  rw [show (base + BitVec.ofNat 64 0x14c) + 4#64 = base + BitVec.ofNat 64 0x150 by bv_omega]
  -- `+0x150`: `movn x4, #0x0` (`-1 = 0xffffffffffffffff#64`)
  refine step_atom_pure_noReloc (atom := init_tlsAtom) (pl := pl) (off := 0x150) hCode
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (inst := .moveWide .W64 .MOVN (Reg.gpr 4) 0#16 0)
    (rb' := { rb1 with x8 := SYS_MMAP, x0 := 0#64, x2 := MMAP_PROT_RW,
                       x3 := MMAP_FLAGS_PRIVATE_ANON, x4 := 0xffffffffffffffff#64 })
    (by decide +kernel) (by rfl) ?_
  rw [show (base + BitVec.ofNat 64 0x150) + 4#64 = base + BitVec.ofNat 64 0x154 by bv_omega]
  -- `+0x154`: `movz x5, #0x0`
  refine step_atom_pure_noReloc (atom := init_tlsAtom) (pl := pl) (off := 0x154) hCode
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (inst := .moveWide .W64 .MOVZ (Reg.gpr 5) 0#16 0)
    (rb' := { rb1 with x8 := SYS_MMAP, x0 := 0#64, x2 := MMAP_PROT_RW,
                       x3 := MMAP_FLAGS_PRIVATE_ANON, x4 := 0xffffffffffffffff#64, x5 := 0#64 })
    (by decide +kernel) (by rfl) ?_
  rw [show (base + BitVec.ofNat 64 0x154) + 4#64 = base + 0x158#64 by bv_omega]
  -- `+0x158`: `svc #0`
  have hSvcWord : word32OfBytesLE init_tlsAtom.bytes 0x158 = AtomSep.svc0InstrWord := by decide +kernel
  have hSvcCode : ctx ⊢ ⌜(base + 0x158#64).toNat % 4 = 0⌝ ∗
      codeAt (base + 0x158#64) (leBytes32 AtomSep.svc0InstrWord) := by
    rw [← hSvcWord]
    exact Entails.trans hCode
      (codeAtomLoaded_word_noReloc (atom := init_tlsAtom) (pl := pl) (off := 0x158)
        (by decide) (by decide +kernel) (by decide +kernel) (by decide))
  let rbSvc : MachineRegs :=
    { rb1 with x8 := SYS_MMAP, x0 := 0#64, x2 := MMAP_PROT_RW,
               x3 := MMAP_FLAGS_PRIVATE_ANON, x4 := 0xffffffffffffffff#64, x5 := 0#64 }
  let Rsvc : SepProp :=
    ctx ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
    ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ Rshared
  refine Reaches.mono_pre
    (P' := ⌜(base + 0x158#64).toNat % 4 = 0⌝ ∗
      ((codeAt (base + 0x158#64) (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rbSvc ∗ mmapPre) ∗ Rsvc))
    (by
      have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      refine Entails.trans (sepConj_mono_left _ hDup) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hSvcCode)) ?_
      dsimp only [rbSvc, Rsvc, SYS_MMAP, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON]
      sep_perm)
    (Reaches.pure_left fun hSvcAl => ?_)
  refine Reaches.bind (Reaches.frame Rsvc (hMmap hSvcAl)) fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = (base + 0x158#64) + 4#64⌝ ∗
      ∃ₛ mem : BitVec 64,
        ctx ∗ regsOwn { rbSvc with x0 := mem } ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        mmapPost mem ∗ Rshared)
    (by
      refine Entails.trans
        (Q := ⌜pc1 = (base + 0x158#64) + 4#64⌝ ∗
          ((∃ₛ mem : BitVec 64, regsOwn { rbSvc with x0 := mem } ∗ mmapPost mem) ∗ Rsvc))
        (by sep_perm) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun mem => Entails.trans ?_ (sepExists_intro _ mem)
      dsimp only [Rsvc]; sep_perm)
    (Reaches.pure_left fun hPc1 => ?_)
  subst hPc1
  refine Reaches.exists_left fun mem => ?_
  rw [show (base + 0x158#64) + 4#64 = base + BitVec.ofNat 64 0x15c by bv_omega]
  -- `+0x15c`: `b +0x190` (`offset = +0x34`)
  refine step_atom_pure_noReloc (atom := init_tlsAtom) (pl := pl) (off := 0x15c) hCode
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (inst := .b 0x34#64)
    (by decide +kernel) (by rfl) ?_
  rw [show (base + BitVec.ofNat 64 0x15c) + 0x34#64 = base + 0x190#64 by bv_omega]
  let rbAfter : MachineRegs := { rbSvc with x0 := mem }
  have hCsAfter : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rbAfter.x29 } rbAfter :=
    ⟨hCs1.x19_eq, hCs1.x20_eq, hCs1.x21_eq, hCs1.x22_eq, hCs1.x23_eq, hCs1.x24_eq, hCs1.x25_eq,
     hCs1.x26_eq, hCs1.x27_eq, hCs1.x28_eq, hCs1.x29_eq, hCs1.sp_eq,
     hCs1.d8_eq, hCs1.d9_eq, hCs1.d10_eq, hCs1.d11_eq, hCs1.d12_eq, hCs1.d13_eq, hCs1.d14_eq, hCs1.d15_eq⟩
  refine Reaches.mono_pre ?_
    (init_tls_after_alloc_reaches_v4 pl ctx rb0 rbAfter cap (copySpec mem) (initTpSpec' mem)
      (Rcopy mem) (Rinit mem) Rpost hCode hSp0Al hSp16 hCap (hCopyStack mem) (hInitStack mem)
      hCsAfter (hCopy mem) (hInitTp mem) (hAfterCopy mem) (hAfterInit mem))
  refine Entails.trans
    (Q := ctx ∗ regsOwn rbAfter ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
      ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      (mmapPost mem ∗ Rshared))
    (by dsimp only [rbAfter]; sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  exact hAfterMmap mem

end -- public section

end VerifiedLibraries.MuslRust.V4
