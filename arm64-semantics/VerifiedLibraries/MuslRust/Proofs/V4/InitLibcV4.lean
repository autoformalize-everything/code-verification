/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.InitLibcV4
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
public import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.V4.Arm64RulesAlu
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Core.ObjUnit
import ProofLib.Effects.Hoare
import ProofLib.IPM
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomRules
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering for `__init_libc` (`init_libcAtom`)

Kernel-verified (`decide +kernel`) L0 → L1 (`checkMuslAtom` / `checkInitLibcSeg`) and L1 → L2
(`checkRaise`) lowering certificates for GCC-compiled `init_libcAtom` (`__init_libc`, `118` insns,
`400`-byte frame + `96`-byte callee stack = `496`-byte `stackNeed`):
1. Whole-atom `init_libc_l2` and `init_libc_lower_l2` (`Arm64AbiLowerSoundTermTpidrWith` over
   `MuslFrameChunksAbLayout 400 496 initLibcChunks`),
2. Pre-`__init_tls` setup segment `init_libc_setup_l2` (`+0x00 .. +0x108`, blocks `0..16` ending at
   block `17` `off = 0x108`) with `tpidrOwn`-free lowering `init_libc_setup_reaches_v4` so
   `tpidrOwn .full oldTp` frames cleanly outside, and
3. Post-`__init_tls` segment `init_libc_post_tls_l2` (`+0x10c .. +0x1d4`, `6` blocks: `bl __init_ssp`,
   non-SUID checks, and epilogue `ldp`/`ldr`/`ldp`/`ret`) plus `init_libc_tail_reaches_v4`
   composing `+0x108` (`bl __init_tls`) with `init_libc_post_tls_reaches_v4`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

/-! ## 1. Shared Private Saved-Register Maps & Segment Shift Helper -/

private def initLibcSavedInReg : PreservedMap Arm64Loc :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def initLibcSavedSpilled : PreservedMap Arm64Loc :=
  [(.x 19, .spilled (-384) .w64), (.x 20, .spilled (-376) .w64),
   (.x 21, .spilled (-368) .w64), (.x 22, .inReg), (.x 23, .inReg),
   (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg), (.x 27, .inReg),
   (.x 28, .inReg), (.x 29, .spilled (-400) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

/-! ## 2. Exported Frame Chunks, Saved Slots, & L2 V4 Functions -/

public section

@[expose] def shiftTermDown (k : Nat) : Term → Term
  | .br tgt args => .br (tgt - k) args
  | .condBr c tBlk tArgs eBlk eArgs => .condBr c (tBlk - k) tArgs (eBlk - k) eArgs
  | t => t

@[expose] def shiftBlockDown (k : Nat) (b : V4Block) : V4Block :=
  { b with term := shiftTermDown k b.term }

/-- Stack frame layout for `init_libcAtom`: `5` callee-saved slots (`-400..-368`), `56`-byte
    padding (`-360..-304`), and `304`-byte local alloca `aux[38]` (`-304..0`). -/
@[expose] def initLibcChunks : List FrameChunk :=
  [.saved, .saved, .saved, .saved, .saved, .pad 56, .localAlloca 0 304]

/-- The five 8-byte spilled callee-saved/link register slots (`x29, x30, x19, x20, x21`) of
    `init_libcAtom`'s `400`-byte frame. -/
@[expose] def initLibcSavedSlots (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp + intToBv64 (-400)) .full (leBytes64 rb0.x29) ∗
  ptsTo (rb0.sp + intToBv64 (-392)) .full (leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp + intToBv64 (-384)) .full (leBytes64 rb0.x19) ∗
  ptsTo (rb0.sp + intToBv64 (-376)) .full (leBytes64 rb0.x20) ∗
  ptsTo (rb0.sp + intToBv64 (-368)) .full (leBytes64 rb0.x21)

/-- Pre-`__init_tls` setup segment L2 V4 CFG (`+0x00 .. +0x108`, blocks `0..16` exiting at
    block `17` `off = 0x108` with `x0 = aux`). -/
@[expose] def init_libc_setup_l2 : V4Fn :=
  { init_libc_l2 with
     blocks := init_libc_l2.blocks.take 17 ++ [{ params := [.int .w64], ops := [], term := .ret [0] }] }

/-- Post-`__init_tls` tail segment L2 V4 CFG (`+0x10c .. +0x1d4`, `6` blocks: `__init_ssp`,
    non-SUID checks, and epilogue `ret`), sliced from `init_libc_l2`. -/
@[expose] def init_libc_post_tls_l2 : V4Fn :=
  { init_libc_l2 with
    cc := 0,
    blocks := (init_libc_l2.blocks.drop 18).map (shiftBlockDown 18) }

end -- public section

/-! ## 3. Private Whole-Atom & Segment Cert 1 + Cert 2 Certificates -/

private def init_libc_setup_l1 : V4Fn :=
  { init_libc_l1 with
     blocks := init_libc_l1.blocks.take 17 ++ [{ params := [.int .w64], ops := [], term := .ret [0] }] }

private def init_libc_setup_hints : MuslAtomHints :=
  { init_libc_hints with
     callees := [{ sym := 1, target := .sym "memset" false, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv }],
     blocks := init_libc_hints.blocks.take 17 ++
       [{ off := 264, insnsLen := 0, entryLocs := [(.x 0, 0)], spOff := -400,
           saved := initLibcSavedSpilled, retState := .spilled (-392) .w64, freeSlots := [], dead := false }] }

private theorem init_libc_setup_cert2 :
    checkRaise .erased init_libc_setup_l1 L2Hints.default init_libc_setup_l2 = true := by
  decide +kernel

private def init_libc_post_tls_l1 : V4Fn :=
  { init_libc_l1 with
    cc := 0,
    blocks := (init_libc_l1.blocks.drop 18).map (shiftBlockDown 18) }

private def init_libc_post_tls_hints : MuslAtomHints :=
  { init_libc_hints with
     callees := [{ sym := 3, target := .sym "__init_ssp" true, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }],
     dataRefs := [],
     gotRefs := [],
     blocks := init_libc_hints.blocks.drop 18 }

private theorem init_libc_post_tls_cert2 :
    checkRaise .erased init_libc_post_tls_l1 L2Hints.default init_libc_post_tls_l2 = true := by
  decide +kernel

/-! ## 4. Whole-Atom Lowering (`init_libc_lower_l2`) -/

private theorem init_libc_veneers_emp (pl : LinkPlacement)
    (hVenMemset : pl.veneerAt init_libcAtom.id 0x28 = none)
    (hVenTls : pl.veneerAt init_libcAtom.id 0x108 = none)
    (hVenSsp : pl.veneerAt init_libcAtom.id 0x110 = none) :
    (emp : SepProp) ⊢ AtomVeneersLoaded init_libcAtom pl := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hRel : r ∈ init_libcAtom.relocs.filter (fun r => r.kind == .call26 || r.kind == .jump26) := by
    rw [List.mem_filter]
    exact ⟨hr, by rcases hkind with h | h <;> simp [h]⟩
  have hF : init_libcAtom.relocs.filter (fun r => r.kind == .call26 || r.kind == .jump26) =
      [{ offset := 0x28, kind := .call26, target := .sym "memset" false, addend := 0 },
       { offset := 0x108, kind := .call26, target := .sym "__init_tls" false, addend := 0 },
       { offset := 0x110, kind := .call26, target := .sym "__init_ssp" true, addend := 0 }] := by
    decide
  rw [hF] at hRel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hRel
  rcases hRel with rfl | rfl | rfl
  · exact hVenMemset
  · exact hVenTls
  · exact hVenSsp

public section

/-- Whole-atom placement-generic V4 lowering for `init_libcAtom` (`__init_libc`, `496`-byte
    `stackNeed`, exposing `MuslFrameChunksAbLayout 400 496 initLibcChunks`). -/
theorem init_libc_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded init_libcAtom pl)
    (hVenMemset : pl.veneerAt init_libcAtom.id 0x28 = none)
    (hVenTls : pl.veneerAt init_libcAtom.id 0x108 = none)
    (hVenSsp : pl.veneerAt init_libcAtom.id 0x110 = none)
    (hNdefSsp : pl.undefWeak "__init_ssp" = false)
    (hCallMemset : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 7 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memset")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallTls : ∀ (spec : V4CallSpec SepProp), envCtx.calls 2 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__init_tls")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 96 .sysv) spec))
    (hCallSsp : ∀ (spec : V4CallSpec SepProp), envCtx.calls 3 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__init_ssp")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 0 .sysv) spec))
    (hSym10 : envCtx.symAddr 10 = pl.symAddr "__libc")
    (hSym11 : envCtx.symAddr 11 = pl.symAddr "__hwcap")
    (hSym12 : envCtx.symAddr 12 = pl.symAddr "__sysinfo")
    (hGot20 : envCtx.symAddr 20 = pl.symAddr "__environ")
    (hGot21 : envCtx.symAddr 21 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__environ" false)))
    (hGot20Ctx : ctx ⊢ GotSlotFrozen pl (.sym "__environ" false))
    (hGot22 : envCtx.symAddr 22 = pl.symAddr "__progname_full")
    (hGot23 : envCtx.symAddr 23 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__progname_full" false)))
    (hGot22Ctx : ctx ⊢ GotSlotFrozen pl (.sym "__progname_full" false))
    (hGot24 : envCtx.symAddr 24 = pl.symAddr "__progname")
    (hGot25 : envCtx.symAddr 25 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__progname" false)))
    (hGot24Ctx : ctx ⊢ GotSlotFrozen pl (.sym "__progname" false)) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr init_libcAtom.id) ctx envCtx
      cc2_0 496 .sysv (MuslFrameChunksAbLayout 400 496 initLibcChunks) init_libc_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded init_libcAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (init_libc_veneers_emp pl hVenMemset hVenTls hVenSsp)
  have hLower1 : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr init_libcAtom.id) ctx envCtx
      cc2_0 496 .sysv (MuslFrameChunksAbLayout 400 496 initLibcChunks) init_libc_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidrWith onExit init_libcAtom pl ctx muslCcTable cc2_0
      init_libc_hints init_libc_l1 envCtx 96 (fun d => d.stackNeed) rfl (fun _ h => h)
      hCode hVen init_libc_cert1
      (by
        intro d hd
        simp only [init_libc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [init_libc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
          rw [callConvToCallSig?_cc3_1] at hSig
          injection hSig with hSigEq; subst hSigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallMemset spec hCall⟩
        · simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
          rw [callConvToCallSig?_cc1_0] at hSig
          injection hSig with hSigEq; subst hSigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallTls spec hCall⟩
        · simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
          rw [callConvToCallSig?_cc1_0] at hSig
          injection hSig with hSigEq; subst hSigEq
          refine ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hNdefSsp, ?_⟩
          have hTgt : pl.resolveTarget (.sym "__init_ssp" true) 0 = pl.symAddr "__init_ssp" := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          simpa only [hTgt] using hCallSsp spec hCall)
      (hStackBound := by decide)
      (hDataRefs := by
        intro desc hMem
        simp only [init_libc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym10]
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym11]
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym12])
      (hGotRefs := by
        intro desc hMem
        simp only [init_libc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · exact ⟨by simp [LinkPlacement.targetBase, hGot20], hGot21, hGot20Ctx⟩
        · exact ⟨by simp [LinkPlacement.targetBase, hGot22], hGot23, hGot22Ctx⟩
        · exact ⟨by simp [LinkPlacement.targetBase, hGot24], hGot25, hGot24Ctx⟩)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_libc_l2 init_libc_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_libc_l1 init_libc_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      init_libc_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := init_libc_l1)
    rfl (Entails.refl _) hRef hLower1

end -- public section

/-! ## 5. Unified Segment Checker (`+0x00 .. +0x108` & `+0x10c .. +0x1d4`) -/

private def segMcfg (hints : MuslAtomHints) (base : BitVec 64) : MachCFG Instr :=
  { entry := 0,
    blocks := hints.blocks.map fun bh =>
      { addr := base + BitVec.ofNat 64 bh.off, insns := [], staticPcs := [] } }

private def segEntryLocs (hints : MuslAtomHints) (b : BlockId) : LocMap Arm64Loc :=
  match hints.blocks[b]? with | some bh => bh.entryLocs | none => []

private def segBlkSpOff (hints : MuslAtomHints) (b : BlockId) : Int :=
  match hints.blocks[b]? with | some bh => bh.spOff | none => 0

private def segBlkSaved (hints : MuslAtomHints) (b : BlockId) : PreservedMap Arm64Loc :=
  match hints.blocks[b]? with | some bh => bh.saved | none => []

private def segBlkRetState (hints : MuslAtomHints) (b : BlockId) : SavedLocState :=
  match hints.blocks[b]? with | some bh => bh.retState | none => .inReg

private def segCheckTermFreeSlots (hints : MuslAtomHints) (retFreeSlots : List Int)
    (freeSlots : List Int) (term : Term) : Bool :=
  match term with
  | .ret _ => permSlots freeSlots retFreeSlots
  | .br tgt _ =>
      match hints.blocks[tgt]? with
      | some bh => permSlots freeSlots bh.freeSlots
      | none => false
  | .condBr _ tBlk _ eBlk _ =>
      match hints.blocks[tBlk]?, hints.blocks[eBlk]? with
      | some bh1, some bh2 => permSlots freeSlots bh1.freeSlots && permSlots freeSlots bh2.freeSlots
      | _, _ => false
  | _ => false

private def segCheckBlockInsns (hints : MuslAtomHints) (retFreeSlots : List Int) (term : Term) :
    Nat → Nat → Arm64StepState → List Int → List Op → Bool
  | 0, curOff, st, freeSlots, remOps =>
      checkArm64Fallthrough (segMcfg hints 0#64) (segEntryLocs hints) (segBlkSpOff hints)
        (segBlkSaved hints) (segBlkRetState hints) (BitVec.ofNat 64 curOff) st remOps term &&
      segCheckTermFreeSlots hints retFreeSlots freeSlots term
  | n + 1, curOff, st, freeSlots, remOps =>
      match relocSiteAt init_libcAtom.relocs curOff with
      | some r =>
          if r.kind == .call26 then
            match remOps with
            | op :: opsRest =>
                match checkArm64AtomCall26 init_libcAtom muslCcTable cc2_0 hints.toArm64Hints curOff st op with
                | some st' =>
                    freeSlots.isEmpty &&
                    arm64SavedMapEq st.savedMap initLibcSavedSpilled &&
                    SavedLocState.beq st.retState (.spilled (-392) .w64) &&
                    decide (r.addend = 0) &&
                    segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' freeSlots opsRest
                | none => false
            | [] => false
          else
            match checkMuslAtomSingleAdrp init_libcAtom cc2_0 hints curOff st remOps with
            | some (st', opsRest) =>
                segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' freeSlots opsRest
            | none =>
                match checkMuslAtomSingleAdrpGot init_libcAtom cc2_0 hints curOff st remOps with
                | some (st', opsRest) =>
                    segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' freeSlots opsRest
                | none =>
                    match checkMuslAtomSingleAddLo12 init_libcAtom cc2_0 hints curOff st remOps with
                    | some (st', opsRest) =>
                        segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' freeSlots opsRest
                    | none =>
                        match checkMuslAtomSingleGotLdr init_libcAtom cc2_0 hints curOff st remOps with
                        | some (st', opsRest) =>
                            segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' freeSlots opsRest
                        | none =>
                            match checkMuslAtomSingleLdstLo12 init_libcAtom cc2_0 hints curOff st remOps with
                            | some (st', opsRest) =>
                                segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' freeSlots opsRest
                            | none => false
      | none =>
          if decide (curOff % 4 = 0) && decide (curOff + 4 ≤ init_libcAtom.bytes.length) then
            match Arm64.decode (word32OfBytesLE init_libcAtom.bytes curOff) with
            | none => false
            | some insn =>
                if n == 0 &&
                   checkArm64Term cc2_0 (segMcfg hints 0#64) (segEntryLocs hints) (segBlkSpOff hints)
                     (segBlkSaved hints) (segBlkRetState hints) (BitVec.ofNat 64 curOff) insn st remOps term &&
                   segCheckTermFreeSlots hints retFreeSlots freeSlots term then
                  true
                else
                  match checkArm64PrologueStpSpill cc2_0 insn st with
                  | some (eaOff, st') =>
                      match removeSlot? eaOff freeSlots with
                      | some fs1 =>
                          match removeSlot? (eaOff + 8) fs1 with
                          | some fs2 =>
                              decide (st.spOffset % 16 = 0) &&
                              segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' fs2 remOps
                          | none => false
                      | none => false
                  | none =>
                      match checkArm64PrologueStrSpill cc2_0 insn st with
                      | some (eaOff, st') =>
                          match removeSlot? eaOff freeSlots with
                          | some fs1 =>
                              decide (st.spOffset % 16 = 0) &&
                              segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' fs1 remOps
                          | none => false
                      | none =>
                          match checkArm64EpilogueLdpReload cc2_0 insn st with
                          | some (eaOff, st') =>
                              decide (st.spOffset % 16 = 0) &&
                              segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' (eaOff :: (eaOff + 8) :: freeSlots) remOps
                          | none =>
                              match checkArm64EpilogueLdrReload cc2_0 insn st with
                              | some (eaOff, st') =>
                                  decide (st.spOffset % 16 = 0) &&
                                  segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' (eaOff :: freeSlots) remOps
                              | none =>
                                  if insnPcIrrel insn then
                                    match findArm64InsnSplit .erased cc2_0 0#64 insn st remOps with
                                    | some (st', _, opsRest) =>
                                        segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' freeSlots opsRest
                                    | none =>
                                        match findArm64MemExtInsnSplit cc2_0 (some (-304)) insn st remOps with
                                        | some (st', _, opsRest) =>
                                            segCheckBlockInsns hints retFreeSlots term n (curOff + 4) st' freeSlots opsRest
                                        | none => false
                                  else false
          else false

private def segCheckBlock (hints : MuslAtomHints) (retFreeSlots : List Int) (exitOff? : Option Nat)
    (h : Arm64AtomBlockHint) (blk : V4Block) : Bool :=
  if h.dead then
    blk.ops.isEmpty && (match blk.term with | .unreachable => true | _ => false)
  else
    match exitOff?, blk.term with
    | some exitOff, .ret [0] =>
        decide (h.off = exitOff) && decide (h.insnsLen = 0) &&
        decide (h.spOff = -400) &&
        (match h.entryLocs with | [(.x 0, 0)] => true | _ => false) &&
        arm64SavedMapEq h.saved initLibcSavedSpilled &&
        SavedLocState.beq h.retState (.spilled (-392) .w64) &&
        h.freeSlots.isEmpty && blk.ops.isEmpty
    | _, _ =>
        let st0 : Arm64StepState :=
          { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
            retState := h.retState, spills := [] }
        segCheckBlockInsns hints retFreeSlots blk.term h.insnsLen h.off st0 h.freeSlots blk.ops

private def segCheckBlocksAux (hints : MuslAtomHints) (retFreeSlots : List Int) (exitOff? : Option Nat) :
    List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
      segCheckBlock hints retFreeSlots exitOff? h b &&
      segCheckBlocksAux hints retFreeSlots exitOff? hs bs
  | _, _ => false

private theorem init_libc_setup_cert1 :
    segCheckBlocksAux init_libc_setup_hints [] (some 264)
      init_libc_setup_hints.blocks init_libc_setup_l1.blocks = true := by
  decide +kernel

private theorem init_libc_post_tls_cert1 :
    segCheckBlocksAux init_libc_post_tls_hints [-400, -392, -384, -376, -368] none
      init_libc_post_tls_hints.blocks init_libc_post_tls_l1.blocks = true := by
  decide +kernel

/-! ## 6. Unified Segment Soundness (`segBlockInsns_sound`) -/

private structure InitLibcFsOk (rb0 : MachineRegs) (ab0 : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) : Prop where
  entrySp_eq : fs.entrySp = rb0.sp
  retAddr_eq : fs.retAddr = rb0.x30
  ab_eq : fs.ab = ab0
  gpr_eq : ∀ n : Fin 31, 19 ≤ n.val → n.val ≤ 29 →
    fs.savedPreserved (.x n) = Arm64Loc.readMachineRegs rb0 (.x n)
  d_eq : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
    (fs.savedPreserved (.v n)).as128.truncate 64 =
      (Arm64Loc.readMachineRegs rb0 (.v n)).as128.truncate 64
  saved_ty : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty

private def InitLibcFsOk.updateV8To15 (fs : FrameState Arm64Loc) (rb' : MachineRegs) :
    FrameState Arm64Loc :=
  { fs with
    savedPreserved := fun l =>
      match l with
      | .v n => if 8 ≤ n.val ∧ n.val ≤ 15 then Arm64Loc.readMachineRegs rb' (.v n) else fs.savedPreserved l
      | _ => fs.savedPreserved l }

private theorem InitLibcFsOk.updateV8To15_ok {rb0 rb rb' : MachineRegs}
    {ab0 : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    (hFs : InitLibcFsOk rb0 ab0 fs)
    (hCs : CalleeSavedPreserved rb rb')
    (hV815 : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      Arm64Loc.readMachineRegs rb (.v n) = fs.savedPreserved (.v n)) :
    InitLibcFsOk rb0 ab0 (InitLibcFsOk.updateV8To15 fs rb') where
  entrySp_eq := hFs.entrySp_eq
  retAddr_eq := hFs.retAddr_eq
  ab_eq := hFs.ab_eq
  gpr_eq := fun n h1 h2 => hFs.gpr_eq n h1 h2
  d_eq := fun n h1 h2 => by
    have hD : (Arm64Loc.readMachineRegs rb' (.v n)).as128.truncate 64 =
        (Arm64Loc.readMachineRegs rb (.v n)).as128.truncate 64 := by
      rcases n with ⟨v, hv⟩
      dsimp only at h1 h2
      have hcases : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hCs.d8_eq
      · exact hCs.d9_eq
      · exact hCs.d10_eq
      · exact hCs.d11_eq
      · exact hCs.d12_eq
      · exact hCs.d13_eq
      · exact hCs.d14_eq
      · exact hCs.d15_eq
    simp only [InitLibcFsOk.updateV8To15, h1, h2, and_self, ↓reduceIte]
    rw [hD, hV815 n h1 h2, hFs.d_eq n h1 h2]
  saved_ty := fun l => by
    cases l with
    | v n =>
        simp only [InitLibcFsOk.updateV8To15]
        split
        · rfl
        · exact hFs.saved_ty (.v n)
    | _ => exact hFs.saved_ty _

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_emp : arm64V4Arch.logic.emp = emp := rfl
private theorem v4_pers (P : SepProp) : arm64V4Arch.logic.pers P = □ P := rfl
private theorem v4_sepExistsT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = ∃ₛ x, Φ x := rfl

private theorem seg_arm64WpSyscall_frame (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp) :
    (R ∗ arm64WpSyscall lm cfg onExit nr args k) ⊢
      arm64WpSyscall lm cfg onExit nr args (fun r => R ∗ k r) :=
  arm64WpSyscall_frame lm cfg onExit R nr args k

private theorem freeSlotsRes_removeSlot (sp : BitVec 64) (off : Int) :
    ∀ (slots slots' : List Int), removeSlot? off slots = some slots' →
      freeSlotsRes sp slots ⊢ ptsToUninit (sp + intToBv64 off) 8 ∗ freeSlotsRes sp slots'
  | [], _, h => by simp [removeSlot?] at h
  | x :: xs, slots', h => by
      simp only [removeSlot?] at h
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq; subst heq
        cases h; exact Entails.refl _
      · cases hrec : removeSlot? off xs with
        | none => simp [hrec] at h
        | some xs' =>
            simp only [hrec, Option.map_some, Option.some.injEq] at h; subst h
            dsimp only [freeSlotsRes]
            refine Entails.trans (sepConj_mono_right _ (freeSlotsRes_removeSlot sp off xs xs' hrec)) ?_
            sep_perm

private theorem freeSlotsRes_perm (sp : BitVec 64) :
    ∀ (s1 s2 : List Int), permSlots s1 s2 = true → freeSlotsRes sp s1 ⊢ freeSlotsRes sp s2
  | [], [], _ => Entails.refl _
  | [], _ :: _, h => by simp [permSlots] at h
  | x :: xs, ys, h => by
      simp only [permSlots] at h
      cases hrem : removeSlot? x ys with
      | none => simp [hrem] at h
      | some ys' =>
          simp only [hrem] at h
          have hInv : ∀ (a : Int) (zs zs' : List Int), removeSlot? a zs = some zs' →
              ptsToUninit (sp + intToBv64 a) 8 ∗ freeSlotsRes sp zs' ⊢ freeSlotsRes sp zs := by
            intro a zs
            induction zs with
            | nil => intro zs' hr; simp [removeSlot?] at hr
            | cons z zrest ih =>
                intro zs' hr
                simp only [removeSlot?] at hr
                split at hr
                · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
                  cases hr; exact Entails.refl _
                · cases h2 : removeSlot? a zrest with
                  | none => simp [h2] at hr
                  | some zrest' =>
                      simp only [h2, Option.map_some, Option.some.injEq] at hr; subst hr
                      dsimp only [freeSlotsRes]
                      refine Entails.trans (by sep_perm : _ ⊢
                        ptsToUninit (sp + intToBv64 z) 8 ∗
                        (ptsToUninit (sp + intToBv64 a) 8 ∗ freeSlotsRes sp zrest')) ?_
                      exact sepConj_mono_right _ (ih zrest' h2)
          dsimp only [freeSlotsRes]
          exact Entails.trans (sepConj_mono_right _ (freeSlotsRes_perm sp xs ys' h))
            (hInv x ys ys' hrem)

private theorem segCheckTermFreeSlots_jump {hints : MuslAtomHints} {retFreeSlots freeSlots : List Int}
    {term : Term} {tgt : BlockId} {bh : Arm64AtomBlockHint}
    (h : segCheckTermFreeSlots hints retFreeSlots freeSlots term = true)
    (hMem : tgt ∈ termTargets term) (hBh : hints.blocks[tgt]? = some bh) :
    permSlots freeSlots bh.freeSlots = true := by
  cases term with
  | br b args =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      simp only [segCheckTermFreeSlots, hBh] at h; exact h
  | condBr c tBlk tArgs eBlk eArgs =>
      simp only [segCheckTermFreeSlots] at h
      cases h1 : hints.blocks[tBlk]? <;> cases h2 : hints.blocks[eBlk]? <;> simp [h1, h2] at h
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · rw [hBh] at h1; cases h1; exact h.1
      · rw [hBh] at h2; cases h2; exact h.2
  | ret _ => simp [termTargets] at hMem
  | tailCall _ _ _ => simp [segCheckTermFreeSlots] at h
  | tailCallInd _ _ _ => simp [segCheckTermFreeSlots] at h
  | switch _ _ _ => simp [segCheckTermFreeSlots] at h
  | unreachable => simp [termTargets] at hMem

private theorem segCheckTermFreeSlots_ret {hints : MuslAtomHints} {retFreeSlots freeSlots : List Int}
    {vs : List VarId}
    (h : segCheckTermFreeSlots hints retFreeSlots freeSlots (.ret vs) = true) :
    permSlots freeSlots retFreeSlots = true := h

private theorem findArm64MemExtInsnSplitAux_sound (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState)
    (revPref rem ops1 opsRest : List Op)
    (h : findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref rem = some (st', ops1, opsRest)) :
    checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧
    revPref.reverse ++ rem = ops1 ++ opsRest := by
  induction rem generalizing revPref with
  | nil =>
      simp only [findArm64MemExtInsnSplitAux] at h
      cases hchk : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | none => simp [hchk] at h
      | some st0 =>
          simp only [hchk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hchk, by simp⟩
  | cons op rest ih =>
      simp only [findArm64MemExtInsnSplitAux] at h
      cases hchk : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | some st0 =>
          simp only [hchk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hchk, rfl⟩
      | none =>
          simp only [hchk] at h
          obtain ⟨h1, h2⟩ := ih (op :: revPref) h
          exact ⟨h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩

private theorem findArm64MemExtInsnSplit_sound (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState)
    (ops ops1 opsRest : List Op)
    (h : findArm64MemExtInsnSplit cc localBaseOff? insn st ops = some (st', ops1, opsRest)) :
    checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧ ops = ops1 ++ opsRest :=
  findArm64MemExtInsnSplitAux_sound cc localBaseOff? insn st st' [] ops ops1 opsRest h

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

private theorem segMcfg_getElem? (hints : MuslAtomHints) (base : BitVec 64) (tgt : BlockId) :
    (segMcfg hints base).blocks[tgt]? =
      hints.blocks[tgt]?.map fun bh =>
        { addr := base + BitVec.ofNat 64 bh.off, insns := [], staticPcs := [] } := by
  simp [segMcfg]

private theorem segBranchTarget_shiftBase (hints : MuslAtomHints) (base : BitVec 64)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState) (targetPc : BitVec 64)
    (tgt : BlockId) (args : List VarId)
    (h : checkBranchTarget (segMcfg hints 0#64) (segEntryLocs hints) (segBlkSpOff hints)
      (segBlkSaved hints) (segBlkRetState hints) locMap st targetPc tgt args = true) :
    checkBranchTarget (segMcfg hints base) (segEntryLocs hints) (segBlkSpOff hints)
      (segBlkSaved hints) (segBlkRetState hints) locMap st (base + targetPc) tgt args = true := by
  simp only [checkBranchTarget, segMcfg_getElem?] at h ⊢
  cases hBh : hints.blocks[tgt]? with
  | none => simp [hBh] at h
  | some bh =>
      simp only [hBh, Option.map_some, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rcases h with ⟨⟨⟨⟨hPc, hArgs⟩, hSp⟩, hSv⟩, hRt⟩
      refine ⟨⟨⟨⟨?_, hArgs⟩, hSp⟩, hSv⟩, hRt⟩
      rw [BitVec.zero_add] at hPc; rw [hPc]

private theorem segFallthrough_shiftBase (hints : MuslAtomHints) (base : BitVec 64)
    (curPc : BitVec 64) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Fallthrough (segMcfg hints 0#64) (segEntryLocs hints) (segBlkSpOff hints)
      (segBlkSaved hints) (segBlkRetState hints) curPc st ops term = true) :
    checkArm64Fallthrough (segMcfg hints base) (segEntryLocs hints) (segBlkSpOff hints)
      (segBlkSaved hints) (segBlkRetState hints) (base + curPc) st ops term = true := by
  cases ops with
  | cons _ _ => simp [checkArm64Fallthrough] at h
  | nil =>
      cases term with
      | br tgt args =>
          simp only [checkArm64Fallthrough] at h ⊢
          exact segBranchTarget_shiftBase hints base st.locMap st curPc tgt args h
      | _ => simp [checkArm64Fallthrough] at h

private theorem segTerm_shiftBase (hints : MuslAtomHints) (base : BitVec 64)
    (curPc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Term cc2_0 (segMcfg hints 0#64) (segEntryLocs hints) (segBlkSpOff hints)
      (segBlkSaved hints) (segBlkRetState hints) curPc insn st ops term = true) :
    checkArm64Term cc2_0 (segMcfg hints base) (segEntryLocs hints) (segBlkSpOff hints)
      (segBlkSaved hints) (segBlkRetState hints) (base + curPc) insn st ops term = true := by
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
              exact segBranchTarget_shiftBase hints base st.locMap st (curPc + offset) tgt argVars h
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
                exact segBranchTarget_shiftBase hints base _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact segBranchTarget_shiftBase hints base _ st _ elseBlk elseArgs h.2
      | cbz w isNZ rt offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64CbzOps w isNZ rt st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact segBranchTarget_shiftBase hints base _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact segBranchTarget_shiftBase hints base _ st _ elseBlk elseArgs h.2
      | tbz w isNZ rt bitPos offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64TbzOps isNZ rt bitPos st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact segBranchTarget_shiftBase hints base _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact segBranchTarget_shiftBase hints base _ st _ elseBlk elseArgs h.2
      | _ => simp [checkArm64Term] at h

private def checkNoBadSvcAux : Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | n + 1, bs =>
      let w := word32OfBytesLE bs 0
      (Arm64.decode w != some (.system false 0#16) || w == AtomSep.svc0InstrWord) &&
      checkNoBadSvcAux n (bs.drop 4)

private theorem checkNoBadSvcAux_ok : checkNoBadSvcAux 118 init_libcAtom.bytes = true := by
  decide +kernel

private theorem word32OfBytesLE_drop_add (bs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE (bs.drop off) 0 = word32OfBytesLE bs off := by
  simp [word32OfBytesLE, Nat.zero_add]

private theorem checkNoBadSvcAux_get :
    ∀ (n k : Nat) (bs : List (BitVec 8)),
      checkNoBadSvcAux n bs = true → k < n →
      Arm64.decode (word32OfBytesLE bs (4 * k)) = some (.system false 0#16) →
      word32OfBytesLE bs (4 * k) = AtomSep.svc0InstrWord
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ + 1, 0, bs, h, _, hdec => by
      simp only [checkNoBadSvcAux, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
      simp only [Nat.mul_zero] at hdec ⊢
      rcases h.1 with hne | heq
      · exact absurd hdec hne
      · exact heq
  | n + 1, k + 1, bs, h, hk, hdec => by
      simp only [checkNoBadSvcAux, Bool.and_eq_true] at h
      have h1 := checkNoBadSvcAux_get n k (bs.drop 4) h.2 (Nat.lt_of_succ_lt_succ hk)
      have hw : word32OfBytesLE (bs.drop 4) (4 * k) = word32OfBytesLE bs (4 * (k + 1)) := by
        rw [← word32OfBytesLE_drop_add, List.drop_drop, word32OfBytesLE_drop_add,
          show 4 + 4 * k = 4 * (k + 1) by omega]
      rw [hw] at h1
      exact h1 hdec

private theorem seg_codeAtomLoaded_decoded {pl : LinkPlacement} {off : Nat} {insn : Instr}
    (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ init_libcAtom.bytes.length)
    (hnone : relocSiteAt init_libcAtom.relocs off = none)
    (hdec : Arm64.decode (word32OfBytesLE init_libcAtom.bytes off) = some insn) :
    CodeAtomLoaded init_libcAtom pl ⊢
      arm64DecodedAt (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 off) insn := by
  have hlen : init_libcAtom.bytes.length = 472 := by decide +kernel
  have hsvc : insn = .system false 0#16 →
      word32OfBytesLE init_libcAtom.bytes off = AtomSep.svc0InstrWord := by
    intro hEq; subst hEq
    have hk : off / 4 < 118 := by omega
    have hmul : 4 * (off / 4) = off := by omega
    have hdec' : Arm64.decode (word32OfBytesLE init_libcAtom.bytes (4 * (off / 4))) =
        some (.system false 0#16) := by rwa [hmul]
    simpa [hmul] using checkNoBadSvcAux_get 118 (off / 4) init_libcAtom.bytes checkNoBadSvcAux_ok hk hdec'
  refine Entails.trans (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone (by decide)) ?_
  refine pure_sepConj_elim_left fun hAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE init_libcAtom.bytes off))
  exact pure_sepConj_intro_left ⟨hAl, hdec, hsvc⟩ Entails.rfl

private theorem seg_l1Ctx_dup_step {ctx : SepProp} {pc : BitVec 64} {insn : Instr}
    (hCode : ctx ⊢ arm64DecodedAt pc insn) :
    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) := by
  dsimp only [l1Ctx]
  rw [arm64L0Machine_ditCtx_erased]
  have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
  have hDup : (□ (effErased ∗ ctx)) ⊢ ((□ (effErased ∗ ctx)) ∗ (□ (effErased ∗ ctx))) :=
    Entails.of_eq (pers_dup _)
  have hExt : (□ (effErased ∗ ctx)) ⊢ (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) :=
    Entails.trans (pers_elim _) (sepConj_mono hMode hCode)
  refine Entails.trans (sepConj_mono_left _ (Entails.trans hDup (sepConj_mono_right _ hDup))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ hExt))) ?_
  change ((□ (effErased ∗ ctx) ∗ (□ (effErased ∗ ctx) ∗ (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn))) ∗ emp) ⊢
    ((□ (effErased ∗ ctx) ∗ emp) ∗ (□ (effErased ∗ ctx) ∗ emp) ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn)
  sep_perm

private theorem seg_sp_aligned {sp0 : BitVec 64} {spOff : Int}
    (hSpAl : sp0.toNat % 16 = 0) (hOffAl : spOff % 16 = 0) :
    ((sp0 + intToBv64 spOff) &&& 0xf#64) == 0#64 := by
  have hMod : (sp0 + intToBv64 spOff).toNat % 16 = 0 := by
    simp only [intToBv64, BitVec.toNat_add, BitVec.toNat_ofInt]
    have h2 : (2 ^ 64 : Int) = 16 * 2 ^ 60 := by decide
    have hModInt : (spOff % ((2 ^ 64 : Nat) : Int)) % 16 = 0 := by omega
    have hNat : (spOff % ((2 ^ 64 : Nat) : Int)).toNat % 16 = 0 := by omega
    omega
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 15 from rfl,
    Nat.and_two_pow_sub_one_eq_mod _ 4]
  simpa using hMod

private theorem seg_preserved_of_spilled {rb0 rb : MachineRegs} {ab0 : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {s : _root_.Arm64.State}
    (hFs : InitLibcFsOk rb0 ab0 fs)
    (hRb : MachineRegs.ofState s = rb)
    (hSpS : s.sp = rb0.sp - 0x190#64) :
    (PreservedMap.interp arm64L0Machine (fs.withSpOffset (-400)) initLibcSavedSpilled s ∗
      retAddrRes arm64L0Machine cc2_0 (fs.withSpOffset (-400)) (.spilled (-392) .w64) s) ⊢
    (⌜CalleeSavedPreserved
        { rb0 with sp := rb0.sp - 0x190#64, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29 }
        rb⌝ ∗
      initLibcSavedSlots rb0) := by
  dsimp only [initLibcSavedSpilled, PreservedMap.interp, PreservedMap.entryRes, retAddrRes,
    cc2_0, aapcs64CallConv, mkArm64CallConv, arm64L0Machine, FrameState.withSpOffset, initLibcSavedSlots]
  rw [hFs.entrySp_eq, hFs.retAddr_eq]
  have hLocEq : ∀ l : Arm64Loc, Arm64Loc.readLoc s l = Arm64Loc.readMachineRegs rb l := fun l => by
    rw [← hRb, Arm64Loc.readMachineRegs_ofState]
  have hGpr : ∀ n : Fin 31, 19 ≤ n.val → n.val ≤ 29 →
      fs.savedPreserved (.x n) = Arm64Loc.readMachineRegs rb0 (.x n) := hFs.gpr_eq
  simp only [hLocEq, hGpr 19 (by decide) (by decide),
    hGpr 20 (by decide) (by decide), hGpr 21 (by decide) (by decide),
    hGpr 22 (by decide) (by decide), hGpr 23 (by decide) (by decide),
    hGpr 24 (by decide) (by decide), hGpr 25 (by decide) (by decide),
    hGpr 26 (by decide) (by decide), hGpr 27 (by decide) (by decide),
    hGpr 28 (by decide) (by decide), hGpr 29 (by decide) (by decide),
    Arm64Loc.readMachineRegs, Val.encodeLE, v4_sepConj, v4_pure, v4_emp]
  have hSpEq : rb.sp = rb0.sp - 0x190#64 := by
    have := congrArg MachineRegs.sp hRb; simpa [MachineRegs.ofState, hSpS] using this.symm
  have hRet : (Val.int .w64 rb0.x30).as64 = rb0.x30 := rfl
  change
    ((ptsTo (rb0.sp + intToBv64 (-384)) .full (leBytes64 rb0.x19) ∗
      ptsTo (rb0.sp + intToBv64 (-376)) .full (leBytes64 rb0.x20) ∗
      ptsTo (rb0.sp + intToBv64 (-368)) .full (leBytes64 rb0.x21) ∗
      ⌜Val.int .w64 rb.x22 = Val.int .w64 rb0.x22⌝ ∗
      ⌜Val.int .w64 rb.x23 = Val.int .w64 rb0.x23⌝ ∗
      ⌜Val.int .w64 rb.x24 = Val.int .w64 rb0.x24⌝ ∗
      ⌜Val.int .w64 rb.x25 = Val.int .w64 rb0.x25⌝ ∗
      ⌜Val.int .w64 rb.x26 = Val.int .w64 rb0.x26⌝ ∗
      ⌜Val.int .w64 rb.x27 = Val.int .w64 rb0.x27⌝ ∗
      ⌜Val.int .w64 rb.x28 = Val.int .w64 rb0.x28⌝ ∗
      ptsTo (rb0.sp + intToBv64 (-400)) .full (leBytes64 rb0.x29) ∗
      ⌜Val.v128 rb.simd.v8 = fs.savedPreserved (.v 8)⌝ ∗
      ⌜Val.v128 rb.simd.v9 = fs.savedPreserved (.v 9)⌝ ∗
      ⌜Val.v128 rb.simd.v10 = fs.savedPreserved (.v 10)⌝ ∗
      ⌜Val.v128 rb.simd.v11 = fs.savedPreserved (.v 11)⌝ ∗
      ⌜Val.v128 rb.simd.v12 = fs.savedPreserved (.v 12)⌝ ∗
      ⌜Val.v128 rb.simd.v13 = fs.savedPreserved (.v 13)⌝ ∗
      ⌜Val.v128 rb.simd.v14 = fs.savedPreserved (.v 14)⌝ ∗
      ⌜Val.v128 rb.simd.v15 = fs.savedPreserved (.v 15)⌝ ∗ emp) ∗
     ptsTo (rb0.sp + intToBv64 (-392)) .full (leBytes64 rb0.x30)) ⊢ _
  refine Entails.trans
    (Q := ⌜Val.int .w64 rb.x22 = Val.int .w64 rb0.x22⌝ ∗
      ⌜Val.int .w64 rb.x23 = Val.int .w64 rb0.x23⌝ ∗
      ⌜Val.int .w64 rb.x24 = Val.int .w64 rb0.x24⌝ ∗
      ⌜Val.int .w64 rb.x25 = Val.int .w64 rb0.x25⌝ ∗
      ⌜Val.int .w64 rb.x26 = Val.int .w64 rb0.x26⌝ ∗
      ⌜Val.int .w64 rb.x27 = Val.int .w64 rb0.x27⌝ ∗
      ⌜Val.int .w64 rb.x28 = Val.int .w64 rb0.x28⌝ ∗
      ⌜Val.v128 rb.simd.v8 = fs.savedPreserved (.v 8)⌝ ∗
      ⌜Val.v128 rb.simd.v9 = fs.savedPreserved (.v 9)⌝ ∗
      ⌜Val.v128 rb.simd.v10 = fs.savedPreserved (.v 10)⌝ ∗
      ⌜Val.v128 rb.simd.v11 = fs.savedPreserved (.v 11)⌝ ∗
      ⌜Val.v128 rb.simd.v12 = fs.savedPreserved (.v 12)⌝ ∗
      ⌜Val.v128 rb.simd.v13 = fs.savedPreserved (.v 13)⌝ ∗
      ⌜Val.v128 rb.simd.v14 = fs.savedPreserved (.v 14)⌝ ∗
      ⌜Val.v128 rb.simd.v15 = fs.savedPreserved (.v 15)⌝ ∗
      (ptsTo (rb0.sp + intToBv64 (-400)) .full (leBytes64 rb0.x29) ∗
       ptsTo (rb0.sp + intToBv64 (-392)) .full (leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp + intToBv64 (-384)) .full (leBytes64 rb0.x19) ∗
       ptsTo (rb0.sp + intToBv64 (-376)) .full (leBytes64 rb0.x20) ∗
       ptsTo (rb0.sp + intToBv64 (-368)) .full (leBytes64 rb0.x21)))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun h22 => pure_sepConj_elim_left fun h23 =>
    pure_sepConj_elim_left fun h24 => pure_sepConj_elim_left fun h25 =>
    pure_sepConj_elim_left fun h26 => pure_sepConj_elim_left fun h27 =>
    pure_sepConj_elim_left fun h28 => pure_sepConj_elim_left fun hv8 =>
    pure_sepConj_elim_left fun hv9 => pure_sepConj_elim_left fun hv10 =>
    pure_sepConj_elim_left fun hv11 => pure_sepConj_elim_left fun hv12 =>
    pure_sepConj_elim_left fun hv13 => pure_sepConj_elim_left fun hv14 =>
    pure_sepConj_elim_left fun hv15 => ?_
  have h22' : rb.x22 = rb0.x22 := by injection h22
  have h23' : rb.x23 = rb0.x23 := by injection h23
  have h24' : rb.x24 = rb0.x24 := by injection h24
  have h25' : rb.x25 = rb0.x25 := by injection h25
  have h26' : rb.x26 = rb0.x26 := by injection h26
  have h27' : rb.x27 = rb0.x27 := by injection h27
  have h28' : rb.x28 = rb0.x28 := by injection h28
  have hD : ∀ (v : BitVec 128) (n : Fin 32) (h1 : 8 ≤ n.val) (h2 : n.val ≤ 15),
      Val.v128 v = fs.savedPreserved (.v n) →
      v.truncate 64 = (Arm64Loc.readMachineRegs rb0 (.v n)).as128.truncate 64 := by
    intro v n h1 h2 hEq
    have := congrArg (fun x => x.as128.truncate 64) hEq
    simpa [Val.as128] using this.trans (hFs.d_eq n h1 h2)
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, h22', h23', h24', h25', h26', h27', h28', rfl, hSpEq,
     hD _ 8 (by decide) (by decide) hv8,
     hD _ 9 (by decide) (by decide) hv9,
     hD _ 10 (by decide) (by decide) hv10,
     hD _ 11 (by decide) (by decide) hv11,
     hD _ 12 (by decide) (by decide) hv12,
     hD _ 13 (by decide) (by decide) hv13,
     hD _ 14 (by decide) (by decide) hv14,
     hD _ 15 (by decide) (by decide) hv15⟩
    (Entails.refl _)

private theorem seg_spilled_of_preserved {rb0 rb : MachineRegs} {ab0 : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {s : _root_.Arm64.State}
    (hFs : InitLibcFsOk rb0 ab0 fs)
    (hRb : MachineRegs.ofState s = rb)
    (hCs : CalleeSavedPreserved
      { rb0 with sp := rb0.sp - 0x190#64, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29 }
      rb)
    (hV815 : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      Arm64Loc.readMachineRegs rb (.v n) = fs.savedPreserved (.v n)) :
    initLibcSavedSlots rb0 ⊢
      (PreservedMap.interp arm64L0Machine (fs.withSpOffset (-400)) initLibcSavedSpilled s ∗
        retAddrRes arm64L0Machine cc2_0 (fs.withSpOffset (-400)) (.spilled (-392) .w64) s) := by
  dsimp only [initLibcSavedSpilled, PreservedMap.interp, PreservedMap.entryRes, retAddrRes,
    cc2_0, aapcs64CallConv, mkArm64CallConv, arm64L0Machine, FrameState.withSpOffset, initLibcSavedSlots]
  rw [hFs.entrySp_eq, hFs.retAddr_eq]
  have hLocEq : ∀ l : Arm64Loc, Arm64Loc.readLoc s l = Arm64Loc.readMachineRegs rb l := fun l => by
    rw [← hRb, Arm64Loc.readMachineRegs_ofState]
  have hGpr : ∀ n : Fin 31, 19 ≤ n.val → n.val ≤ 29 →
      fs.savedPreserved (.x n) = Arm64Loc.readMachineRegs rb0 (.x n) := hFs.gpr_eq
  simp only [hLocEq]
  rw [hV815 8 (by decide) (by decide), hV815 9 (by decide) (by decide),
      hV815 10 (by decide) (by decide), hV815 11 (by decide) (by decide),
      hV815 12 (by decide) (by decide), hV815 13 (by decide) (by decide),
      hV815 14 (by decide) (by decide), hV815 15 (by decide) (by decide)]
  simp only [hGpr 19 (by decide) (by decide),
    hGpr 20 (by decide) (by decide), hGpr 21 (by decide) (by decide),
    hGpr 22 (by decide) (by decide), hGpr 23 (by decide) (by decide),
    hGpr 24 (by decide) (by decide), hGpr 25 (by decide) (by decide),
    hGpr 26 (by decide) (by decide), hGpr 27 (by decide) (by decide),
    hGpr 28 (by decide) (by decide), hGpr 29 (by decide) (by decide),
    Arm64Loc.readMachineRegs, Val.encodeLE, v4_sepConj, v4_pure, v4_emp]
  change _ ⊢
    ((ptsTo (rb0.sp + intToBv64 (-384)) .full (leBytes64 rb0.x19) ∗
      ptsTo (rb0.sp + intToBv64 (-376)) .full (leBytes64 rb0.x20) ∗
      ptsTo (rb0.sp + intToBv64 (-368)) .full (leBytes64 rb0.x21) ∗
      ⌜Val.int .w64 rb.x22 = Val.int .w64 rb0.x22⌝ ∗
      ⌜Val.int .w64 rb.x23 = Val.int .w64 rb0.x23⌝ ∗
      ⌜Val.int .w64 rb.x24 = Val.int .w64 rb0.x24⌝ ∗
      ⌜Val.int .w64 rb.x25 = Val.int .w64 rb0.x25⌝ ∗
      ⌜Val.int .w64 rb.x26 = Val.int .w64 rb0.x26⌝ ∗
      ⌜Val.int .w64 rb.x27 = Val.int .w64 rb0.x27⌝ ∗
      ⌜Val.int .w64 rb.x28 = Val.int .w64 rb0.x28⌝ ∗
      ptsTo (rb0.sp + intToBv64 (-400)) .full (leBytes64 rb0.x29) ∗
      ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ emp) ∗
     ptsTo (rb0.sp + intToBv64 (-392)) .full (leBytes64 rb0.x30))
  rw [hCs.x22_eq, hCs.x23_eq, hCs.x24_eq, hCs.x25_eq, hCs.x26_eq, hCs.x27_eq, hCs.x28_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (rb0.sp + intToBv64 (-384)) .full (leBytes64 rb0.x19) ∗
     ptsTo (rb0.sp + intToBv64 (-376)) .full (leBytes64 rb0.x20) ∗
     ptsTo (rb0.sp + intToBv64 (-368)) .full (leBytes64 rb0.x21) ∗
     emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗
     ptsTo (rb0.sp + intToBv64 (-400)) .full (leBytes64 rb0.x29) ∗
     emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp) ∗
    ptsTo (rb0.sp + intToBv64 (-392)) .full (leBytes64 rb0.x30)) ?_
  refine sepConj_mono_left _ ?_
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl)
    (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl) (sepConj_mono (pure_intro rfl)
    (sepConj_mono (pure_intro rfl) (sepConj_mono (Entails.refl _)
    (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial)
    (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial)
    (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (Entails.refl _)))))))))))))))))))

private theorem arm64LocEq_eq {a b : Arm64Loc} (h : arm64LocEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [arm64LocEq, arm64LocIdx] at h <;>
    first | rfl | exact congrArg _ (Fin.ext h) | omega

private theorem savedLocState_beq_eq {a b : SavedLocState} (h : SavedLocState.beq a b = true) :
    a = b := by
  cases a <;> cases b <;> simp [SavedLocState.beq] at h
  · rfl
  · rcases h with ⟨rfl, h2⟩
    rename_i w1 w2
    have hw : w1 = w2 := by cases w1 <;> cases w2 <;> simp [memWEq] at h2 <;> rfl
    rw [hw]

private theorem arm64SavedMapEq_eq :
    ∀ {m1 m2 : PreservedMap Arm64Loc}, arm64SavedMapEq m1 m2 = true → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [arm64SavedMapEq] at h
  | _ :: _, [], h => by simp [arm64SavedMapEq] at h
  | (l1, s1) :: r1, (l2, s2) :: r2, h => by
      simp only [arm64SavedMapEq, Bool.and_eq_true] at h
      rw [arm64LocEq_eq h.1.1, savedLocState_beq_eq h.1.2, arm64SavedMapEq_eq h.2]

private theorem checkLocsVars_envGetList {locMap : LocMap Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s) :
    ∀ {locs : List Arm64Loc} {vars : List VarId},
      checkLocsVars locMap locs vars = true →
      locs.map (Arm64Loc.readLoc s) = envGetList env vars
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [checkLocsVars] at h
  | _ :: _, [], h => by simp [checkLocsVars] at h
  | l :: ls, v :: vs, h => by
      simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
      simp only [List.map_cons, envGetList]
      rw [hMatch l v h.1, checkLocsVars_envGetList hMatch h.2]

private theorem readCallConvArgs_writeX30 (rb : MachineRegs) (v : BitVec 64) :
    ∀ {locs : List Arm64Loc},
      (locs.any fun l => arm64LocEq l Arm64Loc.x30) = false →
      locs.map (Arm64Loc.readMachineRegs { rb with x30 := v }) =
        locs.map (Arm64Loc.readMachineRegs rb)
  | [], _ => rfl
  | l :: ls, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      have hl : Arm64Loc.readMachineRegs { rb with x30 := v } l = Arm64Loc.readMachineRegs rb l := by
        cases l with
        | x n =>
            have hne : n ≠ ⟨30, by decide⟩ := by
              intro heq; subst heq; simp [arm64LocEq, Arm64Loc.x30] at h
            rcases n with ⟨k, hk⟩
            have hk30 : k ≠ 30 := fun h30 => hne (Fin.ext h30)
            simp only [Arm64Loc.readMachineRegs, MachineRegs.readGpr]
            have hmod : (BitVec.ofNat 5 k).toNat = k := Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            match k, hk, hk30 with
            | 0, _, _ => rfl | 1, _, _ => rfl | 2, _, _ => rfl | 3, _, _ => rfl
            | 4, _, _ => rfl | 5, _, _ => rfl | 6, _, _ => rfl | 7, _, _ => rfl
            | 8, _, _ => rfl | 9, _, _ => rfl | 10, _, _ => rfl | 11, _, _ => rfl
            | 12, _, _ => rfl | 13, _, _ => rfl | 14, _, _ => rfl | 15, _, _ => rfl
            | 16, _, _ => rfl | 17, _, _ => rfl | 18, _, _ => rfl | 19, _, _ => rfl
            | 20, _, _ => rfl | 21, _, _ => rfl | 22, _, _ => rfl | 23, _, _ => rfl
            | 24, _, _ => rfl | 25, _, _ => rfl | 26, _, _ => rfl | 27, _, _ => rfl
            | 28, _, _ => rfl | 29, _, _ => rfl
            | 30, _, h30 => exact absurd rfl h30
            | n + 31, hk, _ => omega
        | sp => rfl
        | v _ => rfl
        | flagN => rfl
        | flagZ => rfl
        | flagC => rfl
        | flagV => rfl
      simp only [List.map_cons, hl, readCallConvArgs_writeX30 rb v h.2]

private theorem readLoc_preserved_of_surviving {rb rb' : MachineRegs}
    (hCs : CalleeSavedPreserved rb rb') {l : Arm64Loc}
    (hSurv : arm64AtomCallSurvivingLoc l = true) :
    Arm64Loc.readMachineRegs rb' l = Arm64Loc.readMachineRegs rb l := by
  simp only [arm64AtomCallSurvivingLoc, arm64GprCalleeSaved, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_true] at hSurv
  rcases hSurv with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [arm64LocEq_eq h]; exact congrArg (Val.int .w64) hCs.sp_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x19_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x20_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x21_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x22_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x23_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x24_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x25_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x26_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x27_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x28_eq
  · rw [(arm64LocEq_eq h).symm]; exact congrArg (Val.int .w64) hCs.x29_eq

private theorem locMap_lookup_filter {locMap : LocMap Arm64Loc} {p : Arm64Loc → Bool}
    {l : Arm64Loc} {v : VarId}
    (h : @LocMap.lookup Arm64Loc arm64LocDecEq (locMap.filter fun q => p q.1) l = some v) :
    p l = true ∧ @LocMap.lookup Arm64Loc arm64LocDecEq locMap l = some v := by
  induction locMap with
  | nil => simp [LocMap.lookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨l0, v0⟩
      simp only [List.filter_cons] at h
      cases hp : p l0 with
      | true =>
          simp only [hp, ↓reduceIte, LocMap.lookup] at h ⊢
          split at h
          · rename_i heq; subst heq; cases h; simp [hp]
          · rename_i hne; simp only [hne, ↓reduceIte]; exact ih h
      | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hpl, htl⟩ := ih h
          refine ⟨hpl, ?_⟩
          simp only [LocMap.lookup]
          split
          · rename_i heq; subst heq; rw [hp] at hpl; cases hpl
          · exact htl

private theorem envMatches_pushLocsAux {s : _root_.Arm64.State} :
    ∀ (locs : List Arm64Loc) (lm : LocMap Arm64Loc) (env : List Val),
      @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s →
      @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (@LocMap.pushLocsAux Arm64Loc arm64LocDecEq locs lm)
        ((locs.map (Arm64Loc.readLoc s)).reverse ++ env) s
  | [], lm, env, h => by simpa [LocMap.pushLocsAux] using h
  | l :: ls, lm, env, h => by
      simp only [LocMap.pushLocsAux, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      refine envMatches_pushLocsAux ls _ _ ?_
      intro l' v' hLook
      simp only [LocMap.set, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook; rfl
      · have hKill : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm 1) l' = some v' := by
          unfold LocMap.kill at hLook
          exact (locMap_lookup_filter (p := fun x => @decide (x ≠ l) (@instDecidableNot _ (arm64LocDecEq x l))) hLook).2
        have hShift : ∀ (m : LocMap Arm64Loc) (l'' : Arm64Loc) (v'' : VarId),
            @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift m 1) l'' = some v'' →
            ∃ u, v'' = u + 1 ∧ @LocMap.lookup Arm64Loc arm64LocDecEq m l'' = some u := by
          intro m; induction m with
          | nil => intro _ _ hl; simp [LocMap.shift, LocMap.lookup] at hl
          | cons hd tl ih =>
              intro l'' v'' hl
              simp only [LocMap.shift, List.map_cons, LocMap.lookup] at hl ⊢
              split at hl
              · rename_i heq; cases hl; exact ⟨hd.2, rfl, by simp [heq]⟩
              · rename_i hne
                obtain ⟨u, rfl, hu⟩ := ih l'' v'' hl
                exact ⟨u, rfl, by simp [hne, hu]⟩
        obtain ⟨u, rfl, hu⟩ := hShift lm l' v' hKill
        simpa [envGet, List.getD] using h l' u hu

private theorem envMatches_pushLocs {s : _root_.Arm64.State}
    (locs : List Arm64Loc) (lm : LocMap Arm64Loc) (env : List Val)
    (h : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.pushLocs Arm64Loc arm64LocDecEq lm locs)
      ((locs.map (Arm64Loc.readLoc s)).reverse ++ env) s :=
  envMatches_pushLocsAux locs lm env h

private theorem segCall26_step {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {hints : MuslAtomHints}
    {rb0 : MachineRegs} {ab0 : AllocaId → BitVec 64} {tp : BitVec 64} {cap : Nat}
    {curOff : Nat} {r : RelocSite} {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    {st st' : Arm64StepState} {opsRest : List Op} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {termK : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hCode : ctx ⊢ CodeAtomLoaded init_libcAtom pl)
    (hFrame400 : hints.frameSize = 400)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.maxCalleeStack ≤ cap - 400)
    (hRel : relocSiteAt init_libcAtom.relocs curOff = some r)
    (hAdd : r.addend = 0)
    (hChk : checkArm64AtomCall26 init_libcAtom muslCcTable cc2_0 hints.toArm64Hints curOff st
      (.call sym ccId argVars) = some st')
    (hSaved : arm64SavedMapEq st.savedMap initLibcSavedSpilled = true)
    (hRet : SavedLocState.beq st.retState (.spilled (-392) .w64) = true)
    (hFs : InitLibcFsOk rb0 ab0 fs)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
        desc ∈ hints.callees → muslCcTable.lookup desc.ccId = some calleeCc →
        envCtx.calls desc.sym desc.ccId spec →
        relocSiteAt init_libcAtom.relocs curOff = some
          { offset := curOff, kind := .call26, target := desc.target, addend := desc.addend } →
        pl.isUndefWeakTarget desc.target = false ∧
        AbiCallOk onExit (pl.callTarget init_libcAtom.id curOff desc.target) ctx
          (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec) .sysv)
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
        InitLibcFsOk rb0 ab0 fs' →
        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
            (fs'.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs'.ab (fun out _ => onExit out)
            opsRest env' termK) ⊢
        WpAtEff (fun out _ => onExit out)
          (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 (curOff + 4)) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        (.call sym ccId argVars :: opsRest) env termK) ⊢
    WpAtEff (fun out _ => onExit out)
      (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 curOff) cont := by
  have hSavedEq : st.savedMap = initLibcSavedSpilled := arm64SavedMapEq_eq hSaved
  have hRetEq : st.retState = .spilled (-392) .w64 := savedLocState_beq_eq hRet
  simp only [checkArm64AtomCall26, hRel] at hChk
  cases hFind : hints.toArm64Hints.callees.find? (fun c =>
      (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
  | none => simp [hFind] at hChk
  | some desc =>
      simp only [hFind] at hChk
      cases hCc : muslCcTable.lookup ccId with
      | none => simp [hCc] at hChk
      | some calleeCc =>
          simp only [hCc] at hChk
          split at hChk
          · rename_i hCond
            simp only [Option.some.injEq] at hChk
            subst hChk
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hCond
            rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hw0⟩, _⟩, _⟩, hSpOff⟩, hDescStack⟩, _⟩, hNoX30⟩, hArgVars⟩, _⟩, _⟩, _⟩
            have hMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
            have hMatchDesc := List.find?_some hFind
            simp only [Bool.and_eq_true, beq_iff_eq] at hMatchDesc
            rcases hMatchDesc with ⟨⟨⟨hSymEq, hCcEq⟩, hTgtEq⟩, hAddEq⟩
            change st.spOffset = -(hints.frameSize : Int) at hSpOff
            change desc.stackNeed ≤ hints.maxCalleeStack at hDescStack
            rw [hFrame400] at hSpOff
            have hSpOff' : st.spOffset = -400 := hSpOff
            -- Unpack `wpOps (.call ... :: opsRest)`
            have hWpCall :
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  (.call sym ccId argVars :: opsRest) env termK =
                (∃ₛ spec : V4CallSpec SepProp, ⌜envCtx.calls sym ccId spec⌝ ∗
                  spec.pre (envGetList env argVars) ∗
                  ∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) opsRest (rv.reverse ++ env) termK) := rfl
            rw [hWpCall]
            simp only [sepExists_sepConj_right]
            refine sepExists_elim fun spec => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜envCtx.calls sym ccId spec⌝ ∗
              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                spec.pre (envGetList env argVars) ∗
                (∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) opsRest (rv.reverse ++ env) termK))) ?_
            refine pure_sepConj_elim_left fun hEnvCall => ?_
            have hEnvCall' : envCtx.calls desc.sym desc.ccId spec := by rwa [hSymEq, hCcEq]
            have hCc' : muslCcTable.lookup desc.ccId = some calleeCc := by rwa [hCcEq]
            have hRelDesc : relocSiteAt init_libcAtom.relocs curOff = some
                { offset := curOff, kind := .call26, target := desc.target, addend := desc.addend } := by
              rw [hRel]
              congr 1
              cases r
              simp only [RelocSite.mk.injEq] at *
              exact ⟨hOffEq, hKind, hTgtEq.symm, hAddEq.symm⟩
            obtain ⟨hNdef, hAbi⟩ := hCalls desc calleeCc spec hMem hCc' hEnvCall' hRelDesc
            rw [hTgtEq] at hNdef hAbi
            -- Unpack `L1StepRel`
            let rb := MachineRegs.ofState s
            have hUnpack :
                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ⊢
                ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = rb0.sp - 0x190#64 ∧ s.tpidrEl0 = tp⌝ ∗
                regsOwn rb ∗ tpidrOwn .discarded tp ∗
                (PreservedMap.interp arm64L0Machine (fs.withSpOffset (-400)) initLibcSavedSpilled s ∗
                  retAddrRes arm64L0Machine cc2_0 (fs.withSpOffset (-400)) (.spilled (-392) .w64) s) := by
              rw [hSpOff', hSavedEq, hRetEq]
              dsimp only [L1StepRel]
              have hCurSp : (fs.withSpOffset (-400)).currentSp = rb0.sp - 0x190#64 := by
                simp only [FrameState.withSpOffset, FrameState.currentSp, hFs.entrySp_eq]
                unfold intToBv64; bv_omega
              change (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = (fs.withSpOffset (-400)).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                (regsOwn rb ∗ tpidrOwn .discarded s.tpidrEl0) ∗ emp ∗
                PreservedMap.interp arm64L0Machine (fs.withSpOffset (-400)) initLibcSavedSpilled s ∗
                retAddrRes arm64L0Machine cc2_0 (fs.withSpOffset (-400)) (.spilled (-392) .w64) s) ⊢ _
              rw [hCurSp]
              refine pure_sepConj_elim_left fun ⟨hM, hSpS, hTpS⟩ => ?_
              rw [hTpS]
              refine pure_sepConj_intro_left ⟨hM, hSpS, rfl⟩ ?_
              sep_perm
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hUnpack)) ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                s.sp = rb0.sp - 0x190#64 ∧ s.tpidrEl0 = tp⌝ ∗
              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                regsOwn rb ∗ tpidrOwn .discarded tp ∗
                (PreservedMap.interp arm64L0Machine (fs.withSpOffset (-400)) initLibcSavedSpilled s ∗
                  retAddrRes arm64L0Machine cc2_0 (fs.withSpOffset (-400)) (.spilled (-392) .w64) s) ∗
                StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                spec.pre (envGetList env argVars) ∗
                (∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) opsRest (rv.reverse ++ env) termK))) ?_
            refine pure_sepConj_elim_left fun ⟨hMatch, hSpS, hTpS⟩ => ?_
            have hPresUnpack := seg_preserved_of_spilled hFs rfl hSpS
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_left _ hPresUnpack)))) ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜CalleeSavedPreserved
                { rb0 with sp := rb0.sp - 0x190#64, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29 }
                rb⌝ ∗
              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                regsOwn rb ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                spec.pre (envGetList env argVars) ∗
                (tpidrOwn .discarded tp ∗ initLibcSavedSlots rb0 ∗
                  (∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) opsRest (rv.reverse ++ env) termK)))) ?_
            refine pure_sepConj_elim_left fun hCs0 => ?_
            -- Step the `.call26` via `step_atom_call26`
            have hRbSpEq : rb.sp = rb0.sp - 0x190#64 := hCs0.sp_eq
            have hRbSpAl : rb.sp.toNat % 16 = 0 := by
              rw [hRbSpEq, BitVec.toNat_sub]; change (2 ^ 64 - 400 + rb0.sp.toNat) % 2 ^ 64 % 16 = 0; omega
            have hArgsEq : readCallConvArgs calleeCc { rb with x30 := (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 curOff) + 4#64 } =
                envGetList env argVars := by
              unfold readCallConvArgs
              rw [readCallConvArgs_writeX30 rb _ hNoX30]
              have hRd : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb) =
                  calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
                apply List.map_congr_left; intro l _; exact Arm64Loc.readMachineRegs_ofState s l
              rw [hRd]; exact checkLocsVars_envGetList hMatch hArgVars
            have hNextPc : (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 curOff) + 4#64 =
                pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 (curOff + 4) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            let FrameCall : SepProp :=
              tpidrOwn .discarded tp ∗ initLibcSavedSlots rb0 ∗
              (∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) opsRest (rv.reverse ++ env) termK)
            have hReach : Reaches onExit (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 curOff)
                (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (cap - 400) ∗
                  (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec).pre
                    { rb with x30 := (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 curOff) + 4#64 } ∗
                  FrameCall) cont := by
              refine step_atom_call26 (atom := init_libcAtom) (pl := pl) (off := curOff) (r := r)
                (cap := cap - 400) (spec := V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec)
                (flavor := .sysv)
                hCode hRel hKind hAdd hNdef hw0 (by decide) hRbSpAl
                (Nat.le_trans hDescStack hCap) hAbi fun rb' hCs' => ?_
              rw [hNextPc]
              rw [reaches_iff_reachesEff_erased]
              apply reachesEff_of_wpAtEff
              let s' : _root_.Arm64.State := arm64ApplyRegs rb' { (default : _root_.Arm64.State) with tpidrEl0 := tp }
              have hRb'Eq : MachineRegs.ofState s' = rb' := arm64ApplyRegs_ofState _ _
              have hS'Sp : s'.sp = rb0.sp - 0x190#64 := by
                have := congrArg MachineRegs.sp hRb'Eq
                simpa [MachineRegs.ofState] using this.trans (hCs'.sp_eq.trans hRbSpEq)
              have hS'Tp : s'.tpidrEl0 = tp := by simp [s', arm64ApplyRegs_tpidr]
              have hCs0' : CalleeSavedPreserved
                  { rb0 with sp := rb0.sp - 0x190#64, x19 := rb'.x19, x20 := rb'.x20, x21 := rb'.x21, x29 := rb'.x29 }
                  rb' :=
                ⟨rfl, rfl, rfl, hCs'.x22_eq.trans hCs0.x22_eq, hCs'.x23_eq.trans hCs0.x23_eq,
                 hCs'.x24_eq.trans hCs0.x24_eq, hCs'.x25_eq.trans hCs0.x25_eq,
                 hCs'.x26_eq.trans hCs0.x26_eq, hCs'.x27_eq.trans hCs0.x27_eq,
                 hCs'.x28_eq.trans hCs0.x28_eq, rfl, hCs'.sp_eq.trans hRbSpEq,
                 hCs'.d8_eq.trans hCs0.d8_eq, hCs'.d9_eq.trans hCs0.d9_eq,
                 hCs'.d10_eq.trans hCs0.d10_eq, hCs'.d11_eq.trans hCs0.d11_eq,
                 hCs'.d12_eq.trans hCs0.d12_eq, hCs'.d13_eq.trans hCs0.d13_eq,
                 hCs'.d14_eq.trans hCs0.d14_eq, hCs'.d15_eq.trans hCs0.d15_eq⟩
              let fs' : FrameState Arm64Loc := InitLibcFsOk.updateV8To15 fs rb'
              have hFs'Ok : InitLibcFsOk rb0 ab0 fs' :=
                { entrySp_eq := hFs.entrySp_eq
                  retAddr_eq := hFs.retAddr_eq
                  ab_eq := hFs.ab_eq
                  gpr_eq := fun n h1 h2 => hFs.gpr_eq n h1 h2
                  d_eq := fun n h1 h2 => by
                    simp only [fs', InitLibcFsOk.updateV8To15, h1, h2, and_self, ↓reduceIte]
                    rcases n with ⟨k, hk⟩; dsimp only at h1 h2
                    have hcases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
                    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact hCs0'.d8_eq
                    · exact hCs0'.d9_eq
                    · exact hCs0'.d10_eq
                    · exact hCs0'.d11_eq
                    · exact hCs0'.d12_eq
                    · exact hCs0'.d13_eq
                    · exact hCs0'.d14_eq
                    · exact hCs0'.d15_eq
                  saved_ty := fun l => by
                    cases l with
                    | v n =>
                        simp only [fs', InitLibcFsOk.updateV8To15]
                        split
                        · rfl
                        · exact hFs.saved_ty _
                    | _ => exact hFs.saved_ty _ }
              have hV815' : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
                  Arm64Loc.readMachineRegs rb' (.v n) = fs'.savedPreserved (.v n) := fun n h1 h2 => by
                simp [fs', InitLibcFsOk.updateV8To15, h1, h2]
              have hKeptMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) env s' := by
                intro l v hl
                obtain ⟨hSurv, hIn⟩ := locMap_lookup_filter hl
                rw [← Arm64Loc.readMachineRegs_ofState s', hRb'Eq,
                  readLoc_preserved_of_surviving hCs' hSurv,
                  Arm64Loc.readMachineRegs_ofState s]
                exact hMatch l v hIn
              have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (arm64AtomCallNextLocMap st.locMap calleeCc)
                  ((readCallConvRets calleeCc rb').reverse ++ env) s' := by
                have hRetsEq : calleeCc.retLocs.map (Arm64Loc.readLoc s') = readCallConvRets calleeCc rb' := by
                  unfold readCallConvRets
                  apply List.map_congr_left; intro l _
                  rw [← Arm64Loc.readMachineRegs_ofState s', hRb'Eq]
                rw [← hRetsEq]
                exact envMatches_pushLocs calleeCc.retLocs _ env hKeptMatch
              have hStepRel' :
                  (regsOwn rb' ∗ tpidrOwn .discarded tp ∗ initLibcSavedSlots rb0) ⊢
                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                    (fs'.withSpOffset st.spOffset) (arm64AtomCallNextLocMap st.locMap calleeCc)
                    st.savedMap st.retState ((readCallConvRets calleeCc rb').reverse ++ env) [] s' := by
                rw [hSpOff', hSavedEq, hRetEq]
                dsimp only [L1StepRel]
                have hCurSp : (fs'.withSpOffset (-400)).currentSp = rb0.sp - 0x190#64 := by
                  simp only [FrameState.withSpOffset, FrameState.currentSp, hFs'Ok.entrySp_eq]
                  unfold intToBv64; bv_omega
                change _ ⊢
                  (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (arm64AtomCallNextLocMap st.locMap calleeCc)
                      ((readCallConvRets calleeCc rb').reverse ++ env) s' ∧
                    s'.sp = (fs'.withSpOffset (-400)).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
                  (regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded s'.tpidrEl0) ∗ emp ∗
                  PreservedMap.interp arm64L0Machine (fs'.withSpOffset (-400)) initLibcSavedSpilled s' ∗
                  retAddrRes arm64L0Machine cc2_0 (fs'.withSpOffset (-400)) (.spilled (-392) .w64) s')
                rw [hCurSp, hRb'Eq, hS'Tp]
                refine pure_sepConj_intro_left ⟨hNextMatch, hS'Sp, rfl⟩ ?_
                have hPack := seg_spilled_of_preserved hFs'Ok hRb'Eq hCs0' hV815'
                refine Entails.trans (by sep_perm : _ ⊢
                  (regsOwn rb' ∗ tpidrOwn .discarded tp) ∗ emp ∗ initLibcSavedSlots rb0) ?_
                exact sepConj_mono_right _ (sepConj_mono_right _ hPack)
              have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx arm64L0Machine .erased (effErased ∗ ctx) := by
                dsimp only [l1Ctx]; rw [arm64L0Machine_ditCtx_erased]
                exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx))
                  (Entails.of_eq (sepConj_emp _).symm)
              have hElimWand :
                  ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) opsRest (rv.reverse ++ env) termK) ∗
                    spec.post (envGetList env argVars) (readCallConvRets calleeCc rb')) ⊢
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs'.ab (fun out _ => onExit out)
                    opsRest ((readCallConvRets calleeCc rb').reverse ++ env) termK := by
                rw [hFs'Ok.ab_eq, ← hFs.ab_eq]
                exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ (readCallConvRets calleeCc rb')))
                  (sepImp_mp _ _)
              refine Entails.trans ?_ (hCont fs' s' ((readCallConvRets calleeCc rb').reverse ++ env) [] hFs'Ok)
              dsimp only [FrameCall, V4CallSpec.toAbiSpec]
              rw [← hNextPc, hArgsEq, hRbSpEq]
              refine Entails.trans (by sep_perm : _ ⊢
                (effErased ∗ ctx) ∗
                (regsOwn rb' ∗ tpidrOwn .discarded tp ∗ initLibcSavedSlots rb0) ∗
                StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) opsRest (rv.reverse ++ env) termK) ∗
                  spec.post (envGetList env argVars) (readCallConvRets calleeCc rb'))) ?_
              exact sepConj_mono hL1Ctx (sepConj_mono hStepRel' (sepConj_mono (Entails.refl _) hElimWand))
            have hEff := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
            refine Entails.trans ?_ hEff
            dsimp only [l1Ctx, FrameCall, V4CallSpec.toAbiSpec]
            rw [arm64L0Machine_ditCtx_erased, hArgsEq, hRbSpEq]
            have hPers : (□ (effErased ∗ ctx)) ⊢ (effErased ∗ ctx) := pers_elim _
            refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hPers)) ?_
            sep_perm
          · simp at hChk

private theorem seg_extract_sp {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {st : Arm64StepState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} :
    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0 (fs.withSpOffset st.spOffset)
      st.locMap st.savedMap st.retState env tr s ⊢
    ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0 (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s := by
  dsimp only [L1StepRel, FrameState.withSpOffset, FrameState.currentSp]
  change (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
      s.sp = fs.entrySp + intToBv64 st.spOffset ∧ s.tpidrEl0 = tp⌝ ∗ _) ⊢ _
  refine pure_sepConj_elim_left fun hP =>
    pure_sepConj_intro_left hP.2.1 (pure_sepConj_intro_left hP Entails.rfl)

private theorem seg_frame_wp_step {onExit : ProcessOutcome → List Effect → Prop}
    {pc midPc : BitVec 64} {P R : SepProp} {M : _root_.Arm64.State → List Val → SepProp}
    {cont : BitVec 64 → SepProp}
    (hStep : ∀ (q : BitVec 64 → SepProp),
      (∀ s' env', M s' env' ⊢ WpAtEff onExit midPc q) →
      P ⊢ WpAtEff onExit pc q)
    (hCont : ∀ s' env', (M s' env' ∗ R) ⊢ WpAtEff onExit midPc cont) :
    (P ∗ R) ⊢ WpAtEff onExit pc cont := by
  let mid : BitVec 64 → SepProp := fun pc' => ⌜pc' = midPc⌝ ∗ ∃ₛ s' env', M s' env'
  have h1 : P ⊢ WpAtEff onExit pc mid := hStep mid fun s' env' => by
    have hRefl := wpAtEff_of_reachesEff (ReachesEff.refl (onExit := onExit) (pc := midPc)
      (P := ∃ₛ s' env', M s' env'))
    exact Entails.trans (Entails.trans (sepExists_intro (M s') env')
      (sepExists_intro (fun s'' => ∃ₛ env'', M s'' env'') s')) hRefl
  refine Entails.trans (sepConj_mono_left R h1) ?_
  refine Entails.trans (wpAtEff_frame R) ?_
  refine Entails.trans (by sep_perm : WpAtEff onExit pc (fun pc' => mid pc' ∗ R) ⊢
    WpAtEff onExit pc (fun pc' => mid pc' ∗ R) ∗ emp) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
    wpAtEff_bind
  dsimp only [mid]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜pc' = midPc⌝ ∗ ((∃ₛ s' env', M s' env') ∗ R))
    (pure_sepConj_elim_left fun hEq => ?_)
  subst hEq
  simp only [sepExists_sepConj_left]
  exact sepExists_elim fun s' => sepExists_elim fun env' => hCont s' env'

private theorem segBlockInsns_sound {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (hints : MuslAtomHints) (retFreeSlots : List Int)
    (rb0 : MachineRegs) (ab0 : AllocaId → BitVec 64) (tp : BitVec 64) (cap : Nat)
    (blkId : BlockId) (term : Term)
    (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp)
    (cont : BitVec 64 → SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded init_libcAtom pl)
    (hFrame400 : hints.frameSize = 400)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.maxCalleeStack ≤ cap - 400)
    (hAb0 : ab0 0 = rb0.sp + intToBv64 (-304))
    (hCalls : ∀ (curOff : Nat) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
        desc ∈ hints.callees → muslCcTable.lookup desc.ccId = some calleeCc →
        envCtx.calls desc.sym desc.ccId spec →
        relocSiteAt init_libcAtom.relocs curOff = some
          { offset := curOff, kind := .call26, target := desc.target, addend := desc.addend } →
        pl.isUndefWeakTarget desc.target = false ∧
        AbiCallOk onExit (pl.callTarget init_libcAtom.id curOff desc.target) ctx
          (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec) .sysv)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
        envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
          pl.resolveTarget desc.target desc.addend)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
        envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
        envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
        (ctx ⊢ GotSlotFrozen pl desc.target))
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint)
        (fs' : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
        hints.blocks[tgt]? = some bh → InitLibcFsOk rb0 ab0 fs' →
        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
            (fs'.withSpOffset bh.spOff) bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
          freeSlotsRes rb0.sp bh.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
          jump tgt tgtArgs) ⊢
        WpAtEff (fun out _ => onExit out)
          (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 bh.off) cont)
    (hExit : ∀ (fs' : FrameState Arm64Loc) (pc' : BitVec 64), InitLibcFsOk rb0 ab0 fs' →
        (freeSlotsRes rb0.sp retFreeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
          L1RetRel arm64L0Machine .erased { tlsBase := tp } cc2_0 fs' post pc') ⊢
        cont pc') :
    ∀ (rem curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op)
      (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State),
      InitLibcFsOk rb0 ab0 fs →
      segCheckBlockInsns hints retFreeSlots term rem curOff st freeSlots remOps = true →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
        freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env (fun env' =>
            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out)
        (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 curOff) cont := by
  let base := pl.atomAddr init_libcAtom.id
  let mcfg := segMcfg hints base
  let termK : List Val → SepProp := fun env' =>
    wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'
  intro rem
  induction rem with
  | zero =>
      intro curOff st freeSlots remOps fs env tr s hFs hChk
      simp only [segCheckBlockInsns, Bool.and_eq_true] at hChk
      rcases hChk with ⟨hFall0, hFsChk⟩
      have hFall := segFallthrough_shiftBase hints base (BitVec.ofNat 64 curOff) st remOps term hFall0
      let Rframe := freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400)
      have hSim := checkArm64Fallthrough_sound .erased (effErased ∗ ctx) cc2_0 mcfg
        (segEntryLocs hints) (segBlkSpOff hints) (segBlkSaved hints) (segBlkRetState hints)
        blkId (base + BitVec.ofNat 64 curOff) st remOps term hFall
        envCtx { tlsBase := tp } fs
        (fun vs => Rframe ∗ post vs) (fun vs => Rframe ∗ tailPost vs)
        (fun out _ => onExit out) (fun tgt tgtArgs => Rframe ∗ jump tgt tgtArgs) cont
        env tr s
        (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
          rw [segMcfg_getElem?, Option.map_eq_some_iff] at hMb
          rcases hMb with ⟨bh, hBh, rfl⟩
          have hPerm := segCheckTermFreeSlots_jump hFsChk hMem hBh
          have hE : segEntryLocs hints tgt = bh.entryLocs := by simp [segEntryLocs, hBh]
          have hS : segBlkSpOff hints tgt = bh.spOff := by simp [segBlkSpOff, hBh]
          have hV : segBlkSaved hints tgt = bh.saved := by simp [segBlkSaved, hBh]
          have hR : segBlkRetState hints tgt = bh.retState := by simp [segBlkRetState, hBh]
          rw [hE, hS, hV, hR]
          refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hBh hFs)
          dsimp only [Rframe]
          refine Entails.trans (by sep_perm : _ ⊢
            freeSlotsRes rb0.sp freeSlots ∗
            (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0 (fs.withSpOffset bh.spOff)
                bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
              StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗ jump tgt tgtArgs)) ?_
          refine Entails.trans (sepConj_mono_left _ (freeSlotsRes_perm rb0.sp freeSlots bh.freeSlots hPerm)) ?_
          sep_perm)
      simp only [arm64L0Machine_wpAtEff_eq] at hSim
      have hFrameWp :
          (Rframe ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
              remOps env termK) ⊢
          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            remOps env (fun env' =>
              wpTerm arm64V4Arch .erased envCtx blkId
                (fun tgt tgtArgs => Rframe ∗ jump tgt tgtArgs)
                (fun vs => Rframe ∗ post vs) (fun vs => Rframe ∗ tailPost vs) term env') :=
        Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
          (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
            seg_arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
          Rframe remOps env termK)
          (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
            remOps env (fun env' =>
              wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost Rframe term env'))
      refine Entails.trans (by dsimp only [Rframe]; sep_perm : _ ⊢
        l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0 (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        (Rframe ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env termK)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hFrameWp)) hSim
  | succ n ih =>
      intro curOff st freeSlots remOps fs env tr s hFs hChk
      have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold segCheckBlockInsns at hChk
      cases hRel : relocSiteAt init_libcAtom.relocs curOff with
      | some r =>
          simp only [hRel] at hChk
          split at hChk
          · -- `.call26`
            rename_i hKindB
            cases remOps with
            | nil => cases hChk
            | cons op opsRest =>
                cases hCallChk : checkArm64AtomCall26 init_libcAtom muslCcTable cc2_0
                    hints.toArm64Hints curOff st op with
                | none => simp [hCallChk] at hChk
                | some st' =>
                    simp only [hCallChk, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hChk
                    rcases hChk with ⟨⟨⟨⟨hFsNil, hSavedEq⟩, hRetEq⟩, hAdd0⟩, hRec⟩
                    subst hFsNil
                    cases op with
                    | call sym ccId argVars =>
                        have hStep := segCall26_step (tp := tp) (opsRest := opsRest) (termK := termK)
                          (env := env) (tr := tr) (s := s)
                          hCode hFrame400 hSp0Al hCap hRel hAdd0
                          hCallChk hSavedEq hRetEq hFs
                          (fun desc calleeCc spec hMem hCc hCall hRelD =>
                            hCalls curOff desc calleeCc spec hMem hCc hCall hRelD)
                          (fun fs' s' env' tr' hFs' => by
                            refine Entails.trans ?_ (ih (curOff + 4) st' [] opsRest fs' env' tr' s' hFs' hRec)
                            dsimp only [freeSlotsRes]; sep_perm)
                        refine Entails.trans (by dsimp only [freeSlotsRes]; sep_perm) hStep
                    | _ => simp [checkArm64AtomCall26] at hCallChk
          · -- Data / GOT reloc site
            let FrameReloc := freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400)
            cases hAdrp : checkMuslAtomSingleAdrp init_libcAtom cc2_0 hints curOff st remOps with
            | some p =>
                rcases p with ⟨st', opsRest⟩
                simp only [hAdrp] at hChk
                refine Entails.trans (by dsimp only [FrameReloc]; sep_perm : _ ⊢
                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                      remOps env termK) ∗ FrameReloc) ?_
                refine seg_frame_wp_step
                  (midPc := base + BitVec.ofNat 64 (curOff + 4))
                  (fun q hq => by
                    refine checkMuslAtomSingleAdrp_step (atom := init_libcAtom) (pl := pl) (ctx := ctx)
                      (by decide) hCode hDataRefs hAdrp ?_
                    rw [hNextPc]; exact hq)
                  (fun s' env' => by
                    refine Entails.trans ?_ (ih (curOff + 4) st' freeSlots opsRest fs env' tr s' hFs hChk)
                    dsimp only [FrameReloc]; sep_perm)
            | none =>
                simp only [hAdrp] at hChk
                cases hAdrpGot : checkMuslAtomSingleAdrpGot init_libcAtom cc2_0 hints curOff st remOps with
                | some p =>
                    rcases p with ⟨st', opsRest⟩
                    simp only [hAdrpGot] at hChk
                    refine Entails.trans (by dsimp only [FrameReloc]; sep_perm : _ ⊢
                      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          remOps env termK) ∗ FrameReloc) ?_
                    refine seg_frame_wp_step
                      (midPc := base + BitVec.ofNat 64 (curOff + 4))
                      (fun q hq => by
                        refine checkMuslAtomSingleAdrpGot_step (atom := init_libcAtom) (pl := pl) (ctx := ctx)
                          (by decide) hCode hGotRefs hAdrpGot ?_
                        rw [hNextPc]; exact hq)
                      (fun s' env' => by
                        refine Entails.trans ?_ (ih (curOff + 4) st' freeSlots opsRest fs env' tr s' hFs hChk)
                        dsimp only [FrameReloc]; sep_perm)
                | none =>
                    simp only [hAdrpGot] at hChk
                    cases hAddLo : checkMuslAtomSingleAddLo12 init_libcAtom cc2_0 hints curOff st remOps with
                    | some p =>
                        rcases p with ⟨st', opsRest⟩
                        simp only [hAddLo] at hChk
                        refine Entails.trans (by dsimp only [FrameReloc]; sep_perm : _ ⊢
                          (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                              (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              remOps env termK) ∗ FrameReloc) ?_
                        refine seg_frame_wp_step
                          (midPc := base + BitVec.ofNat 64 (curOff + 4))
                          (fun q hq => by
                            refine checkMuslAtomSingleAddLo12_step (atom := init_libcAtom) (pl := pl) (ctx := ctx)
                              (by decide) hCode hDataRefs hAddLo ?_
                            rw [hNextPc]; exact hq)
                          (fun s' env' => by
                            refine Entails.trans ?_ (ih (curOff + 4) st' freeSlots opsRest fs env' tr s' hFs hChk)
                            dsimp only [FrameReloc]; sep_perm)
                    | none =>
                        simp only [hAddLo] at hChk
                        cases hGotLdr : checkMuslAtomSingleGotLdr init_libcAtom cc2_0 hints curOff st remOps with
                        | some p =>
                            rcases p with ⟨st', opsRest⟩
                            simp only [hGotLdr] at hChk
                            refine Entails.trans (by dsimp only [FrameReloc]; sep_perm : _ ⊢
                              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  remOps env termK) ∗ FrameReloc) ?_
                            refine seg_frame_wp_step
                              (midPc := base + BitVec.ofNat 64 (curOff + 4))
                              (fun q hq => by
                                refine checkMuslAtomSingleGotLdr_step (atom := init_libcAtom) (pl := pl) (ctx := ctx)
                                  (by decide) hCode hGotRefs hGotLdr ?_
                                rw [hNextPc]; exact hq)
                              (fun s' env' => by
                                refine Entails.trans ?_ (ih (curOff + 4) st' freeSlots opsRest fs env' tr s' hFs hChk)
                                dsimp only [FrameReloc]; sep_perm)
                        | none =>
                            simp only [hGotLdr] at hChk
                            cases hLdst : checkMuslAtomSingleLdstLo12 init_libcAtom cc2_0 hints curOff st remOps with
                            | some p =>
                                rcases p with ⟨st', opsRest⟩
                                simp only [hLdst] at hChk
                                refine Entails.trans (by dsimp only [FrameReloc]; sep_perm : _ ⊢
                                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      remOps env termK) ∗ FrameReloc) ?_
                                refine seg_frame_wp_step
                                  (midPc := base + BitVec.ofNat 64 (curOff + 4))
                                  (fun q hq => by
                                    refine checkMuslAtomSingleLdstLo12_step (atom := init_libcAtom) (pl := pl) (ctx := ctx)
                                      (by decide) hCode hDataRefs hLdst ?_
                                    rw [hNextPc]; exact hq)
                                  (fun s' env' => by
                                    refine Entails.trans ?_ (ih (curOff + 4) st' freeSlots opsRest fs env' tr s' hFs hChk)
                                    dsimp only [FrameReloc]; sep_perm)
                            | none => simp [hLdst] at hChk
      | none =>
          simp only [hRel] at hChk
          split at hChk
          · rename_i hOffOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hOffOk
            rcases hOffOk with ⟨hOffAl, hOffBnd⟩
            cases hDec : Arm64.decode (word32OfBytesLE init_libcAtom.bytes curOff) with
            | none => simp [hDec] at hChk
            | some insn =>
                simp only [hDec] at hChk
                have hCodeAt : ctx ⊢ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn :=
                  Entails.trans hCode (seg_codeAtomLoaded_decoded hOffAl hOffBnd hRel hDec)
                split at hChk
                · -- Block terminator (`n == 0`)
                  rename_i hTermAll
                  simp only [Bool.and_eq_true, beq_iff_eq] at hTermAll
                  rcases hTermAll with ⟨⟨hN0, hTerm0⟩, hFsChk⟩
                  subst hN0
                  have hTerm := segTerm_shiftBase hints base (BitVec.ofNat 64 curOff) insn st remOps term hTerm0
                  let Rframe := freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400)
                  let post' : List Val → SepProp := match term with
                    | .ret _ => fun vs => Rframe ∗ post vs
                    | _ => fun _ => ⌜False⌝
                  let tailPost' : List Val → SepProp := fun _ => ⌜False⌝
                  have hSim := checkArm64Term_sound .erased (effErased ∗ ctx) cc2_0 mcfg
                    (segEntryLocs hints) (segBlkSpOff hints) (segBlkSaved hints) (segBlkRetState hints)
                    blkId (base + BitVec.ofNat 64 curOff) insn st remOps term hTerm
                    envCtx { tlsBase := tp } fs
                    post' tailPost'
                    (fun out _ => onExit out) (fun tgt tgtArgs => Rframe ∗ jump tgt tgtArgs) cont
                    env tr s
                    (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
                      rw [segMcfg_getElem?, Option.map_eq_some_iff] at hMb
                      rcases hMb with ⟨bh, hBh, rfl⟩
                      have hPerm := segCheckTermFreeSlots_jump hFsChk hMem hBh
                      have hE : segEntryLocs hints tgt = bh.entryLocs := by simp [segEntryLocs, hBh]
                      have hS : segBlkSpOff hints tgt = bh.spOff := by simp [segBlkSpOff, hBh]
                      have hV : segBlkSaved hints tgt = bh.saved := by simp [segBlkSaved, hBh]
                      have hR : segBlkRetState hints tgt = bh.retState := by simp [segBlkRetState, hBh]
                      rw [hE, hS, hV, hR]
                      refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hBh hFs)
                      dsimp only [Rframe]
                      refine Entails.trans (by sep_perm : _ ⊢
                        freeSlotsRes rb0.sp freeSlots ∗
                        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0 (fs.withSpOffset bh.spOff)
                            bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
                          StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗ jump tgt tgtArgs)) ?_
                      refine Entails.trans (sepConj_mono_left _ (freeSlotsRes_perm rb0.sp freeSlots bh.freeSlots hPerm)) ?_
                      sep_perm)
                    (fun pc' => by
                      unfold L1ExitRel
                      refine sepOr_elim ?_ ?_
                      · cases term with
                        | ret vs =>
                            have hPerm := segCheckTermFreeSlots_ret hFsChk
                            refine Entails.trans ?_ (hExit fs pc' hFs)
                            unfold L1RetRel
                            simp only [post', v4_sepExistsT, v4_sepConj, v4_pure]
                            refine sepExists_elim fun s' => sepExists_elim fun rv => sepExists_elim fun tr' => ?_
                            let retAtom (s0 : _root_.Arm64.State) (rv0 : List Val) (tr0 : List (AsmCore.Effect RegWidth)) : SepProp :=
                              ⌜pc' = fs.retAddr ∧
                                List.map (arm64L0Machine.readLoc s0) cc2_0.retLocs = rv0 ∧
                                PreservedMatch arm64L0Machine.readLoc arm64L0Machine.spLoc cc2_0 fs.savedPreserved s0 ∧
                                (arm64L0Machine.readSp s0 = if cc2_0.callerReturnSlot = true then fs.entrySp + 8#64 else fs.entrySp) ∧
                                arm64L0Machine.readTls s0 = arm64V4Arch.tlsBase { tlsBase := tp }⌝ ∗
                              arm64L0Machine.stateOwn s0 ∗
                              arm64L0Machine.leakRes .erased tr0 ∗
                              (if cc2_0.callerReturnSlot = true then
                                ptsTo fs.entrySp .full (Val.encodeLE .w64 (.int .w64 fs.retAddr))
                              else emp) ∗
                              post rv0
                            have hIntro : retAtom s' rv tr' ⊢ (∃ₛ s0, ∃ₛ rv0, ∃ₛ tr0, retAtom s0 rv0 tr0) :=
                              Entails.trans (sepExists_intro (retAtom s' rv) tr')
                                (Entails.trans (sepExists_intro (fun rv0 => ∃ₛ tr0, retAtom s' rv0 tr0) rv)
                                  (sepExists_intro (fun s0 => ∃ₛ rv0, ∃ₛ tr0, retAtom s0 rv0 tr0) s'))
                            refine Entails.trans (by dsimp only [Rframe, retAtom]; sep_perm : _ ⊢
                              freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗ retAtom s' rv tr') ?_
                            exact sepConj_mono (freeSlotsRes_perm rb0.sp freeSlots retFreeSlots hPerm)
                              (sepConj_mono_right _ hIntro)
                        | _ =>
                            unfold L1RetRel
                            simp only [post', v4_sepExistsT, v4_sepConj, v4_pure]
                            refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ => ?_
                            refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _)
                              (pure_sepConj_elim_left False.elim)
                      · unfold L1TailRel L1RetRel
                        simp only [tailPost', v4_sepExistsT, v4_sepConj, v4_pure]
                        refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ => ?_
                        refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _)
                          (pure_sepConj_elim_left False.elim))
                  simp only [arm64L0Machine_wpAtEff_eq] at hSim
                  have hTermFrame : ∀ env',
                      (Rframe ∗ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env') ⊢
                      wpTerm arm64V4Arch .erased envCtx blkId
                        (fun tgt tgtArgs => Rframe ∗ jump tgt tgtArgs) post' tailPost' term env' := by
                    intro env'
                    cases term with
                    | ret vs =>
                        exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost Rframe (.ret vs) env'
                    | br tgt args =>
                        exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost Rframe (.br tgt args) env'
                    | condBr c t tA f fA =>
                        exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost Rframe (.condBr c t tA f fA) env'
                    | switch sc cases dflt =>
                        exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost Rframe (.switch sc cases dflt) env'
                    | unreachable =>
                        simp only [wpTerm, v4_pure]
                        refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
                    | tailCall _ _ _ => simp [segCheckTermFreeSlots] at hFsChk
                    | tailCallInd _ _ _ => simp [segCheckTermFreeSlots] at hFsChk
                  have hFrameWp :
                      (Rframe ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          remOps env termK) ⊢
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                        remOps env (fun env' =>
                          wpTerm arm64V4Arch .erased envCtx blkId
                            (fun tgt tgtArgs => Rframe ∗ jump tgt tgtArgs)
                            post' tailPost' term env') :=
                    Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
                        seg_arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                      Rframe remOps env termK)
                      (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
                        remOps env hTermFrame)
                  refine Entails.trans (sepConj_mono_left _ (seg_l1Ctx_dup_step hCodeAt)) ?_
                  refine Entails.trans
                    (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0 (fs.withSpOffset st.spOffset)
                          st.locMap st.savedMap st.retState env tr s ∗
                        (Rframe ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          remOps env termK)) ∗
                      l1Ctx arm64L0Machine .erased (effErased ∗ ctx))
                    (by dsimp only [Rframe]; sep_perm) ?_
                  refine Entails.trans (sepConj_elim_left _ _) ?_
                  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ hFrameWp)))) hSim
                · -- Non-terminator no-reloc instruction
                  cases hStp : checkArm64PrologueStpSpill cc2_0 insn st with
                  | some p =>
                      rcases p with ⟨eaOff, st'⟩
                      simp only [hStp] at hChk
                      cases hRm1 : removeSlot? eaOff freeSlots with
                      | none => simp [hRm1] at hChk
                      | some fs1 =>
                          simp only [hRm1] at hChk
                          cases hRm2 : removeSlot? (eaOff + 8) fs1 with
                          | none => simp [hRm2] at hChk
                          | some fs2 =>
                              simp only [hRm2, Bool.and_eq_true, decide_eq_true_eq] at hChk
                              rcases hChk with ⟨hSpMod, hRec⟩
                              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ seg_extract_sp)) ?_
                              refine Entails.trans (by sep_perm : _ ⊢ ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                                (pure_sepConj_elim_left fun hSsp => ?_)
                              have hSAl : (s.sp &&& 0xf#64) == 0#64 := by
                                rw [hSsp, hFs.entrySp_eq]; exact seg_sp_aligned hSp0Al hSpMod
                              have hSimStp := checkArm64PrologueStpSpill_sound .erased (effErased ∗ ctx)
                                { tlsBase := tp } cc2_0 (fun out _ => onExit out)
                                (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hStp hSAl
                              let FrameStep :=
                                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                freeSlotsRes rb0.sp fs2 ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  remOps env termK
                              refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                    { fs with spOffset := st'.spOffset }
                                    st'.locMap st'.savedMap st'.retState env tr' s') ∗ FrameStep) ?_ ?_
                              · have hSlots := Entails.trans (freeSlotsRes_removeSlot rb0.sp eaOff freeSlots fs1 hRm1)
                                  (sepConj_mono_right _ (freeSlotsRes_removeSlot rb0.sp (eaOff + 8) fs1 fs2 hRm2))
                                have hW1 : ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ⊢
                                    wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 := by
                                  rw [hFs.entrySp_eq]; exact sepOr_intro_left _ _
                                have hW2 : ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 ⊢
                                    wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8 := by
                                  rw [hFs.entrySp_eq]; exact sepOr_intro_left _ _
                                refine Entails.trans (by sep_perm : _ ⊢
                                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  freeSlotsRes rb0.sp freeSlots ∗
                                  (L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                    (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                   StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                                   wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                     remOps env termK)) ?_
                                refine Entails.trans (sepConj_mono (seg_l1Ctx_dup_step hCodeAt)
                                  (sepConj_mono_left _ hSlots)) ?_
                                refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm : _ ⊢
                                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗ emp ∗
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                      { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                                    ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ∗
                                    ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8) ∗ FrameStep) ?_
                                refine Entails.trans (sepConj_mono_left FrameStep
                                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hW1 hW2))))))) ?_
                                exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimStp
                              · rw [hNextPc]
                                simp only [sepExists_sepConj_left]
                                refine sepExists_elim fun s' => sepExists_elim fun tr' => ?_
                                refine Entails.trans ?_ (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' fs2 remOps fs env tr' s' hFs hRec)
                                dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm
                  | none =>
                      simp only [hStp] at hChk
                      cases hStr : checkArm64PrologueStrSpill cc2_0 insn st with
                      | some p =>
                          rcases p with ⟨eaOff, st'⟩
                          simp only [hStr] at hChk
                          cases hRm1 : removeSlot? eaOff freeSlots with
                          | none => simp [hRm1] at hChk
                          | some fs1 =>
                              simp only [hRm1, Bool.and_eq_true, decide_eq_true_eq] at hChk
                              rcases hChk with ⟨hSpMod, hRec⟩
                              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ seg_extract_sp)) ?_
                              refine Entails.trans (by sep_perm : _ ⊢ ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                                (pure_sepConj_elim_left fun hSsp => ?_)
                              have hSAl : (s.sp &&& 0xf#64) == 0#64 := by
                                rw [hSsp, hFs.entrySp_eq]; exact seg_sp_aligned hSp0Al hSpMod
                              have hSimStr := checkArm64PrologueStrSpill_sound .erased (effErased ∗ ctx)
                                { tlsBase := tp } cc2_0 (fun out _ => onExit out)
                                (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hStr hSAl
                              let FrameStep :=
                                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                freeSlotsRes rb0.sp fs1 ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  remOps env termK
                              refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                    { fs with spOffset := st'.spOffset }
                                    st'.locMap st'.savedMap st'.retState env tr' s') ∗ FrameStep) ?_ ?_
                              · have hSlots := freeSlotsRes_removeSlot rb0.sp eaOff freeSlots fs1 hRm1
                                have hW1 : ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ⊢
                                    wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 := by
                                  rw [hFs.entrySp_eq]; exact sepOr_intro_left _ _
                                refine Entails.trans (by sep_perm : _ ⊢
                                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  freeSlotsRes rb0.sp freeSlots ∗
                                  (L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                    (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                   StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                                   wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                     remOps env termK)) ?_
                                refine Entails.trans (sepConj_mono (seg_l1Ctx_dup_step hCodeAt)
                                  (sepConj_mono_left _ hSlots)) ?_
                                refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm : _ ⊢
                                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗ emp ∗
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                      { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                                    ptsToUninit (rb0.sp + intToBv64 eaOff) 8) ∗ FrameStep) ?_
                                refine Entails.trans (sepConj_mono_left FrameStep
                                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                    (sepConj_mono_right _ (sepConj_mono_right _ hW1)))))) ?_
                                exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimStr
                              · rw [hNextPc]
                                simp only [sepExists_sepConj_left]
                                refine sepExists_elim fun s' => sepExists_elim fun tr' => ?_
                                refine Entails.trans ?_ (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' fs1 remOps fs env tr' s' hFs hRec)
                                dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm
                      | none =>
                          simp only [hStr] at hChk
                          cases hLdp : checkArm64EpilogueLdpReload cc2_0 insn st with
                          | some p =>
                              rcases p with ⟨eaOff, st'⟩
                              simp only [hLdp, Bool.and_eq_true, decide_eq_true_eq] at hChk
                              rcases hChk with ⟨hSpMod, hRec⟩
                              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ seg_extract_sp)) ?_
                              refine Entails.trans (by sep_perm : _ ⊢ ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                                (pure_sepConj_elim_left fun hSsp => ?_)
                              have hSAl : (s.sp &&& 0xf#64) == 0#64 := by
                                rw [hSsp, hFs.entrySp_eq]; exact seg_sp_aligned hSp0Al hSpMod
                              have hSimLdp := checkArm64EpilogueLdpReload_sound .erased (effErased ∗ ctx)
                                { tlsBase := tp } cc2_0 (fun out _ => onExit out)
                                (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hLdp hSAl hFs.saved_ty
                              let FrameStep :=
                                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  remOps env termK
                              refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                  ∃ₛ bs1 : List (BitVec 8), ∃ₛ bs2 : List (BitVec 8),
                                  ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
                                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                    { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                  ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                  ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗ FrameStep) ?_ ?_
                              · refine Entails.trans (sepConj_mono_left _ (seg_l1Ctx_dup_step hCodeAt)) ?_
                                refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm : _ ⊢
                                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗ emp ∗
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                      { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s) ∗ FrameStep) ?_
                                exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimLdp
                              · rw [hNextPc]
                                simp only [sepExists_sepConj_left]
                                refine sepExists_elim fun s' => sepExists_elim fun tr' =>
                                  sepExists_elim fun bs1 => sepExists_elim fun bs2 => ?_
                                rw [sepConj_assoc]
                                refine pure_sepConj_elim_left fun ⟨hl1, hl2⟩ => ?_
                                refine L0Machine.wpAtEff_bupd_left arm64L0Machine ?_
                                  (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' (eaOff :: (eaOff + 8) :: freeSlots) remOps fs env tr' s' hFs hRec)
                                have hu1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢ |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
                                  rw [hFs.entrySp_eq, ← hl1]; exact ptsTo_uninit_of_full _ _
                                have hu2 : ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ⊢ |==> ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 := by
                                  rw [hFs.entrySp_eq, ← hl2]; exact ptsTo_uninit_of_full _ _
                                refine Entails.trans (by dsimp only [FrameStep]; sep_perm : _ ⊢
                                  (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗ ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗
                                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                      { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                    freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) remOps env termK)) ?_
                                refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hu1 hu2) (bupd_sepConj _ _))) ?_
                                refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                                dsimp only [freeSlotsRes, FrameState.withSpOffset]; sep_perm
                          | none =>
                              simp only [hLdp] at hChk
                              cases hLdr : checkArm64EpilogueLdrReload cc2_0 insn st with
                              | some p =>
                                  rcases p with ⟨eaOff, st'⟩
                                  simp only [hLdr, Bool.and_eq_true, decide_eq_true_eq] at hChk
                                  rcases hChk with ⟨hSpMod, hRec⟩
                                  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ seg_extract_sp)) ?_
                                  refine Entails.trans (by sep_perm : _ ⊢ ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                                    (pure_sepConj_elim_left fun hSsp => ?_)
                                  have hSAl : (s.sp &&& 0xf#64) == 0#64 := by
                                    rw [hSsp, hFs.entrySp_eq]; exact seg_sp_aligned hSp0Al hSpMod
                                  have hSimLdr := checkArm64EpilogueLdrReload_sound .erased (effErased ∗ ctx)
                                    { tlsBase := tp } cc2_0 (fun out _ => onExit out)
                                    (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hLdr hSAl hFs.saved_ty
                                  let FrameStep :=
                                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      remOps env termK
                                  refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                    (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                    (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                      ∃ₛ bs1 : List (BitVec 8), ⌜bs1.length = 8⌝ ∗
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                        { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                      ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1) ∗ FrameStep) ?_ ?_
                                  · refine Entails.trans (sepConj_mono_left _ (seg_l1Ctx_dup_step hCodeAt)) ?_
                                    refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm : _ ⊢
                                      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗ emp ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                          { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s) ∗ FrameStep) ?_
                                    exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimLdr
                                  · rw [hNextPc]
                                    simp only [sepExists_sepConj_left]
                                    refine sepExists_elim fun s' => sepExists_elim fun tr' =>
                                      sepExists_elim fun bs1 => ?_
                                    rw [sepConj_assoc]
                                    refine pure_sepConj_elim_left fun hl1 => ?_
                                    refine L0Machine.wpAtEff_bupd_left arm64L0Machine ?_
                                      (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' (eaOff :: freeSlots) remOps fs env tr' s' hFs hRec)
                                    have hu1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢ |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
                                      rw [hFs.entrySp_eq, ← hl1]; exact ptsTo_uninit_of_full _ _
                                    refine Entails.trans (by dsimp only [FrameStep]; sep_perm : _ ⊢
                                      ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                          { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                        freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) remOps env termK)) ?_
                                    refine Entails.trans (sepConj_mono_left _ hu1) ?_
                                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                                    dsimp only [freeSlotsRes, FrameState.withSpOffset]; sep_perm
                              | none =>
                                  simp only [hLdr] at hChk
                                  split at hChk
                                  · rename_i hPcIrr
                                    cases hSplit : findArm64InsnSplit .erased cc2_0 0#64 insn st remOps with
                                    | some r =>
                                        rcases r with ⟨st', ops1, opsRest⟩
                                        simp only [hSplit] at hChk
                                        have ⟨hInsn0, hApp⟩ := findArm64InsnSplit_sound .erased cc2_0 0#64 insn st st' remOps ops1 opsRest hSplit
                                        have hInsnPc : checkArm64Insn .erased cc2_0 (base + BitVec.ofNat 64 curOff) insn st ops1 = some st' := by
                                          rw [← checkArm64Insn_pcIrrel .erased cc2_0 (base + BitVec.ofNat 64 curOff) insn st ops1 hPcIrr]
                                          exact hInsn0
                                        have hSimInsn := checkArm64Insn_sound .erased (effErased ∗ ctx) cc2_0
                                          (base + BitVec.ofNat 64 curOff) insn st st' ops1 hInsnPc
                                          envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                          (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) opsRest env' termK)
                                        let FrameStep :=
                                          l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                          freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400)
                                        refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                          (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                          (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                            ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                              (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) opsRest env' termK) ∗ FrameStep) ?_ ?_
                                        · have hWpApp := wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) ops1 opsRest env termK
                                          rw [← hApp, hWpApp]
                                          refine Entails.trans (sepConj_mono_left _ (seg_l1Ctx_dup_step hCodeAt)) ?_
                                          refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm : _ ⊢
                                            (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                              arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                                { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                (fun out _ => onExit out) ops1 env (fun env' =>
                                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                    (fun out _ => onExit out) opsRest env' termK)) ∗ FrameStep) ?_
                                          exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimInsn
                                        · rw [hNextPc]
                                          simp only [sepExists_sepConj_left]
                                          refine sepExists_elim fun s' => sepExists_elim fun env' => sepExists_elim fun tr' => ?_
                                          refine Entails.trans ?_
                                            (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' freeSlots opsRest fs env' tr' s' hFs hChk)
                                          dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm
                                    | none =>
                                        simp only [hSplit] at hChk
                                        cases hExt : findArm64MemExtInsnSplit cc2_0 (some (-304)) insn st remOps with
                                        | none => simp [hExt] at hChk
                                        | some r =>
                                            rcases r with ⟨st', ops1, opsRest⟩
                                            simp only [hExt] at hChk
                                            have ⟨hExt0, hApp⟩ := findArm64MemExtInsnSplit_sound cc2_0 (some (-304)) insn st st' remOps ops1 opsRest hExt
                                            have hSimExt := checkArm64MemExtInsn_sound .erased (effErased ∗ ctx) cc2_0
                                              (some (-304)) (base + BitVec.ofNat 64 curOff) insn st st' ops1 hExt0
                                              envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                              (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                (fun out _ => onExit out) opsRest env' termK)
                                              (by
                                                intro baseOff hEqB
                                                injection hEqB with hEqB'; subst hEqB'
                                                exact ⟨by rw [hFs.ab_eq, hFs.entrySp_eq]; exact hAb0,
                                                       by rw [hFs.entrySp_eq]; exact hSp0Al⟩)
                                            let FrameStep :=
                                              l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                              freeSlotsRes rb0.sp freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400)
                                            refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                              (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                              (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                                ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                                  (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                  (fun out _ => onExit out) opsRest env' termK) ∗ FrameStep) ?_ ?_
                                            · have hWpApp := wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                (fun out _ => onExit out) ops1 opsRest env termK
                                              rw [hApp, hWpApp]
                                              refine Entails.trans (sepConj_mono_left _ (seg_l1Ctx_dup_step hCodeAt)) ?_
                                              refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm : _ ⊢
                                                (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                  arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                                                    { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                    (fun out _ => onExit out) ops1 env (fun env' =>
                                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                        (fun out _ => onExit out) opsRest env' termK)) ∗ FrameStep) ?_
                                              exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimExt
                                            · rw [hNextPc]
                                              simp only [sepExists_sepConj_left]
                                              refine sepExists_elim fun s' => sepExists_elim fun env' => sepExists_elim fun tr' => ?_
                                              refine Entails.trans ?_
                                                (by rw [arm64L0Machine_wpAtEff_eq]; exact ih (curOff + 4) st' freeSlots opsRest fs env' tr' s' hFs hChk)
                                              dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm
                                  · simp at hChk
          · simp at hChk

/-! ## 7. Segment Lowering Theorems (`init_libc_setup_reaches_v4`, `init_libc_post_tls_reaches_v4`, `init_libc_tail_reaches_v4`) -/

private theorem segCheckBlocksAux_getElem? {hints : MuslAtomHints} {retFreeSlots : List Int}
    {exitOff? : Option Nat} :
    ∀ {hs : List Arm64AtomBlockHint} {bs : List V4Block} {i : Nat}
      {h : Arm64AtomBlockHint} {b : V4Block},
      segCheckBlocksAux hints retFreeSlots exitOff? hs bs = true →
      hs[i]? = some h → bs[i]? = some b →
      segCheckBlock hints retFreeSlots exitOff? h b = true
  | [], _, _, _, _, _, hH, _ => by simp at hH
  | _ :: _, [], _, _, _, hChk, _, _ => by simp [segCheckBlocksAux] at hChk
  | h0 :: hs, b0 :: bs, 0, h, b, hChk, hH, hB => by
      simp only [segCheckBlocksAux, Bool.and_eq_true] at hChk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hH hB
      subst hH; subst hB; exact hChk.1
  | _ :: hs, _ :: bs, i + 1, h, b, hChk, hH, hB => by
      simp only [segCheckBlocksAux, Bool.and_eq_true] at hChk
      simp only [List.getElem?_cons_succ] at hH hB
      exact segCheckBlocksAux_getElem? hChk.2 hH hB

private theorem initLibc_frame_split (sp : BitVec 64) :
    ptsToUninit (sp - 0x190#64) 400 ⊢
      freeSlotsRes sp [-400, -392, -384, -376, -368] ∗
      ptsToUninit (sp - 0x190#64 + 0x28#64) 56 ∗
      ptsToUninit (sp + intToBv64 (-304)) 304 := by
  have h1 : ptsToUninit (sp - 0x190#64) 400 =
      ptsToUninit (sp - 0x190#64) 8 ∗ ptsToUninit (sp - 0x190#64 + 8#64) 392 :=
    ptsToUninit_add (addr := sp - 0x190#64) (m := 8) (n := 392) (by omega)
  have h2 : ptsToUninit (sp - 0x190#64 + 8#64) 392 =
      ptsToUninit (sp - 0x190#64 + 8#64) 8 ∗ ptsToUninit (sp - 0x190#64 + 8#64 + 8#64) 384 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64) (m := 8) (n := 384) (by omega)
  have h3 : ptsToUninit (sp - 0x190#64 + 8#64 + 8#64) 384 =
      ptsToUninit (sp - 0x190#64 + 8#64 + 8#64) 8 ∗ ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64) 376 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64 + 8#64) (m := 8) (n := 376) (by omega)
  have h4 : ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64) 376 =
      ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64) 8 ∗
        ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64) 368 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 368) (by omega)
  have h5 : ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64) 368 =
      ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 ∗
        ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 360 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 360) (by omega)
  have h6 : ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 360 =
      ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 56 ∗
        ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 56#64) 304 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 56) (n := 304) (by omega)
  rw [h1, h2, h3, h4, h5, h6]
  have ha0 : sp - 0x190#64 = sp + intToBv64 (-400) := by simp only [intToBv64]; bv_omega
  have ha1 : sp - 0x190#64 + 8#64 = sp + intToBv64 (-392) := by simp only [intToBv64]; bv_omega
  have ha2 : sp - 0x190#64 + 8#64 + 8#64 = sp + intToBv64 (-384) := by simp only [intToBv64]; bv_omega
  have ha3 : sp - 0x190#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-376) := by simp only [intToBv64]; bv_omega
  have ha4 : sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-368) := by simp only [intToBv64]; bv_omega
  have ha5 : sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp - 0x190#64 + 0x28#64 := by bv_omega
  have ha6 : sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 56#64 = sp + intToBv64 (-304) := by simp only [intToBv64]; bv_omega
  rw [ha6, ha5, ha4, ha3, ha2, ha1, ha0]
  dsimp only [freeSlotsRes]; sep_perm

private theorem initLibc_frame_merge (sp : BitVec 64) :
    (freeSlotsRes sp [-400, -392, -384, -376, -368] ∗
      ptsToUninit (sp - 0x190#64 + 0x28#64) 56 ∗
      ptsToUninit (sp + intToBv64 (-304)) 304) ⊢
      ptsToUninit (sp - 0x190#64) 400 := by
  have h1 : ptsToUninit (sp - 0x190#64) 400 =
      ptsToUninit (sp - 0x190#64) 8 ∗ ptsToUninit (sp - 0x190#64 + 8#64) 392 :=
    ptsToUninit_add (addr := sp - 0x190#64) (m := 8) (n := 392) (by omega)
  have h2 : ptsToUninit (sp - 0x190#64 + 8#64) 392 =
      ptsToUninit (sp - 0x190#64 + 8#64) 8 ∗ ptsToUninit (sp - 0x190#64 + 8#64 + 8#64) 384 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64) (m := 8) (n := 384) (by omega)
  have h3 : ptsToUninit (sp - 0x190#64 + 8#64 + 8#64) 384 =
      ptsToUninit (sp - 0x190#64 + 8#64 + 8#64) 8 ∗ ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64) 376 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64 + 8#64) (m := 8) (n := 376) (by omega)
  have h4 : ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64) 376 =
      ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64) 8 ∗
        ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64) 368 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 368) (by omega)
  have h5 : ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64) 368 =
      ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 ∗
        ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 360 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 360) (by omega)
  have h6 : ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 360 =
      ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 56 ∗
        ptsToUninit (sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 56#64) 304 :=
    ptsToUninit_add (addr := sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 56) (n := 304) (by omega)
  rw [h1, h2, h3, h4, h5, h6]
  have ha0 : sp - 0x190#64 = sp + intToBv64 (-400) := by simp only [intToBv64]; bv_omega
  have ha1 : sp - 0x190#64 + 8#64 = sp + intToBv64 (-392) := by simp only [intToBv64]; bv_omega
  have ha2 : sp - 0x190#64 + 8#64 + 8#64 = sp + intToBv64 (-384) := by simp only [intToBv64]; bv_omega
  have ha3 : sp - 0x190#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-376) := by simp only [intToBv64]; bv_omega
  have ha4 : sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-368) := by simp only [intToBv64]; bv_omega
  have ha5 : sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp - 0x190#64 + 0x28#64 := by bv_omega
  have ha6 : sp - 0x190#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 56#64 = sp + intToBv64 (-304) := by simp only [intToBv64]; bv_omega
  rw [ha6, ha5, ha4, ha3, ha2, ha1, ha0]
  dsimp only [freeSlotsRes]; sep_perm

private theorem seg_calleeSaved_of_preservedMatch {rb0 : MachineRegs} {ab0 : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {s' : _root_.Arm64.State}
    (hFs : InitLibcFsOk rb0 ab0 fs)
    (hSp : arm64L0Machine.readSp s' = rb0.sp)
    (hPm : PreservedMatch arm64L0Machine.readLoc arm64L0Machine.spLoc cc2_0 fs.savedPreserved s') :
    CalleeSavedPreserved rb0 (MachineRegs.ofState s') := by
  have hGpr : ∀ (n : Fin 31), 19 ≤ n.val → n.val ≤ 29 →
      (MachineRegs.ofState s').readGpr (BitVec.ofNat 5 n.val) =
        rb0.readGpr (BitVec.ofNat 5 n.val) := by
    intro n hlo hhi
    have hMem : Arm64Loc.x n ∈ cc2_0.preservedLocs := by
      rcases n with ⟨v, hv⟩
      simp only at hlo hhi
      have hv' : v = 19 ∨ v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23 ∨ v = 24 ∨
          v = 25 ∨ v = 26 ∨ v = 27 ∨ v = 28 ∨ v = 29 := by omega
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [cc2_0, aapcs64CallConv, mkArm64CallConv, Arm64Loc.aapcs64Preserved,
          Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24,
          Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29]
    have hEq := hPm (.x n) hMem (by intro hc; cases hc)
    dsimp only [arm64L0Machine] at hEq
    rw [← Arm64Loc.readMachineRegs_ofState] at hEq
    rw [hFs.gpr_eq n hlo hhi] at hEq
    simpa [Arm64Loc.readMachineRegs] using hEq
  have hV : ∀ (n : Fin 32), 8 ≤ n.val → n.val ≤ 15 →
      ((MachineRegs.ofState s').readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
    intro n hlo hhi
    have hMem : Arm64Loc.v n ∈ cc2_0.preservedLocs := by
      rcases n with ⟨v, hv⟩
      simp only at hlo hhi
      have hv' : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [cc2_0, aapcs64CallConv, mkArm64CallConv, Arm64Loc.aapcs64Preserved,
          Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13,
          Arm64Loc.v14, Arm64Loc.v15]
    have hEq := hPm (.v n) hMem (by intro hc; cases hc)
    dsimp only [arm64L0Machine] at hEq
    rw [← Arm64Loc.readMachineRegs_ofState] at hEq
    have hD := hFs.d_eq n hlo hhi
    have hT := congrArg (fun v => v.as128.truncate 64) hEq
    simpa [Arm64Loc.readMachineRegs, Val.as128] using hT.trans hD
  exact
    { x19_eq := hGpr 19 (by decide) (by decide)
      x20_eq := hGpr 20 (by decide) (by decide)
      x21_eq := hGpr 21 (by decide) (by decide)
      x22_eq := hGpr 22 (by decide) (by decide)
      x23_eq := hGpr 23 (by decide) (by decide)
      x24_eq := hGpr 24 (by decide) (by decide)
      x25_eq := hGpr 25 (by decide) (by decide)
      x26_eq := hGpr 26 (by decide) (by decide)
      x27_eq := hGpr 27 (by decide) (by decide)
      x28_eq := hGpr 28 (by decide) (by decide)
      x29_eq := hGpr 29 (by decide) (by decide)
      sp_eq  := by simpa [MachineRegs.ofState, arm64L0Machine] using hSp
      d8_eq  := hV 8  (by decide) (by decide)
      d9_eq  := hV 9  (by decide) (by decide)
      d10_eq := hV 10 (by decide) (by decide)
      d11_eq := hV 11 (by decide) (by decide)
      d12_eq := hV 12 (by decide) (by decide)
      d13_eq := hV 13 (by decide) (by decide)
      d14_eq := hV 14 (by decide) (by decide)
      d15_eq := hV 15 (by decide) (by decide) }

private theorem seg_preservedInReg_init {rb0 : MachineRegs} {ab0 : AllocaId → BitVec 64}
    {s0 : _root_.Arm64.State}
    (hRb0 : MachineRegs.ofState s0 = rb0) :
    let fs0 : FrameState Arm64Loc :=
      { entrySp := rb0.sp, spOffset := 0, ab := ab0, retAddr := rb0.x30,
        savedPreserved := fun l => Arm64Loc.readMachineRegs rb0 l }
    emp ⊢
      PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) initLibcSavedInReg s0 ∗
      retAddrRes arm64L0Machine cc2_0 (fs0.withSpOffset 0) .inReg s0 := by
  intro fs0
  have hLocEq : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb0 l := fun l => by
    rw [← hRb0, Arm64Loc.readMachineRegs_ofState]
  simp only [initLibcSavedInReg, PreservedMap.interp, PreservedMap.entryRes, retAddrRes,
    cc2_0, aapcs64CallConv, mkArm64CallConv, arm64L0Machine, FrameState.withSpOffset, fs0,
    hLocEq, v4_sepConj, v4_pure, v4_emp]
  refine Entails.trans (by sep_perm : (emp : SepProp) ⊢
    (emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗
     emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp) ∗ emp) ?_
  refine sepConj_mono ?_ (pure_intro rfl)
  exact sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial)
    (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial)
    (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial)
    (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial)
    (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial)
    (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial) (sepConj_mono (pure_intro trivial)
    (sepConj_mono (pure_intro trivial) (Entails.refl _)))))))))))))))))))

private theorem seg_elim_pure_wand {φ : Prop} {P : SepProp} (hφ : φ) :
    (⌜φ⌝ -∗ P) ⊢ P :=
  Entails.trans (by sep_perm : (⌜φ⌝ -∗ P) ⊢ (⌜φ⌝ -∗ P) ∗ emp)
    (Entails.trans (sepConj_mono_right _ (pure_intro hφ)) (sepImp_elim (Entails.refl _)))

private theorem seg_l1Ctx_dup_ctx {ctx : SepProp} [SepPersistent ctx] :
    (effErased ∗ ctx) ⊢ l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ ctx := by
  refine Entails.trans (sepConj_mono_right effErased (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ (effErased ∗ ctx) ∗ ctx) ?_
  refine sepConj_mono_left ctx ?_
  dsimp only [l1Ctx]
  rw [arm64L0Machine_ditCtx_erased]
  change (effErased ∗ ctx) ⊢ □ (effErased ∗ ctx) ∗ emp
  exact Entails.trans (by sep_perm : _ ⊢ (effErased ∗ ctx) ∗ emp)
    (sepConj_mono_left emp SepPersistent.persistent)

private theorem seg_emitLeak_erased (ev : LeakEvent) :
    arm64V4Arch.emitLeak .erased ev = emp := rfl

private theorem seg_initLibcFsOk_init (rb0 : MachineRegs) (ab0 : AllocaId → BitVec 64) :
    InitLibcFsOk rb0 ab0
      { entrySp := rb0.sp, spOffset := 0, ab := ab0, retAddr := rb0.x30,
        savedPreserved := fun l => Arm64Loc.readMachineRegs rb0 l } where
  entrySp_eq := rfl
  retAddr_eq := rfl
  ab_eq := rfl
  gpr_eq := fun _ _ _ => rfl
  d_eq := fun _ _ _ => rfl
  saved_ty := fun l => by
    cases l <;> rfl

private theorem seg_initLibcFsOk_resume (rb0 rb2 : MachineRegs) (ab0 : AllocaId → BitVec 64)
    (hCs : CalleeSavedPreserved
      { rb0 with sp := rb0.sp - 0x190#64, x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21, x29 := rb2.x29 }
      rb2) :
    InitLibcFsOk rb0 ab0
      { entrySp := rb0.sp, spOffset := -400, ab := ab0, retAddr := rb0.x30,
        savedPreserved := fun l => match l with
          | .v n => if 8 ≤ n.val ∧ n.val ≤ 15 then Arm64Loc.readMachineRegs rb2 (.v n)
                    else Arm64Loc.readMachineRegs rb0 (.v n)
          | _ => Arm64Loc.readMachineRegs rb0 l } where
  entrySp_eq := rfl
  retAddr_eq := rfl
  ab_eq := rfl
  gpr_eq := fun _ _ _ => rfl
  d_eq := fun n hlo hhi => by
    simp only [hlo, hhi, and_self, ↓reduceIte, Arm64Loc.readMachineRegs, Val.as128]
    rcases n with ⟨v, hv⟩
    simp only at hlo hhi
    have hv' : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hCs.d8_eq
    · exact hCs.d9_eq
    · exact hCs.d10_eq
    · exact hCs.d11_eq
    · exact hCs.d12_eq
    · exact hCs.d13_eq
    · exact hCs.d14_eq
    · exact hCs.d15_eq
  saved_ty := fun l => by
    cases l with
    | v n => by_cases h : 8 ≤ n.val ∧ n.val ≤ 15 <;> simp [h, Arm64Loc.readMachineRegs, Arm64Loc.ty, Val.ty]
    | _ => rfl

public section

public instance sepNoTpidr_initLibcSavedSlots (rb0 : MachineRegs) :
    SepNoTpidr (initLibcSavedSlots rb0) := by
  dsimp only [initLibcSavedSlots]
  infer_instance

/-- Setup-segment (`+0x00 .. +0x108`) V4 lowering for `init_libcAtom`, stopping cleanly right
    before `bl __init_tls` so the caller can frame `tpidrOwn .full oldTp` across setup and hand
    it directly to `__init_tls`. -/
theorem init_libc_setup_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (rb0 : MachineRegs) (cap : Nat)
    (pre : SepProp) [SepNoTpidrOwn pre]
    (post : BitVec 64 → SepProp) [∀ x0Val, SepNoTpidr (post x0Val)]
    (hCode : ctx ⊢ CodeAtomLoaded init_libcAtom pl)
    (hVenMemset : pl.veneerAt init_libcAtom.id 0x28 = none)
    (hSpAl : rb0.sp.toNat % 16 = 0)
    (hCap : 496 ≤ cap)
    (hCallMemset : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 7 spec →
      AbiCallOk onExit (pl.symAddr "memset") ctx
        (V4CallSpec.toAbiSpec cc3_1 0 spec) .sysv)
    (hSym10 : envCtx.symAddr 10 = pl.symAddr "__libc")
    (hSym11 : envCtx.symAddr 11 = pl.symAddr "__hwcap")
    (hSym12 : envCtx.symAddr 12 = pl.symAddr "__sysinfo")
    (hGot20 : envCtx.symAddr 20 = pl.symAddr "__environ")
    (hGot21 : envCtx.symAddr 21 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__environ" false)))
    (hGot20Ctx : ctx ⊢ GotSlotFrozen pl (.sym "__environ" false))
    (hGot22 : envCtx.symAddr 22 = pl.symAddr "__progname_full")
    (hGot23 : envCtx.symAddr 23 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__progname_full" false)))
    (hGot22Ctx : ctx ⊢ GotSlotFrozen pl (.sym "__progname_full" false))
    (hGot24 : envCtx.symAddr 24 = pl.symAddr "__progname")
    (hGot25 : envCtx.symAddr 25 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__progname" false)))
    (hGot24Ctx : ctx ⊢ GotSlotFrozen pl (.sym "__progname" false))
    (hWp : ∀ (tp : BitVec 64),
      let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + intToBv64 (-304)
      (pre ∗ ptsToUninit (ab0 0) 304) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_setup_l2 ab0
          (fun vs => ∃ₛ x0Val : BitVec 64, ⌜vs = [.int .w64 x0Val]⌝ ∗ post x0Val)
          (fun _ => ⌜False⌝) (fun out _ => onExit out) 0
          [.int .w64 rb0.x0, .int .w64 rb0.x1]) :
    Reaches onExit (pl.atomAddr init_libcAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ pre)
      (fun pc' =>
        ⌜pc' = pl.atomAddr init_libcAtom.id + 0x108#64 ∧ 400 ≤ rb0.sp.toNat⌝ ∗
        ∃ₛ rb1 : MachineRegs, ∃ₛ x0Val : BitVec 64,
          ⌜rb1.x0 = x0Val ∧
           CalleeSavedPreserved
             { rb0 with sp := rb0.sp - 0x190#64, x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29 }
             rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
          initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗
          post x0Val) := by
  refine reaches_elim_tpidr_discarded fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  refine reachesEff_of_wpAtEff ?_
  let base := pl.atomAddr init_libcAtom.id
  let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + intToBv64 (-304)
  let cont : BitVec 64 → SepProp := fun pc' =>
    (⌜pc' = base + 0x108#64 ∧ 400 ≤ rb0.sp.toNat⌝ ∗
      ∃ₛ rb1 : MachineRegs, ∃ₛ x0Val : BitVec 64,
        ⌜rb1.x0 = x0Val ∧
         CalleeSavedPreserved
           { rb0 with sp := rb0.sp - 0x190#64, x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29 }
           rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
        initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗
        post x0Val) ∗
    tpidrOwn .discarded tp
  -- Split `StackBelow rb0.sp cap` into `400 ≤ rb0.sp.toNat`, `StackBelow (sp-400) (cap-400)`, and 400B frame
  have hStackSplit : StackBelow rb0.sp cap ⊢
      ⌜400 ≤ rb0.sp.toNat⌝ ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
      freeSlotsRes rb0.sp [-400, -392, -384, -376, -368] ∗
      ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗
      ptsToUninit (ab0 0) 304 :=
    Entails.trans (stackBelow_alloc (sp := rb0.sp) (cap := cap) (frame := 400) (by omega))
      (sepConj_mono_right _ (sepConj_mono_right _ (initLibc_frame_split rb0.sp)))
  refine Entails.trans (by sep_perm : _ ⊢
    StackBelow rb0.sp cap ∗ (effErased ∗ ctx ∗ regsOwn rb0 ∗ tpidrOwn .discarded tp ∗ pre)) ?_
  refine Entails.trans (sepConj_mono_left _ hStackSplit) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜400 ≤ rb0.sp.toNat⌝ ∗ _)
    (pure_sepConj_elim_left fun hSpGe => ?_)
  -- Refine L2 `wpBlockTerm` to L1 `wpBlockTerm` via `init_libc_setup_cert2`
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_libc_setup_l2 init_libc_setup_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_libc_setup_l1 init_libc_setup_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      init_libc_setup_cert2
  let postWp : List Val → SepProp := fun vs => ∃ₛ x0Val : BitVec 64, ⌜vs = [.int .w64 x0Val]⌝ ∗ post x0Val
  have hWp1 : (ctx ∗ pre ∗ ptsToUninit (ab0 0) 304) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_setup_l1 ab0
        postWp (fun _ => ⌜False⌝) (fun out _ => onExit out) 0
        [.int .w64 rb0.x0, .int .w64 rb0.x1] := by
    refine Entails.trans (sepConj_mono SepPersistent.persistent (hWp tp)) ?_
    exact hRef envCtx { tlsBase := tp } ab0 postWp (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 rb0.x0, .int .w64 rb0.x1]
  -- Build induction predicate `Φ` over `init_libc_setup_l1` blocks
  let Φ : BlockId → List Val → SepProp := fun blkId args =>
    ∀ₛ (bh : Arm64AtomBlockHint) (fs : FrameState Arm64Loc)
      (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      ⌜init_libc_setup_hints.blocks[blkId]? = some bh ∧ InitLibcFsOk rb0 ab0 fs⌝ -∗
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
          (fs.withSpOffset bh.spOff) bh.entryLocs bh.saved bh.retState args.reverse tr s ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
        ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56) -∗
      WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 bh.off) cont
  have hInd : ∀ blkId args,
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_setup_l1 ab0
        postWp (fun _ => ⌜False⌝) (fun out _ => onExit out) blkId args ⊢
      Φ blkId args := by
    refine wpBlockTerm_ind arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_setup_l1 ab0
      postWp (fun _ => ⌜False⌝) (fun out _ => onExit out) Φ ?_
    intro blkId args
    dsimp only [Φ]
    refine sepForall_intro fun bh => sepForall_intro fun fs =>
      sepForall_intro fun tr => sepForall_intro fun s =>
      sepImp_intro (sepImp_intro ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜init_libc_setup_hints.blocks[blkId]? = some bh ∧ InitLibcFsOk rb0 ab0 fs⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hBh, hFs⟩ => ?_)
    -- Unfold `wpBlockStep` on `init_libc_setup_l1.blocks[blkId]?`
    simp only [wpBlockStep]
    cases hBlk : init_libc_setup_l1.blocks[blkId]? with
    | none =>
        simp only [v4_pure]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
    | some blk =>
        simp only [seg_emitLeak_erased, v4_sepConj]
        have hChk := segCheckBlocksAux_getElem? init_libc_setup_cert1 hBh hBlk
        have hOnlyRet0 : init_libc_setup_l1.blocks.all
            (fun b => match b.term with | .ret vs => vs == [0] | .tailCall _ _ _ | .tailCallInd _ _ _ => false | _ => true) = true := by
          decide +kernel
        unfold segCheckBlock at hChk
        by_cases hDead : bh.dead = true
        · simp only [hDead, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hChk
          rcases hChk with ⟨hOpsNil, hTermUnr⟩
          rw [hOpsNil]
          cases hT : blk.term <;> simp [hT] at hTermUnr
          simp only [wpOps, wpTerm, v4_pure]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
        · simp only [hDead, Bool.false_eq_true, ↓reduceIte] at hChk
          by_cases hIsRet : (match blk.term with | .ret _ => true | _ => false) = true
          · -- Synthetic exit block 17 (`.ret [0]`) at offset `264 = 0x108`!
            have hTerm : blk.term = .ret [0] := by
              have hMemBlk : blk ∈ init_libc_setup_l1.blocks := List.mem_of_getElem? hBlk
              have hAll := List.all_eq_true.mp hOnlyRet0 blk hMemBlk
              cases hT : blk.term <;> simp [hT] at hIsRet hAll ⊢
              exact hAll
            rw [hTerm] at hChk ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hChk
            rcases hChk with ⟨⟨⟨⟨⟨⟨⟨hOff, _⟩, hSpOff⟩, hEL⟩, hSaved⟩, hRet⟩, _⟩, hOpsNil⟩
            have hElEq : bh.entryLocs = [(.x 0, 0)] := by
              cases hE : bh.entryLocs with
              | nil => simp [hE] at hEL
              | cons p ps =>
                  cases p with
                  | mk l v =>
                      cases l <;> cases v <;> cases ps <;> simp [hE] at hEL
                      rename_i n
                      rcases n with ⟨nv, hnv⟩
                      cases nv with
                      | zero => rfl
                      | succ _ => simp at hEL
            have hSavedEq : bh.saved = initLibcSavedSpilled := arm64SavedMapEq_eq hSaved
            have hRetEq : bh.retState = .spilled (-392) .w64 := savedLocState_beq_eq hRet
            rw [hOpsNil, hOff, hSpOff, hElEq, hSavedEq, hRetEq]
            simp only [wpOps, wpTerm, postWp, envGetList, List.map, envGet]
            refine Entails.trans (by sep_perm : _ ⊢
              (∃ₛ x0Val : BitVec 64, ⌜[args.reverse.getD 0 (.int .w64 0)] = [.int .w64 x0Val]⌝ ∗ post x0Val) ∗ _) ?_
            simp only [sepExists_sepConj_left]
            refine sepExists_elim fun x0Val => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ⌜[args.reverse.getD 0 (.int .w64 0)] = [.int .w64 x0Val]⌝ ∗ _)
              (pure_sepConj_elim_left fun hEqArg => ?_)
            have hArg0 : args.reverse.getD 0 (.int .w64 0) = .int .w64 x0Val := by
              injection hEqArg
            let rb1 := MachineRegs.ofState s
            have hStepUnpack :
                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                  (fs.withSpOffset (-400)) [(.x 0, 0)] initLibcSavedSpilled (.spilled (-392) .w64)
                  args.reverse tr s ⊢
                ⌜rb1.x0 = x0Val ∧ s.sp = rb0.sp - 0x190#64⌝ ∗
                regsOwn rb1 ∗ tpidrOwn .discarded tp ∗
                (PreservedMap.interp arm64L0Machine (fs.withSpOffset (-400)) initLibcSavedSpilled s ∗
                  retAddrRes arm64L0Machine cc2_0 (fs.withSpOffset (-400)) (.spilled (-392) .w64) s) := by
              dsimp only [L1StepRel, FrameState.withSpOffset, FrameState.currentSp]
              change (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  [(.x 0, 0)] args.reverse s ∧
                  s.sp = fs.entrySp + intToBv64 (-400) ∧ s.tpidrEl0 = tp⌝ ∗
                (regsOwn rb1 ∗ tpidrOwn .discarded s.tpidrEl0) ∗
                emp ∗
                PreservedMap.interp arm64L0Machine (fs.withSpOffset (-400)) initLibcSavedSpilled s ∗
                retAddrRes arm64L0Machine cc2_0 (fs.withSpOffset (-400)) (.spilled (-392) .w64) s) ⊢ _
              refine pure_sepConj_elim_left fun ⟨hMatch, hSsp, hTpS⟩ => ?_
              have hSsp' : s.sp = rb0.sp - 0x190#64 := by
                rw [hSsp, hFs.entrySp_eq]; simp only [intToBv64]; bv_omega
              have hX0Val : Arm64Loc.readLoc s (.x 0) = .int .w64 x0Val := by
                have hm := hMatch (.x 0) 0 (by simp [LocMap.lookup])
                rw [hm]; exact hArg0
              have hRb1X0 : rb1.x0 = x0Val := by
                have : Val.int .w64 rb1.x0 = Val.int .w64 x0Val := by
                  simpa [rb1, Arm64Loc.readLoc, MachineRegs.ofState] using hX0Val
                injection this
              rw [hTpS]
              refine pure_sepConj_intro_left ⟨hRb1X0, hSsp'⟩ ?_
              sep_perm
            refine Entails.trans (by sep_perm : _ ⊢
              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                (fs.withSpOffset (-400)) [(.x 0, 0)] initLibcSavedSpilled (.spilled (-392) .w64)
                args.reverse tr s ∗
              (StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗ post x0Val ∗
                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ freeSlotsRes rb0.sp bh.freeSlots)) ?_
            refine Entails.trans (sepConj_mono_left _ hStepUnpack) ?_
            refine Entails.trans (by sep_perm : _ ⊢ ⌜rb1.x0 = x0Val ∧ s.sp = rb0.sp - 0x190#64⌝ ∗ _)
              (pure_sepConj_elim_left fun ⟨hRb1X0, hSsp'⟩ => ?_)
            have hPres := seg_preserved_of_spilled hFs rfl hSsp'
            refine Entails.trans (by sep_perm : _ ⊢
              (PreservedMap.interp arm64L0Machine (fs.withSpOffset (-400)) initLibcSavedSpilled s ∗
                retAddrRes arm64L0Machine cc2_0 (fs.withSpOffset (-400)) (.spilled (-392) .w64) s) ∗
              (regsOwn rb1 ∗ tpidrOwn .discarded tp ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗ post x0Val ∗
                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ freeSlotsRes rb0.sp bh.freeSlots)) ?_
            refine Entails.trans (sepConj_mono_left _ hPres) ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜CalleeSavedPreserved
                { rb0 with sp := rb0.sp - 0x190#64, x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29 }
                rb1⌝ ∗ _)
              (pure_sepConj_elim_left fun hCs1 => ?_)
            have hRefl := wpAtEff_of_reachesEff (ReachesEff.refl
              (onExit := fun out _ => onExit out) (pc := base + BitVec.ofNat 64 264)
              (P := cont (base + 0x108#64)))
            have hPcEq : base + BitVec.ofNat 64 264 = base + 0x108#64 := rfl
            rw [hPcEq] at hRefl ⊢
            refine Entails.trans ?_ (Entails.trans hRefl (wpAtEff_mono fun pc' => by
              refine pure_sepConj_elim_left fun hEq => ?_
              rw [hEq]; exact Entails.refl _))
            dsimp only [cont]
            refine Entails.trans (by sep_perm : _ ⊢
              (regsOwn rb1 ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗
                post x0Val) ∗ tpidrOwn .discarded tp ∗
              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ freeSlotsRes rb0.sp bh.freeSlots)) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_elim_left _ _)) ?_
            refine sepConj_mono_left _ ?_
            refine pure_sepConj_intro_left ⟨rfl, hSpGe⟩ ?_
            refine Entails.trans ?_ (sepExists_intro _ rb1)
            refine Entails.trans ?_ (sepExists_intro _ x0Val)
            exact pure_sepConj_intro_left ⟨hRb1X0, hCs1⟩ (Entails.refl _)
          · -- Live block `0..16` (non-`.ret`): run `segBlockInsns_sound`!
            have hChkInsns : segCheckBlockInsns init_libc_setup_hints [] blk.term bh.insnsLen bh.off
                { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                  retState := bh.retState, spills := [] } bh.freeSlots blk.ops = true := by
              cases hT : blk.term with
              | ret _ => simp [hT] at hIsRet
              | _ => simpa [hT] using hChk
            let Rpad := ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56
            have hSim := segBlockInsns_sound pl ctx envCtx init_libc_setup_hints []
              rb0 ab0 tp cap blkId blk.term
              (fun tgt tgtArgs => Rpad ∗ Φ tgt tgtArgs)
              (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) cont
              hCode rfl hSpAl (Nat.le_trans (m := 96) (by decide +kernel) (by omega))
              rfl
              (by
                intro curOff desc calleeCc spec hMem hCc hCall hRelD
                simp only [init_libc_setup_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
                subst hMem
                simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
                have hOff : curOff = 0x28 := by
                  have hIn : ({ offset := curOff, kind := .call26, target := .sym "memset" false, addend := 0 } : RelocSite) ∈
                      init_libcAtom.relocs := List.mem_of_find?_eq_some hRelD
                  have hF : init_libcAtom.relocs.filter (fun r => r.kind == .call26 && r.target == .sym "memset" false) =
                      [({ offset := 0x28, kind := .call26, target := .sym "memset" false, addend := 0 } : RelocSite)] := by decide
                  have : ({ offset := curOff, kind := .call26, target := .sym "memset" false, addend := 0 } : RelocSite) ∈
                      [({ offset := 0x28, kind := .call26, target := .sym "memset" false, addend := 0 } : RelocSite)] := by
                    rw [← hF, List.mem_filter]; exact ⟨hIn, by simp⟩
                  simp only [List.mem_singleton, RelocSite.mk.injEq] at this
                  exact this.1
                subst hOff
                refine ⟨rfl, ?_⟩
                have hTgt : pl.callTarget init_libcAtom.id 0x28 (.sym "memset" false) = pl.symAddr "memset" := by
                  simp [LinkPlacement.callTarget, hVenMemset, LinkPlacement.targetBase]
                rw [hTgt]
                exact hCallMemset spec hCall)
              (by
                intro desc hMem
                simp only [init_libc_setup_hints, init_libc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
                rcases hMem with rfl | rfl | rfl
                · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym10]
                · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym11]
                · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym12])
              (by
                intro desc hMem
                simp only [init_libc_setup_hints, init_libc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
                rcases hMem with rfl | rfl | rfl
                · exact ⟨by simp [LinkPlacement.targetBase, hGot20], hGot21, hGot20Ctx⟩
                · exact ⟨by simp [LinkPlacement.targetBase, hGot22], hGot23, hGot22Ctx⟩
                · exact ⟨by simp [LinkPlacement.targetBase, hGot24], hGot25, hGot24Ctx⟩)
              (fun tgt tgtArgs bh' fs' tr' s' hBh' hFs' => by
                dsimp only [Φ, Rpad]
                refine Entails.trans (by sep_perm : _ ⊢
                  (∀ₛ (bh0 : Arm64AtomBlockHint) (fs0 : FrameState Arm64Loc)
                    (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
                    ⌜init_libc_setup_hints.blocks[tgt]? = some bh0 ∧ InitLibcFsOk rb0 ab0 fs0⌝ -∗
                    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                        (fs0.withSpOffset bh0.spOff) bh0.entryLocs bh0.saved bh0.retState tgtArgs.reverse tr0 s0 ∗
                      freeSlotsRes rb0.sp bh0.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                      ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56) -∗
                    WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 bh0.off) cont) ∗
                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                      (fs'.withSpOffset bh'.spOff) bh'.entryLocs bh'.saved bh'.retState tgtArgs.reverse tr' s' ∗
                    freeSlotsRes rb0.sp bh'.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                    ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56)) ?_
                refine Entails.trans (sepConj_mono_left _
                  (Entails.trans (sepForall_elim _ bh')
                    (Entails.trans (sepForall_elim _ fs')
                      (Entails.trans (sepForall_elim _ tr')
                        (Entails.trans (sepForall_elim _ s') (seg_elim_pure_wand ⟨hBh', hFs'⟩)))))) ?_
                exact sepImp_elim (Entails.refl _))
              (fun _ _ _ => by
                unfold L1RetRel
                simp only [v4_sepExistsT, v4_sepConj, v4_pure, sepExists_sepConj_right]
                refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ => ?_
                refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim))
              bh.insnsLen bh.off
              { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                retState := bh.retState, spills := [] }
              bh.freeSlots blk.ops fs args.reverse tr s hFs hChkInsns
            have hFramePad :
                (Rpad ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun out _ => onExit out)
                    blk.ops args.reverse (fun env' =>
                      wpTerm arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) blk.term env')) ⊢
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  blk.ops args.reverse (fun env' =>
                    wpTerm arm64V4Arch .erased envCtx blkId (fun tgt tgtArgs => Rpad ∗ Φ tgt tgtArgs)
                      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) blk.term env') := by
              rw [hFs.ab_eq]
              refine Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } ab0
                (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
                  seg_arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                Rpad blk.ops args.reverse _) ?_
              refine wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun _ _ h => h)
                blk.ops args.reverse fun env' => ?_
              cases hT : blk.term with
              | ret _ => simp [hT] at hIsRet
              | br tgt tArgs =>
                  exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) Rpad (.br tgt tArgs) env'
              | condBr c t tA f fA =>
                  exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) Rpad (.condBr c t tA f fA) env'
              | switch sc cs dflt =>
                  exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) Rpad (.switch sc cs dflt) env'
              | unreachable =>
                  simp only [wpTerm, v4_pure, v4_sepConj]
                  refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
              | tailCall _ _ _ | tailCallInd _ _ _ =>
                  have hMemBlk : blk ∈ init_libc_setup_l1.blocks := List.mem_of_getElem? hBlk
                  have hAll := List.all_eq_true.mp hOnlyRet0 blk hMemBlk
                  simp [hT] at hAll
            refine Entails.trans (by dsimp only [Rpad]; sep_perm : _ ⊢
              l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                (fs.withSpOffset bh.spOff) bh.entryLocs bh.saved bh.retState args.reverse tr s ∗
              freeSlotsRes rb0.sp bh.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
              (Rpad ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun out _ => onExit out)
                blk.ops args.reverse (fun env' =>
                  wpTerm arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) blk.term env'))) ?_
            exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFramePad)))) hSim
  -- Instantiate `hInd` at entry block `0`
  let s0 : _root_.Arm64.State := arm64ApplyRegs rb0 { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  have hRb0 : MachineRegs.ofState s0 = rb0 := arm64ApplyRegs_ofState rb0 _
  have hTp0 : s0.tpidrEl0 = tp := rfl
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb0.sp, spOffset := 0, ab := ab0, retAddr := rb0.x30,
      savedPreserved := fun l => Arm64Loc.readMachineRegs rb0 l }
  let bh0 : Arm64AtomBlockHint :=
    { off := 0, insnsLen := 16, entryLocs := [(.x 1, 0), (.x 0, 1)], spOff := 0,
      saved := initLibcSavedInReg, retState := .inReg,
      freeSlots := [-400, -392, -384, -376, -368], dead := false }
  have hBh0 : init_libc_setup_hints.blocks[0]? = some bh0 := rfl
  have hL1Step0 : (regsOwn rb0 ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
        (fs0.withSpOffset 0) [(.x 1, 0), (.x 0, 1)] initLibcSavedInReg .inReg
        ([Val.int .w64 rb0.x0, Val.int .w64 rb0.x1].reverse) [] s0 := by
    dsimp only [L1StepRel, FrameState.withSpOffset, FrameState.currentSp]
    change (regsOwn rb0 ∗ tpidrOwn .discarded tp) ⊢
      ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          [(.x 1, 0), (.x 0, 1)] [Val.int .w64 rb0.x1, Val.int .w64 rb0.x0] s0 ∧
        s0.sp = rb0.sp + intToBv64 0 ∧ s0.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0) ∗
      emp ∗
      PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) initLibcSavedInReg s0 ∗
      retAddrRes arm64L0Machine cc2_0 (fs0.withSpOffset 0) .inReg s0
    have hMatch0 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        [(.x 1, 0), (.x 0, 1)] [Val.int .w64 rb0.x1, Val.int .w64 rb0.x0] s0 := by
      intro l v hL
      have hLoc : Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb0 l := by
        rw [← hRb0, Arm64Loc.readMachineRegs_ofState]
      rw [hLoc]
      simp only [LocMap.lookup] at hL
      split at hL
      · rename_i heq
        simp only [Option.some.injEq] at hL; subst hL
        have hl : Arm64Loc.x 1 = l := by simpa using heq
        subst hl; rfl
      · split at hL
        · rename_i heq
          simp only [Option.some.injEq] at hL; subst hL
          have hl : Arm64Loc.x 0 = l := by simpa using heq
          subst hl; rfl
        · cases hL
    have hSp0 : s0.sp = rb0.sp + intToBv64 0 := by
      have : s0.sp = rb0.sp := by
        have := congrArg MachineRegs.sp hRb0; simpa [MachineRegs.ofState] using this
      rw [this]; simp only [intToBv64]; bv_omega
    rw [hRb0, hTp0]
    refine pure_sepConj_intro_left ⟨hMatch0, hSp0, rfl⟩ ?_
    refine Entails.trans (by sep_perm : (regsOwn rb0 ∗ tpidrOwn .discarded tp) ⊢
      (regsOwn rb0 ∗ tpidrOwn .discarded tp) ∗ emp ∗ emp) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (seg_preservedInReg_init hRb0))
  have hFinal := Entails.trans hWp1 (hInd 0 [.int .w64 rb0.x0, .int .w64 rb0.x1])
  dsimp only [Φ] at hFinal
  refine Entails.trans (by sep_perm : _ ⊢
    (effErased ∗ ctx) ∗ (regsOwn rb0 ∗ tpidrOwn .discarded tp) ∗
    (pre ∗ ptsToUninit (ab0 0) 304) ∗
    freeSlotsRes rb0.sp [-400, -392, -384, -376, -368] ∗
    StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
    ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56) ?_
  refine Entails.trans (sepConj_mono seg_l1Ctx_dup_ctx (sepConj_mono_left _ hL1Step0)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ctx ∗ pre ∗ ptsToUninit (ab0 0) 304) ∗
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
        (fs0.withSpOffset 0) [(.x 1, 0), (.x 0, 1)] initLibcSavedInReg .inReg
        ([Val.int .w64 rb0.x0, Val.int .w64 rb0.x1].reverse) [] s0 ∗
      freeSlotsRes rb0.sp [-400, -392, -384, -376, -368] ∗
      StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
      ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56)) ?_
  refine Entails.trans (sepConj_mono_left _ hFinal) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (sepForall_elim _ bh0)
      (Entails.trans (sepForall_elim _ fs0)
        (Entails.trans (sepForall_elim _ [])
          (Entails.trans (sepForall_elim _ s0) (seg_elim_pure_wand ⟨hBh0, seg_initLibcFsOk_init rb0 ab0⟩)))))) ?_
  have hPc0 : base + BitVec.ofNat 64 bh0.off = pl.atomAddr init_libcAtom.id := by simp [base, bh0]
  refine Entails.trans (sepImp_elim (Entails.refl _)) ?_
  rw [hPc0]; exact Entails.refl _

/-- Post-TLS segment (`+0x10c .. +0x1d4`) V4 lowering for `init_libcAtom`: runs `__init_ssp`,
    SUID/AT_SECURE checks, and the 400-byte frame epilogue/return, taking `tpidrOwn .discarded tp`
    directly so `ErrnoOwn` frames cleanly without `SepNoTpidr`. -/
theorem init_libc_post_tls_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (rb0 rb2 : MachineRegs) (tp : BitVec 64) (cap : Nat)
    (pre post : SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded init_libcAtom pl)
    (hVenSsp : pl.veneerAt init_libcAtom.id 0x110 = none)
    (hNdefSsp : pl.undefWeak "__init_ssp" = false)
    (hSpAl : rb0.sp.toNat % 16 = 0)
    (hSpGe : 400 ≤ rb0.sp.toNat)
    (hCap : 496 ≤ cap)
    (hCs : CalleeSavedPreserved
      { rb0 with sp := rb0.sp - 0x190#64, x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21, x29 := rb2.x29 }
      rb2)
    (hCallSsp : ∀ (spec : V4CallSpec SepProp), envCtx.calls 3 2 spec →
      AbiCallOk onExit (pl.symAddr "__init_ssp") ctx
        (V4CallSpec.toAbiSpec cc1_0 0 spec) .sysv)
    (hWp :
      let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + intToBv64 (-304)
      pre ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_post_tls_l2 ab0
          (fun vs => ⌜vs = []⌝ ∗ |==> (ptsToUninit (ab0 0) 304 ∗ post))
          (fun _ => ⌜False⌝) (fun out _ => onExit out) 0 []) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x10c#64)
      (ctx ∗ regsOwn rb2 ∗ tpidrOwn .discarded tp ∗
        StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
        initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗ pre)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = rb0.sp ∧ CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗ post) := by
  refine Reaches.bupd_post ?_
  rw [reaches_iff_reachesEff_erased]
  refine reachesEff_of_wpAtEff ?_
  let base := pl.atomAddr init_libcAtom.id
  let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + intToBv64 (-304)
  let cont : BitVec 64 → SepProp := fun pc' =>
    |==> (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
      ⌜rb'.sp = rb0.sp ∧ CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp cap ∗ post)
  let postWp : List Val → SepProp := fun vs => ⌜vs = []⌝ ∗ |==> (ptsToUninit (ab0 0) 304 ∗ post)
  -- Refine L2 `wpBlockTerm` to L1 `wpBlockTerm` via `init_libc_post_tls_cert2`
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_libc_post_tls_l2 init_libc_post_tls_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      init_libc_post_tls_l1 init_libc_post_tls_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      init_libc_post_tls_cert2
  have hWp1 : (ctx ∗ pre) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_post_tls_l1 ab0
        postWp (fun _ => ⌜False⌝) (fun out _ => onExit out) 0 [] :=
    Entails.trans (sepConj_mono SepPersistent.persistent hWp)
      (hRef envCtx { tlsBase := tp } ab0 postWp (fun _ => ⌜False⌝) (fun out _ => onExit out) [])
  let Rpad := ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56
  let Φ : BlockId → List Val → SepProp := fun blkId args =>
    ∀ₛ (bh : Arm64AtomBlockHint) (fs : FrameState Arm64Loc)
      (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      ⌜init_libc_post_tls_hints.blocks[blkId]? = some bh ∧ InitLibcFsOk rb0 ab0 fs⌝ -∗
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
          (fs.withSpOffset bh.spOff) bh.entryLocs bh.saved bh.retState args.reverse tr s ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗ Rpad) -∗
      WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 bh.off) cont
  have hInd : ∀ blkId args,
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_post_tls_l1 ab0
        postWp (fun _ => ⌜False⌝) (fun out _ => onExit out) blkId args ⊢
      Φ blkId args := by
    refine wpBlockTerm_ind arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_post_tls_l1 ab0
      postWp (fun _ => ⌜False⌝) (fun out _ => onExit out) Φ ?_
    intro blkId args
    dsimp only [Φ]
    refine sepForall_intro fun bh => sepForall_intro fun fs =>
      sepForall_intro fun tr => sepForall_intro fun s =>
      sepImp_intro (sepImp_intro ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜init_libc_post_tls_hints.blocks[blkId]? = some bh ∧ InitLibcFsOk rb0 ab0 fs⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hBh, hFs⟩ => ?_)
    simp only [wpBlockStep]
    cases hBlk : init_libc_post_tls_l1.blocks[blkId]? with
    | none =>
        simp only [v4_pure]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
    | some blk =>
        simp only [seg_emitLeak_erased, v4_sepConj]
        have hChk := segCheckBlocksAux_getElem? init_libc_post_tls_cert1 hBh hBlk
        have hNoTail : init_libc_post_tls_l1.blocks.all
            (fun b => match b.term with | .tailCall _ _ _ | .tailCallInd _ _ _ => false | _ => true) = true := by
          decide +kernel
        unfold segCheckBlock at hChk
        by_cases hDead : bh.dead = true
        · simp only [hDead, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hChk
          rcases hChk with ⟨hOpsNil, hTermUnr⟩
          rw [hOpsNil]
          cases hT : blk.term <;> simp [hT] at hTermUnr
          simp only [wpOps, wpTerm, v4_pure]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
        · simp only [hDead, Bool.false_eq_true, ↓reduceIte] at hChk
          have hSim := segBlockInsns_sound pl ctx envCtx init_libc_post_tls_hints
            [-400, -392, -384, -376, -368] rb0 ab0 tp cap blkId blk.term
            (fun tgt tgtArgs => Rpad ∗ Φ tgt tgtArgs)
            (fun vs => Rpad ∗ postWp vs) (fun _ => ⌜False⌝) cont
            hCode rfl hSpAl (Nat.le_trans (m := 96) (by decide +kernel) (by omega))
            rfl
            (by
              intro curOff desc calleeCc spec hMem hCc hCall hRelD
              simp only [init_libc_post_tls_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
              subst hMem
              simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
              have hOff : curOff = 0x110 := by
                have hIn : ({ offset := curOff, kind := .call26, target := .sym "__init_ssp" true, addend := 0 } : RelocSite) ∈
                    init_libcAtom.relocs := List.mem_of_find?_eq_some hRelD
                have hF : init_libcAtom.relocs.filter (fun r => r.kind == .call26 && r.target == .sym "__init_ssp" true) =
                    [({ offset := 0x110, kind := .call26, target := .sym "__init_ssp" true, addend := 0 } : RelocSite)] := by decide
                have : ({ offset := curOff, kind := .call26, target := .sym "__init_ssp" true, addend := 0 } : RelocSite) ∈
                    [({ offset := 0x110, kind := .call26, target := .sym "__init_ssp" true, addend := 0 } : RelocSite)] := by
                  rw [← hF, List.mem_filter]; exact ⟨hIn, by simp⟩
                simp only [List.mem_singleton, RelocSite.mk.injEq] at this
                exact this.1
              subst hOff
              refine ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hNdefSsp, ?_⟩
              have hTgt : pl.callTarget init_libcAtom.id 0x110 (.sym "__init_ssp" true) = pl.symAddr "__init_ssp" := by
                simp [LinkPlacement.callTarget, hVenSsp, LinkPlacement.targetBase]
              rw [hTgt]
              exact hCallSsp spec hCall)
            (by intro desc hMem; simp [init_libc_post_tls_hints] at hMem)
            (by intro desc hMem; simp [init_libc_post_tls_hints] at hMem)
            (fun tgt tgtArgs bh' fs' tr' s' hBh' hFs' => by
              dsimp only [Φ]
              refine Entails.trans (by sep_perm : _ ⊢
                (∀ₛ (bh0 : Arm64AtomBlockHint) (fs0 : FrameState Arm64Loc)
                  (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
                  ⌜init_libc_post_tls_hints.blocks[tgt]? = some bh0 ∧ InitLibcFsOk rb0 ab0 fs0⌝ -∗
                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                      (fs0.withSpOffset bh0.spOff) bh0.entryLocs bh0.saved bh0.retState tgtArgs.reverse tr0 s0 ∗
                    freeSlotsRes rb0.sp bh0.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗ Rpad) -∗
                  WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 bh0.off) cont) ∗
                (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
                    (fs'.withSpOffset bh'.spOff) bh'.entryLocs bh'.saved bh'.retState tgtArgs.reverse tr' s' ∗
                  freeSlotsRes rb0.sp bh'.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗ Rpad)) ?_
              refine Entails.trans (sepConj_mono_left _
                (Entails.trans (sepForall_elim _ bh')
                  (Entails.trans (sepForall_elim _ fs')
                    (Entails.trans (sepForall_elim _ tr')
                      (Entails.trans (sepForall_elim _ s') (seg_elim_pure_wand ⟨hBh', hFs'⟩)))))) ?_
              exact sepImp_elim (Entails.refl _))
            (fun fs' pc' hFs' => by
              -- Unpack `L1RetRel`, merge 400B frame back into `StackBelow rb0.sp cap`, and conclude `cont pc'`!
              unfold L1RetRel
              simp only [postWp, v4_sepExistsT, v4_sepConj, v4_pure, sepExists_sepConj_right]
              refine sepExists_elim fun s' => sepExists_elim fun rv => sepExists_elim fun tr' => ?_
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜pc' = fs'.retAddr ∧
                  List.map (arm64L0Machine.readLoc s') cc2_0.retLocs = rv ∧
                  PreservedMatch arm64L0Machine.readLoc arm64L0Machine.spLoc cc2_0 fs'.savedPreserved s' ∧
                  (arm64L0Machine.readSp s' = if cc2_0.callerReturnSlot = true then fs'.entrySp + 8#64 else fs'.entrySp) ∧
                  arm64L0Machine.readTls s' = arm64V4Arch.tlsBase { tlsBase := tp }⌝ ∗ _)
                (pure_sepConj_elim_left fun ⟨hPc, _, hPm, hSpRet, _⟩ => ?_)
              have hPc' : pc' = rb0.x30 := by rw [hPc, hFs'.retAddr_eq]
              have hSp' : arm64L0Machine.readSp s' = rb0.sp := by
                simpa [cc2_0, aapcs64CallConv, mkArm64CallConv, hFs'.entrySp_eq] using hSpRet
              have hCsRet : CalleeSavedPreserved rb0 (MachineRegs.ofState s') :=
                seg_calleeSaved_of_preservedMatch hFs' hSp' hPm
              have hRbSp : (MachineRegs.ofState s').sp = rb0.sp := hCsRet.sp_eq
              have hStackMerge :
                  (StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                    freeSlotsRes rb0.sp [-400, -392, -384, -376, -368] ∗ Rpad ∗
                    ptsToUninit (ab0 0) 304) ⊢ StackBelow rb0.sp cap := by
                have hU := initLibc_frame_merge rb0.sp
                have hFree := stackBelow_free_uninit (sp := rb0.sp) (rem := cap - 400) (frame := 400) hSpGe
                have hCapEq : cap - 400 + 400 = cap := by omega
                rw [hCapEq] at hFree
                rw [← hFree]
                refine Entails.trans (by dsimp only [Rpad, ab0]; sep_perm : _ ⊢
                  StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                  (freeSlotsRes rb0.sp [-400, -392, -384, -376, -368] ∗
                    ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗ ptsToUninit (rb0.sp + intToBv64 (-304)) 304)) ?_
                exact sepConj_mono_right _ hU
              dsimp only [cont]
              refine Entails.trans (by
                dsimp only [arm64L0Machine, arm64StateOwn, cc2_0, aapcs64CallConv, mkArm64CallConv]
                sep_perm : _ ⊢
                (|==> (ptsToUninit (ab0 0) 304 ∗ post)) ∗
                (regsOwn (MachineRegs.ofState s') ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                  freeSlotsRes rb0.sp [-400, -392, -384, -376, -368] ∗ Rpad) ∗
                (tpidrOwn .discarded s'.tpidrEl0 ∗ emp ∗ emp ∗ ⌜rv = []⌝)) ?_
              refine Entails.trans (sepConj_mono_right _ (sepConj_elim_left _ _)) ?_
              refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
              refine Entails.trans (by sep_perm : _ ⊢
                regsOwn (MachineRegs.ofState s') ∗
                (StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
                  freeSlotsRes rb0.sp [-400, -392, -384, -376, -368] ∗ Rpad ∗
                  ptsToUninit (ab0 0) 304) ∗ post) ?_
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left post hStackMerge)) ?_
              refine pure_sepConj_intro_left hPc' ?_
              refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
              exact pure_sepConj_intro_left ⟨hRbSp, hCsRet⟩ (Entails.refl _))
            bh.insnsLen bh.off
            { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
              retState := bh.retState, spills := [] }
            bh.freeSlots blk.ops fs args.reverse tr s hFs hChk
          have hFramePad :
              (Rpad ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun out _ => onExit out)
                  blk.ops args.reverse (fun env' =>
                    wpTerm arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) blk.term env')) ⊢
              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                blk.ops args.reverse (fun env' =>
                  wpTerm arm64V4Arch .erased envCtx blkId (fun tgt tgtArgs => Rpad ∗ Φ tgt tgtArgs)
                    (fun vs => Rpad ∗ postWp vs) (fun _ => ⌜False⌝) blk.term env') := by
            rw [hFs.ab_eq]
            refine Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } ab0
              (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
                seg_arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
              Rpad blk.ops args.reverse _) ?_
            refine wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun _ _ h => h)
              blk.ops args.reverse fun env' => ?_
            cases hT : blk.term with
            | ret vs =>
                exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) Rpad (.ret vs) env'
            | br tgt tArgs =>
                exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) Rpad (.br tgt tArgs) env'
            | condBr c t tA f fA =>
                exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) Rpad (.condBr c t tA f fA) env'
            | switch sc cs dflt =>
                exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) Rpad (.switch sc cs dflt) env'
            | unreachable =>
                simp only [wpTerm, v4_pure, v4_sepConj]
                refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
            | tailCall _ _ _ | tailCallInd _ _ _ =>
                have hMemBlk : blk ∈ init_libc_post_tls_l1.blocks := List.mem_of_getElem? hBlk
                have hAll := List.all_eq_true.mp hNoTail blk hMemBlk
                simp [hT] at hAll
          refine Entails.trans (by sep_perm : _ ⊢
            l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
              (fs.withSpOffset bh.spOff) bh.entryLocs bh.saved bh.retState args.reverse tr s ∗
            freeSlotsRes rb0.sp bh.freeSlots ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
            (Rpad ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab0 (fun out _ => onExit out)
              blk.ops args.reverse (fun env' =>
                wpTerm arm64V4Arch .erased envCtx blkId Φ postWp (fun _ => ⌜False⌝) blk.term env'))) ?_
          exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFramePad)))) hSim
  -- Instantiate `hInd` at entry block `0` (`+0x10c`)
  let s2 : _root_.Arm64.State := arm64ApplyRegs rb2 { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  have hRb2 : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 _
  have hTp2 : s2.tpidrEl0 = tp := rfl
  let fs2 : FrameState Arm64Loc :=
    { entrySp := rb0.sp, spOffset := -400, ab := ab0, retAddr := rb0.x30,
      savedPreserved := fun l => match l with
        | .v n => if 8 ≤ n.val ∧ n.val ≤ 15 then Arm64Loc.readMachineRegs rb2 (.v n)
                  else Arm64Loc.readMachineRegs rb0 (.v n)
        | _ => Arm64Loc.readMachineRegs rb0 l }
  have hFs2 : InitLibcFsOk rb0 ab0 fs2 := seg_initLibcFsOk_resume rb0 rb2 ab0 hCs
  have hBh0 : init_libc_post_tls_hints.blocks[0]? = some
      { off := 268, insnsLen := 5, entryLocs := [], spOff := -400,
        saved := initLibcSavedSpilled, retState := .spilled (-392) .w64,
        freeSlots := [], dead := false } := rfl
  have hV815 : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      Arm64Loc.readMachineRegs rb2 (.v n) = fs2.savedPreserved (.v n) := by
    intro n hlo hhi; simp [fs2, hlo, hhi]
  have hL1Step2 : (regsOwn rb2 ∗ tpidrOwn .discarded tp ∗ initLibcSavedSlots rb0) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
        (fs2.withSpOffset (-400)) [] initLibcSavedSpilled (.spilled (-392) .w64) [] [] s2 := by
    dsimp only [L1StepRel, FrameState.withSpOffset, FrameState.currentSp]
    change (regsOwn rb2 ∗ tpidrOwn .discarded tp ∗ initLibcSavedSlots rb0) ⊢
      ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc [] [] s2 ∧
        s2.sp = rb0.sp + intToBv64 (-400) ∧ s2.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded s2.tpidrEl0) ∗
      emp ∗
      PreservedMap.interp arm64L0Machine (fs2.withSpOffset (-400)) initLibcSavedSpilled s2 ∗
      retAddrRes arm64L0Machine cc2_0 (fs2.withSpOffset (-400)) (.spilled (-392) .w64) s2
    have hSp2 : s2.sp = rb0.sp + intToBv64 (-400) := by
      have h1 : s2.sp = rb2.sp := by
        have := congrArg MachineRegs.sp hRb2; simpa [MachineRegs.ofState] using this
      rw [h1, hCs.sp_eq]; simp only [intToBv64]; bv_omega
    rw [hRb2, hTp2]
    refine pure_sepConj_intro_left ⟨fun _ _ h => by simp [LocMap.lookup] at h, hSp2, rfl⟩ ?_
    refine Entails.trans (by sep_perm : (regsOwn rb2 ∗ tpidrOwn .discarded tp ∗ initLibcSavedSlots rb0) ⊢
      (regsOwn rb2 ∗ tpidrOwn .discarded tp) ∗ emp ∗ initLibcSavedSlots rb0) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (seg_spilled_of_preserved hFs2 hRb2 hCs hV815))
  have hFinal := Entails.trans hWp1 (hInd 0 [])
  dsimp only [Φ] at hFinal
  refine Entails.trans (by sep_perm : _ ⊢
    (effErased ∗ ctx) ∗ (regsOwn rb2 ∗ tpidrOwn .discarded tp ∗ initLibcSavedSlots rb0) ∗
    pre ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗ Rpad) ?_
  refine Entails.trans (sepConj_mono seg_l1Ctx_dup_ctx (sepConj_mono_left _ hL1Step2)) ?_
  refine Entails.trans (by dsimp only [freeSlotsRes]; sep_perm : _ ⊢
    (ctx ∗ pre) ∗
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc2_0
        (fs2.withSpOffset (-400)) [] initLibcSavedSpilled (.spilled (-392) .w64) [] [] s2 ∗
      freeSlotsRes rb0.sp [] ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗ Rpad)) ?_
  refine Entails.trans (sepConj_mono_left _ hFinal) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (sepForall_elim _ _)
      (Entails.trans (sepForall_elim _ fs2)
        (Entails.trans (sepForall_elim _ [])
          (Entails.trans (sepForall_elim _ s2) (seg_elim_pure_wand ⟨hBh0, hFs2⟩)))))) ?_
  have hPc2 : base + BitVec.ofNat 64 268 = pl.atomAddr init_libcAtom.id + 0x10c#64 := rfl
  rw [← hPc2]
  exact sepImp_elim (Entails.refl _)

/-- Composed tail lowering (`+0x108 .. +0x1d4`) for `init_libcAtom`: bridges `+0x108: bl __init_tls`
    (which consumes `tpidrOwn .full oldTp` and produces `tpidrOwn .discarded tp ∗ ErrnoOwn`) into
    `init_libc_post_tls_reaches_v4` (`+0x10c .. +0x1d4`), keeping `InitLibcTail.lean` free of
    all V1 `sym_*` / `step_atom_*` steps. -/
theorem init_libc_tail_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (rb0 rb1 : MachineRegs) (cap : Nat)
    (tlsSpec : AbiSpec) (Rtail post : SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded init_libcAtom pl)
    (hVenTls : pl.veneerAt init_libcAtom.id 0x108 = none)
    (hVenSsp : pl.veneerAt init_libcAtom.id 0x110 = none)
    (hNdefSsp : pl.undefWeak "__init_ssp" = false)
    (hSpAl : rb0.sp.toNat % 16 = 0)
    (hSpGe : 400 ≤ rb0.sp.toNat)
    (hCap : 496 ≤ cap)
    (hTlsStack : tlsSpec.stackNeed ≤ cap - 400)
    (hCs1 : CalleeSavedPreserved
      { rb0 with sp := rb0.sp - 0x190#64, x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29 }
      rb1)
    (hTls : AbiCallOk onExit (pl.symAddr "__init_tls") ctx tlsSpec .sysv)
    (hCallSsp : ∀ (spec : V4CallSpec SepProp), envCtx.calls 3 2 spec →
      AbiCallOk onExit (pl.symAddr "__init_ssp") ctx
        (V4CallSpec.toAbiSpec cc1_0 0 spec) .sysv)
    (hPostTls : ∀ (rv : MachineRegs),
      (tlsSpec.post { rb1 with x30 := pl.atomAddr init_libcAtom.id + 0x10c#64 } rv ∗ Rtail) ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗
        let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + intToBv64 (-304)
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_post_tls_l2 ab0
          (fun vs => ⌜vs = []⌝ ∗ |==> (ptsToUninit (ab0 0) 304 ∗ post))
          (fun _ => ⌜False⌝) (fun out _ => onExit out) 0 []) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x108#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
        initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗
        tlsSpec.pre { rb1 with x30 := pl.atomAddr init_libcAtom.id + 0x10c#64 } ∗ Rtail)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = rb0.sp ∧ CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗ post) := by
  have hRelTls : relocSiteAt init_libcAtom.relocs 0x108 =
      some { offset := 0x108, kind := .call26, target := .sym "__init_tls" false, addend := 0 } := by
    decide
  have hSp1 : rb1.sp = rb0.sp - 0x190#64 := hCs1.sp_eq
  have hSp1Al : rb1.sp.toNat % 16 = 0 := by
    rw [hSp1]
    have h400 : (0x190#64 : BitVec 64).toNat = 400 := rfl
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h400]; exact hSpGe)), h400]
    omega
  have hTgtTls : pl.callTarget init_libcAtom.id 0x108 (.sym "__init_tls" false) = pl.symAddr "__init_tls" := by
    simp [LinkPlacement.callTarget, hVenTls, LinkPlacement.targetBase]
  have hNextPc : pl.atomAddr init_libcAtom.id + 0x108#64 + 4#64 = pl.atomAddr init_libcAtom.id + 0x10c#64 := by
    bv_omega
  have hSbEq : StackBelow (rb0.sp - 0x190#64) (cap - 400) = StackBelow rb1.sp (cap - 400) := by
    rw [hSp1]
  refine Reaches.mono_pre
    (by rw [hSbEq, ← hNextPc]; sep_perm : _ ⊢
      ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp (cap - 400) ∗
      tlsSpec.pre { rb1 with x30 := pl.atomAddr init_libcAtom.id + 0x108#64 + 4#64 } ∗
      (initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗ Rtail)) ?_
  refine step_atom_call26 (atom := init_libcAtom) (pl := pl) (off := 0x108)
    (r := { offset := 0x108, kind := .call26, target := .sym "__init_tls" false, addend := 0 })
    (cap := cap - 400) (spec := tlsSpec) (flavor := .sysv)
    hCode hRelTls rfl rfl (by simp [LinkPlacement.isUndefWeakTarget]) (by decide) (by decide)
    hSp1Al hTlsStack (by rwa [hTgtTls]) fun rb2 hCsCall => ?_
  rw [hNextPc]
  have hCs2 : CalleeSavedPreserved
      { rb0 with sp := rb0.sp - 0x190#64, x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21, x29 := rb2.x29 }
      rb2 := by
    have hSp2 : rb2.sp = rb0.sp - 0x190#64 := by rw [hCsCall.sp_eq]; exact hCs1.sp_eq
    exact
      { x19_eq := rfl
        x20_eq := rfl
        x21_eq := rfl
        x22_eq := hCsCall.x22_eq.trans hCs1.x22_eq
        x23_eq := hCsCall.x23_eq.trans hCs1.x23_eq
        x24_eq := hCsCall.x24_eq.trans hCs1.x24_eq
        x25_eq := hCsCall.x25_eq.trans hCs1.x25_eq
        x26_eq := hCsCall.x26_eq.trans hCs1.x26_eq
        x27_eq := hCsCall.x27_eq.trans hCs1.x27_eq
        x28_eq := hCsCall.x28_eq.trans hCs1.x28_eq
        x29_eq := rfl
        sp_eq  := hSp2
        d8_eq  := hCsCall.d8_eq.trans hCs1.d8_eq
        d9_eq  := hCsCall.d9_eq.trans hCs1.d9_eq
        d10_eq := hCsCall.d10_eq.trans hCs1.d10_eq
        d11_eq := hCsCall.d11_eq.trans hCs1.d11_eq
        d12_eq := hCsCall.d12_eq.trans hCs1.d12_eq
        d13_eq := hCsCall.d13_eq.trans hCs1.d13_eq
        d14_eq := hCsCall.d14_eq.trans hCs1.d14_eq
        d15_eq := hCsCall.d15_eq.trans hCs1.d15_eq }
  let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + intToBv64 (-304)
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      (tpidrOwn .discarded tp ∗
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } init_libc_post_tls_l2 ab0
          (fun vs => ⌜vs = []⌝ ∗ |==> (ptsToUninit (ab0 0) 304 ∗ post))
          (fun _ => ⌜False⌝) (fun out _ => onExit out) 0 []) ∗
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
        initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56))
    (by
      rw [← hSbEq]
      refine Entails.trans (by sep_perm : _ ⊢
        (tlsSpec.post { rb1 with x30 := pl.atomAddr init_libcAtom.id + 0x10c#64 } rb2 ∗ Rtail) ∗
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 0x190#64) (cap - 400) ∗
          initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56)) ?_
      refine Entails.trans (sepConj_mono_left _ (hPostTls rb2)) ?_
      simp only [sepExists_sepConj_left]
      exact Entails.refl _) ?_
  refine Reaches.exists_left fun tp => ?_
  refine Reaches.mono_pre ?_
    (init_libc_post_tls_reaches_v4 pl ctx envCtx rb0 rb2 tp cap _ post
      hCode hVenSsp hNdefSsp hSpAl hSpGe hCap hCs2 hCallSsp (Entails.refl _))
  dsimp only [ab0]; sep_perm

end

end VerifiedLibraries.MuslRust.V4
