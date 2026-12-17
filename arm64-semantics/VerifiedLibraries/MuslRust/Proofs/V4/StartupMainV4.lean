/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Generated.StartupMainV4
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
public import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.V4.Arm64RulesAlu
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.ObjUnit
import ProofLib.Core.V4.Tactics
import ProofLib.Effects.Hoare
import ProofLib.Process.ElfInitCore
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomRules
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering & Segment Helpers for CRT Startup

Kernel-verified (`decide +kernel`) L0 → L1 (`checkMuslAtom` / `checkStraightSeg`) and L1 → L2
(`checkRaise`) lowering certificates for:
- `start_cAtom` (`_start_c`: 3× interleaved GOT loads + `.jump26` tail call to `__libc_start_main`),
- `libc_start_main_stage2Atom` (`libc_start_main_stage2`: 48-byte frame, `bl __libc_start_init`,
  `blr x21` for `main`, `bl exit`),
- `libc_start_mainAtom` (`__libc_start_main`: 48-byte frame, `bl __init_libc`, `adrp+add`
  `libc_start_main_stage2`, epilogue restore, `br x16`),
- V4 split-stage segment lowering lemmas (`libc_start_main_stage2_prologue_reaches_v4`,
  `libc_start_main_stage2_prep_main_reaches_v4`, `libc_start_main_prologue_reaches_v4`,
  `libc_start_main_epilogue_reaches_v4`, `start_c_body_reaches_v4`, and `start_body_reaches_v4`)
  discharging `tpidrOwn` via `reaches_elim_tpidr_discarded` so polymorphic `SepProp` hooks
  frame cleanly outside.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust

/-! ## 1. Shared Private Helpers & Straight-Line V4 Segment Checker -/

private def startupSavedInReg : PreservedMap Arm64Loc :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def stage2SavedSpilled : PreservedMap Arm64Loc :=
  [(.x 19, .spilled (-32) .w64), (.x 20, .spilled (-24) .w64),
   (.x 21, .spilled (-16) .w64), (.x 22, .spilled (-8) .w64),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-48) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def lsmSavedSpilled : PreservedMap Arm64Loc :=
  [(.x 19, .spilled (-32) .w64), (.x 20, .spilled (-24) .w64),
   (.x 21, .spilled (-16) .w64), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-48) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def freeSlotsRes (entrySp : BitVec 64) : List Int → SepProp
  | [] => emp
  | off :: rest => wpWritable arm64V4Arch.logic (entrySp + intToBv64 off) 8 ∗ freeSlotsRes entrySp rest

private theorem freeSlotsRes_removeSlot {entrySp : BitVec 64} {x : Int} {slots slots' : List Int}
    (h : removeSlot? x slots = some slots') :
    freeSlotsRes entrySp slots ⊢
      wpWritable arm64V4Arch.logic (entrySp + intToBv64 x) 8 ∗ freeSlotsRes entrySp slots' := by
  induction slots generalizing slots' with
  | nil => cases h
  | cons y ys ih =>
      simp only [removeSlot?] at h
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq
        cases h; subst heq
        exact Entails.refl _
      · cases hRec : removeSlot? x ys with
        | none => simp [hRec] at h
        | some ys' =>
            simp only [hRec, Option.map_some, Option.some.injEq] at h
            subst h
            dsimp only [freeSlotsRes]
            refine Entails.trans (sepConj_mono_right _ (ih hRec)) ?_
            sep_perm

private theorem ptsTo_to_wpWritable {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo a .full bs ⊢ wpWritable arm64V4Arch.logic a n := by
  unfold wpWritable
  change ptsTo a .full bs ⊢ ptsToUninit a n ∨ₛ ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗ ptsTo a .full oldBs
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans (pure_sepConj_intro_left hlen (Entails.refl _)) ?_
  exact sepExists_intro (fun bs' => ⌜bs'.length = n⌝ ∗ ptsTo a .full bs') bs

private theorem wpWritable_to_bupd_uninit (a : BitVec 64) (n : Nat) :
    wpWritable arm64V4Arch.logic a n ⊢ |==> ptsToUninit a n := by
  unfold wpWritable
  change (ptsToUninit a n ∨ₛ ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗ ptsTo a .full oldBs) ⊢ _
  refine sepOr_elim (bupd_intro _) (sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_)
  rw [← hlen]
  exact ptsTo_uninit_of_full a bs

private theorem codeAtomLoaded_decoded {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {insn : _root_.Arm64.Instr}
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn)
    (hsvc : insn = .system false 0#16 →
      word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord) :
    CodeAtomLoaded atom pl ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn := by
  refine Entails.trans (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom) ?_
  refine pure_sepConj_elim_left fun hAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE atom.bytes off))
  exact pure_sepConj_intro_left ⟨hAl, hdec, hsvc⟩ Entails.rfl

private theorem l1Ctx_dup_local (ctx : SepProp) :
    l1Ctx arm64L0Machine .erased ctx ⊢
      (l1Ctx arm64L0Machine .erased ctx ∗ l1Ctx arm64L0Machine .erased ctx) := by
  dsimp only [l1Ctx]
  have hDup : (□ ctx) ⊢ (□ ctx ∗ □ ctx) := Entails.of_eq (pers_dup (□ ctx))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ ctx ∗ □ ctx) ∗ emp) ⊢ ((□ ctx ∗ emp) ∗ (□ ctx ∗ emp))
  sep_perm

private theorem l1Ctx_dup_extract_local {ctx P : SepProp} (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine .erased ctx ⊢ (l1Ctx arm64L0Machine .erased ctx ∗ P) := by
  dsimp only [l1Ctx]
  have hDup : (□ ctx) ⊢ (□ ctx ∗ P) :=
    Entails.trans (Entails.of_eq (pers_dup (□ ctx)))
      (sepConj_mono (Entails.refl _) (Entails.trans (pers_elim ctx) h))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ ctx ∗ P) ∗ emp) ⊢ ((□ ctx ∗ emp) ∗ P)
  sep_perm

private theorem sp_aligned_of_offset {entrySp sSp : BitVec 64} {spOff : Int}
    (hEntry : entrySp.toNat % 16 = 0) (hOff : spOff % 16 = 0)
    (hEq : sSp = entrySp + intToBv64 spOff) :
    (sSp &&& 0xf#64) == 0#64 := by
  rw [hEq, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (entrySp + intToBv64 spOff).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold intToBv64
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private def findPrefixSplitAux (chk : List Op → Option Arm64StepState)
    (revPref : List Op) : List Op → Option (Arm64StepState × List Op × List Op)
  | [] =>
      let pref := revPref.reverse
      match chk pref with
      | some st' => some (st', pref, [])
      | none => none
  | o :: rest =>
      let pref := revPref.reverse
      match chk pref with
      | some st' => some (st', pref, o :: rest)
      | none => findPrefixSplitAux chk (o :: revPref) rest

private def findPrefixSplit (chk : List Op → Option Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  findPrefixSplitAux chk [] ops

private theorem findPrefixSplitAux_sound (chk : List Op → Option Arm64StepState)
    (revPref ops : List Op) {st' : Arm64StepState} {ops1 ops2 : List Op}
    (h : findPrefixSplitAux chk revPref ops = some (st', ops1, ops2)) :
    chk ops1 = some st' ∧ revPref.reverse ++ ops = ops1 ++ ops2 := by
  induction ops generalizing revPref with
  | nil =>
      simp only [findPrefixSplitAux] at h
      split at h
      · rename_i st1 h1
        cases h; exact ⟨h1, by simp⟩
      · cases h
  | cons o rest ih =>
      simp only [findPrefixSplitAux] at h
      split at h
      · rename_i st1 h1
        cases h; exact ⟨h1, rfl⟩
      · obtain ⟨h1, h2⟩ := ih (o :: revPref) h
        exact ⟨h1, by simpa [List.append_assoc] using h2⟩

private theorem findPrefixSplit_sound (chk : List Op → Option Arm64StepState)
    (ops : List Op) {st' : Arm64StepState} {ops1 ops2 : List Op}
    (h : findPrefixSplit chk ops = some (st', ops1, ops2)) :
    chk ops1 = some st' ∧ ops = ops1 ++ ops2 := by
  simpa using findPrefixSplitAux_sound chk [] ops h

private def checkStraightLdrInsn (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match insn with
  | .ldr _ _ _ _ _ => checkArm64MemInsn .erased cc 0#64 insn st ops
  | _ => none

private theorem checkStraightLdrInsn_sound (ctx : SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (h : checkStraightLdrInsn cc insn st ops = some st') :
    Arm64InsnSimOk .erased ctx cc pc (pc + 4#64) insn st st' ops := by
  cases insn with
  | ldr w sz sign rt addr =>
      exact checkArm64MemInsn_sound .erased ctx cc pc (.ldr w sz sign rt addr) st st' ops h
  | _ => simp [checkStraightLdrInsn] at h

private def isSvc0Insn : _root_.Arm64.Instr → Bool
  | .system false 0#16 => true
  | _ => false

private def memWEq : MemW → MemW → Bool
  | .w8, .w8 | .w16, .w16 | .w32, .w32 | .w64, .w64 | .w128, .w128 => true
  | _, _ => false

private theorem memWEq_eq {a b : MemW} (h : memWEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private def savedLocStateEq : SavedLocState → SavedLocState → Bool
  | .inReg, .inReg => true
  | .spilled o1 w1, .spilled o2 w2 => (o1 == o2) && memWEq w1 w2
  | _, _ => false

private theorem savedLocStateEq_eq {a b : SavedLocState} (h : savedLocStateEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [savedLocStateEq, Bool.and_eq_true, beq_iff_eq] at h
  · rfl
  · cases h
  · cases h
  · rcases h with ⟨rfl, hw⟩; rw [memWEq_eq hw]

private theorem arm64LocEq_eq {a b : Arm64Loc} (h : arm64LocEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [arm64LocEq, arm64LocIdx] at h <;>
    first | rfl | omega | (congr 1; apply Fin.ext; omega)

private def locMapEq : LocMap Arm64Loc → LocMap Arm64Loc → Bool
  | [], [] => true
  | (l1, v1) :: r1, (l2, v2) :: r2 => arm64LocEq l1 l2 && (v1 == v2) && locMapEq r1 r2
  | _, _ => false

private theorem locMapEq_eq {a b : LocMap Arm64Loc} (h : locMapEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases h
  | cons p1 r1 ih =>
      cases b with
      | nil => cases h
      | cons p2 r2 =>
          rcases p1 with ⟨l1, v1⟩; rcases p2 with ⟨l2, v2⟩
          simp only [locMapEq, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨hl, rfl⟩, hr⟩
          rw [arm64LocEq_eq hl, ih hr]

private def savedMapEq : PreservedMap Arm64Loc → PreservedMap Arm64Loc → Bool
  | [], [] => true
  | (l1, s1) :: r1, (l2, s2) :: r2 => arm64LocEq l1 l2 && savedLocStateEq s1 s2 && savedMapEq r1 r2
  | _, _ => false

private theorem savedMapEq_eq {a b : PreservedMap Arm64Loc} (h : savedMapEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases h
  | cons p1 r1 ih =>
      cases b with
      | nil => cases h
      | cons p2 r2 =>
          rcases p1 with ⟨l1, s1⟩; rcases p2 with ⟨l2, s2⟩
          simp only [savedMapEq, Bool.and_eq_true] at h
          rcases h with ⟨⟨hl, hs⟩, hr⟩
          rw [arm64LocEq_eq hl, savedLocStateEq_eq hs, ih hr]

private def arm64StepStateEq (a b : Arm64StepState) : Bool :=
  locMapEq a.locMap b.locMap && (a.spOffset == b.spOffset) &&
    savedMapEq a.savedMap b.savedMap && savedLocStateEq a.retState b.retState &&
    a.spills.isEmpty && b.spills.isEmpty

private theorem arm64StepStateEq_eq {a b : Arm64StepState} (h : arm64StepStateEq a b = true) :
    a = b := by
  cases a; cases b
  simp only [arm64StepStateEq, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨h1, rfl⟩, h3⟩, h4⟩, rfl⟩, rfl⟩
  rw [locMapEq_eq h1, savedMapEq_eq h3, savedLocStateEq_eq h4]

/-- Decidable straight-line V4 segment checker across ALU, scalar `LDR`, `checkArm64MemExtInsn`,
    prologue/epilogue callee-saved spills/reloads, and interleaved MuslRust GOT accesses. -/
private def checkStraightSeg (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (localBaseOff? : Option Int)
    (endOff : Nat) (stEnd : Arm64StepState) (freeSlotsEnd : List Int) :
    Nat → Nat → Arm64StepState → List Int → List Op → Bool
  | 0, curOff, st, freeSlots, remOps =>
      (curOff == endOff) && arm64StepStateEq st stEnd && (freeSlots == freeSlotsEnd) && remOps.isEmpty
  | k + 1, curOff, st, freeSlots, remOps =>
      if curOff % 4 != 0 || curOff + 4 > atom.bytes.length then false
      else
        match relocSiteAt atom.relocs curOff with
        | some _ =>
            if !freeSlots.isEmpty then false
            else
              match checkMuslAtomSingleAdrpGot atom cc hints curOff st remOps with
              | some (st', opsRest) =>
                  checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                    k (curOff + 4) st' freeSlots opsRest
              | none =>
                  match checkMuslAtomSingleGotLdr atom cc hints curOff st remOps with
                  | some (st', opsRest) =>
                      checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                        k (curOff + 4) st' freeSlots opsRest
                  | none => false
        | none =>
            match _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => false
            | some insn =>
                if isSvc0Insn insn then false
                else
                  match checkArm64PrologueStpSpill cc insn st with
                  | some (eaOff, st') =>
                      if st.spOffset % 16 != 0 then false
                      else
                        match removeSlot? eaOff freeSlots with
                        | none => false
                        | some fs1 =>
                            match removeSlot? (eaOff + 8) fs1 with
                            | none => false
                            | some fs2 =>
                                checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                                  k (curOff + 4) st' fs2 remOps
                  | none =>
                      match checkArm64PrologueStrSpill cc insn st with
                      | some (eaOff, st') =>
                          if st.spOffset % 16 != 0 then false
                          else
                            match removeSlot? eaOff freeSlots with
                            | none => false
                            | some fs1 =>
                                checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                                  k (curOff + 4) st' fs1 remOps
                      | none =>
                          match checkArm64EpilogueLdpReload cc insn st with
                          | some (eaOff, st') =>
                              if st.spOffset % 16 != 0 then false
                              else
                                checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                                  k (curOff + 4) st' (eaOff :: (eaOff + 8) :: freeSlots) remOps
                          | none =>
                              match checkArm64EpilogueLdrReload cc insn st with
                              | some (eaOff, st') =>
                                  if st.spOffset % 16 != 0 then false
                                  else
                                    checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                                      k (curOff + 4) st' (eaOff :: freeSlots) remOps
                              | none =>
                                  match findPrefixSplit (checkArm64AluInsn .erased cc insn st) remOps with
                                  | some (st', _, opsRest) =>
                                      checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                                        k (curOff + 4) st' freeSlots opsRest
                                  | none =>
                                      match findPrefixSplit (checkStraightLdrInsn cc insn st) remOps with
                                      | some (st', _, opsRest) =>
                                          checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                                            k (curOff + 4) st' freeSlots opsRest
                                      | none =>
                                          match findPrefixSplit (checkArm64MemExtInsn cc localBaseOff? insn st) remOps with
                                          | some (st', _, opsRest) =>
                                              checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
                                                k (curOff + 4) st' freeSlots opsRest
                                          | none => false

private theorem l1StepRel_sp_eq {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {lm : LocMap Arm64Loc} {sm : PreservedMap Arm64Loc}
    {rs : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} :
    L1StepRel arm64L0Machine .erased cfg cc fs lm sm rs env tr s ⊢
      ⌜s.sp = fs.entrySp + intToBv64 fs.spOffset⌝ ∗
        L1StepRel arm64L0Machine .erased cfg cc fs lm sm rs env tr s := by
  unfold L1StepRel
  refine pure_sepConj_elim_left fun h => ?_
  refine pure_sepConj_intro_left ?_ (pure_sepConj_intro_left h (Entails.refl _))
  exact h.2.1

private theorem step_with_ops_chain
    {ctx : SepProp} {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {freeSlots : List Int} {ops1 ops2 : List Op} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hMode : ctx ⊢ arm64ModeCtx .erased)
    (hCode : ctx ⊢ arm64DecodedAt pc insn)
    (hStep :
      (l1Ctx arm64L0Machine .erased ctx ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops1 env
          (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k)) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctx ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        freeSlotsRes fs.entrySp freeSlots ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k) ⊢
      arm64L0Machine.wpAtEff onExit nextPc cont) :
    (l1Ctx arm64L0Machine .erased ctx ∗
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes fs.entrySp freeSlots ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit (ops1 ++ ops2) env k) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  have hApp := wpOps_append arm64V4Arch .erased envCtx cfg fs.ab onExit ops1 ops2 env k
  change (l1Ctx arm64L0Machine .erased ctx ∗
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes fs.entrySp freeSlots ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit (ops1 ++ ops2) env k) ⊢ _
  rw [hApp]
  let F := l1Ctx arm64L0Machine .erased ctx ∗ freeSlotsRes fs.entrySp freeSlots
  have hDup : l1Ctx arm64L0Machine .erased ctx ⊢
      l1Ctx arm64L0Machine .erased ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      l1Ctx arm64L0Machine .erased ctx := by
    refine Entails.trans (l1Ctx_dup_local ctx) (sepConj_mono (Entails.refl _) ?_)
    exact Entails.trans (l1Ctx_dup_extract_local hMode)
      (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode)) (by sep_perm))
  have hFramed := L0Machine.wpAtEffAt_frame arm64L0Machine F hStep
  refine Entails.trans ?_ (L0Machine.wpAtEffAt_bind arm64L0Machine hFramed ?_)
  · refine Entails.trans (sepConj_mono_left _ hDup) ?_
    dsimp only [F]
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ (_ ∗ _))
    sep_perm
  · refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun s' => ?_)
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun env' => ?_)
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun tr' => ?_)
    refine Entails.trans ?_ (hCont s' env' tr')
    dsimp only [F]; sep_perm

private theorem checkStraightSeg_sound
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints} {localBaseOff? : Option Int}
    {endOff : Nat} {stEnd : Arm64StepState} {freeSlotsEnd : List Int}
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hEntrySpAl : fs.entrySp.toNat % 16 = 0)
    (hAb : ∀ baseOff, localBaseOff? = some baseOff → fs.ab 0 = fs.entrySp + intToBv64 baseOff)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op)
    (hChk : checkStraightSeg atom cc hints localBaseOff? endOff stEnd freeSlotsEnd
      n curOff st freeSlots remOps = true)
    (hDone : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset stEnd.spOffset) stEnd.locMap stEnd.savedMap stEnd.retState env' tr' s' ∗
        freeSlotsRes fs.entrySp freeSlotsEnd ∗
        k env') ⊢
      arm64L0Machine.wpAtEff (fun out _ => onExit out)
        (pl.atomAddr atom.id + BitVec.ofNat 64 endOff) cont) :
    ∀ (s : _root_.Arm64.State) (env : List Val) (tr : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
        freeSlotsRes fs.entrySp freeSlots ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) remOps env k) ⊢
      arm64L0Machine.wpAtEff (fun out _ => onExit out)
        (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) cont := by
  let ctxEff : SepProp := effErased ∗ ctx
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  induction n generalizing curOff st freeSlots remOps with
  | zero =>
      intro s env tr
      simp only [checkStraightSeg, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hChk
      rcases hChk with ⟨⟨⟨rfl, hStEq⟩, rfl⟩, rfl⟩
      have hSt := arm64StepStateEq_eq hStEq
      subst hSt
      simpa only [wpOps] using hDone s env tr
  | succ m ih =>
      intro s env tr
      have hNextPc : (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) + 4#64 =
          pl.atomAddr atom.id + BitVec.ofNat 64 (curOff + 4) := by
        rw [BitVec.add_assoc]; congr 1
        change BitVec.ofNat 64 curOff + BitVec.ofNat 64 4 = BitVec.ofNat 64 (curOff + 4)
        rw [← BitVec.ofNat_add]
      unfold checkStraightSeg at hChk
      split at hChk
      · cases hChk
      · rename_i hBounds
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hBounds
        have hOffAl : curOff % 4 = 0 := by omega
        have hOffBnd : curOff + 4 ≤ atom.bytes.length := by omega
        cases hRel : relocSiteAt atom.relocs curOff with
        | some r =>
            rw [hRel] at hChk; dsimp only at hChk
            cases hEmpty : freeSlots.isEmpty with
            | false => simp [hEmpty] at hChk
            | true =>
                have hFsNil : freeSlots = [] := List.isEmpty_iff.mp hEmpty
                subst hFsNil
                simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
                cases hAG : checkMuslAtomSingleAdrpGot atom cc hints curOff st remOps with
                | some p =>
                    rcases p with ⟨st', opsRest⟩
                    rw [hAG] at hChk; dsimp only at hChk
                    have hIH := ih (curOff + 4) st' [] opsRest hChk
                    have hStep := checkMuslAtomSingleAdrpGot_step (pl := pl) (ctx := ctx) (cc := cc)
                      (hints := hints) (off := curOff) (onExit := onExit) (envCtx := envCtx) (tp := tp)
                      (fs := fs) (env := env) (tr := tr) (s := s) (k := k) (cont := cont)
                      hAlignAtom hCode hGotRefs hAG (fun s' env' => by
                        rw [hNextPc]
                        refine Entails.trans ?_ (hIH s' env' tr)
                        dsimp only [freeSlotsRes]; sep_perm)
                    refine Entails.trans ?_ hStep
                    dsimp only [freeSlotsRes]; sep_perm
                | none =>
                    rw [hAG] at hChk; dsimp only at hChk
                    cases hGL : checkMuslAtomSingleGotLdr atom cc hints curOff st remOps with
                    | some p =>
                        rcases p with ⟨st', opsRest⟩
                        rw [hGL] at hChk; dsimp only at hChk
                        have hIH := ih (curOff + 4) st' [] opsRest hChk
                        have hStep := checkMuslAtomSingleGotLdr_step (pl := pl) (ctx := ctx) (cc := cc)
                          (hints := hints) (off := curOff) (onExit := onExit) (envCtx := envCtx) (tp := tp)
                          (fs := fs) (env := env) (tr := tr) (s := s) (k := k) (cont := cont)
                          hAlignAtom hCode hGotRefs hGL (fun s' env' => by
                            rw [hNextPc]
                            refine Entails.trans ?_ (hIH s' env' tr)
                            dsimp only [freeSlotsRes]; sep_perm)
                        refine Entails.trans ?_ hStep
                        dsimp only [freeSlotsRes]; sep_perm
                    | none => simp [hGL] at hChk
        | none =>
            rw [hRel] at hChk; dsimp only at hChk
            cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => simp [hDec] at hChk
            | some insn =>
                rw [hDec] at hChk; dsimp only at hChk
                cases hSvc : isSvc0Insn insn with
                | true => simp [hSvc] at hChk
                | false =>
                    simp only [hSvc, Bool.false_eq_true, ↓reduceIte] at hChk
                    have hNoSvc : insn = .system false 0#16 →
                        word32OfBytesLE atom.bytes curOff = AtomSep.svc0InstrWord := by
                      intro h; subst h; simp [isSvc0Insn] at hSvc
                    have hCodeEff : ctxEff ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn :=
                      Entails.trans (sepConj_elim_right _ _)
                        (Entails.trans hCode (codeAtomLoaded_decoded hOffAl hOffBnd hRel hAlignAtom hDec hNoSvc))
                    have hDup : l1Ctx arm64L0Machine .erased ctxEff ⊢
                        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗
                        arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn ∗
                        l1Ctx arm64L0Machine .erased ctxEff := by
                      refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono (Entails.refl _) ?_)
                      exact Entails.trans (l1Ctx_dup_extract_local hModeEff)
                        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCodeEff)) (by sep_perm))
                    -- Helper: pull `s.sp = fs.entrySp + intToBv64 st.spOffset` from `L1StepRel`
                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ l1StepRel_sp_eq)) ?_
                    refine Entails.trans (by sep_perm : _ ⊢
                      ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
                        (l1Ctx arm64L0Machine .erased ctxEff ∗
                          L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
                            (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                          freeSlotsRes fs.entrySp freeSlots ∗
                          wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                            (fun out _ => onExit out) remOps env k))
                      (pure_sepConj_elim_left fun hSpEq => ?_)
                    cases hStp : checkArm64PrologueStpSpill cc insn st with
                    | some p =>
                        rcases p with ⟨eaOff, st'⟩
                        rw [hStp] at hChk; dsimp only at hChk
                        split at hChk
                        · cases hChk
                        · rename_i hOffMod
                          have hOffAl16 : st.spOffset % 16 = 0 := by simpa using hOffMod
                          have hSpAl := sp_aligned_of_offset hEntrySpAl hOffAl16 hSpEq
                          cases hRem1 : removeSlot? eaOff freeSlots with
                          | none => simp [hRem1] at hChk
                          | some fs1 =>
                              rw [hRem1] at hChk; dsimp only at hChk
                              cases hRem2 : removeSlot? (eaOff + 8) fs1 with
                              | none => simp [hRem2] at hChk
                              | some fs2 =>
                                  rw [hRem2] at hChk; dsimp only at hChk
                                  have hIH := ih (curOff + 4) st' fs2 remOps hChk
                                  have hStep := checkArm64PrologueStpSpill_sound .erased ctxEff
                                    { tlsBase := tp } cc (fun out _ => onExit out)
                                    (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn st st' eaOff
                                    fs env tr s hStp hSpAl
                                  let F := l1Ctx arm64L0Machine .erased ctxEff ∗
                                    freeSlotsRes fs.entrySp fs2 ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) remOps env k
                                  have hFramed := L0Machine.wpAtEffAt_frame arm64L0Machine F hStep
                                  refine Entails.trans ?_ (L0Machine.wpAtEffAt_bind arm64L0Machine hFramed ?_)
                                  · refine Entails.trans (sepConj_mono hDup (sepConj_mono (Entails.refl _)
                                      (sepConj_mono (Entails.trans (freeSlotsRes_removeSlot hRem1)
                                        (sepConj_mono_right _ (freeSlotsRes_removeSlot hRem2)))
                                        (Entails.refl _)))) ?_
                                    dsimp only [F]
                                    change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _ ∗ _ ∗ _) ∗ _)
                                    sep_perm
                                  · rw [hNextPc]
                                    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                      (sepExists_elim fun s' => ?_)
                                    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                      (sepExists_elim fun tr' => ?_)
                                    refine Entails.trans ?_ (hIH s' env tr')
                                    dsimp only [F]; sep_perm
                    | none =>
                        rw [hStp] at hChk; dsimp only at hChk
                        cases hStr : checkArm64PrologueStrSpill cc insn st with
                        | some p =>
                            rcases p with ⟨eaOff, st'⟩
                            rw [hStr] at hChk; dsimp only at hChk
                            split at hChk
                            · cases hChk
                            · rename_i hOffMod
                              have hOffAl16 : st.spOffset % 16 = 0 := by simpa using hOffMod
                              have hSpAl := sp_aligned_of_offset hEntrySpAl hOffAl16 hSpEq
                              cases hRem1 : removeSlot? eaOff freeSlots with
                              | none => simp [hRem1] at hChk
                              | some fs1 =>
                                  rw [hRem1] at hChk; dsimp only at hChk
                                  have hIH := ih (curOff + 4) st' fs1 remOps hChk
                                  have hStep := checkArm64PrologueStrSpill_sound .erased ctxEff
                                    { tlsBase := tp } cc (fun out _ => onExit out)
                                    (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn st st' eaOff
                                    fs env tr s hStr hSpAl
                                  let F := l1Ctx arm64L0Machine .erased ctxEff ∗
                                    freeSlotsRes fs.entrySp fs1 ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) remOps env k
                                  have hFramed := L0Machine.wpAtEffAt_frame arm64L0Machine F hStep
                                  refine Entails.trans ?_ (L0Machine.wpAtEffAt_bind arm64L0Machine hFramed ?_)
                                  · refine Entails.trans (sepConj_mono hDup (sepConj_mono (Entails.refl _)
                                      (sepConj_mono (freeSlotsRes_removeSlot hRem1) (Entails.refl _)))) ?_
                                    dsimp only [F]
                                    change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _ ∗ _) ∗ _)
                                    sep_perm
                                  · rw [hNextPc]
                                    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                      (sepExists_elim fun s' => ?_)
                                    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                      (sepExists_elim fun tr' => ?_)
                                    refine Entails.trans ?_ (hIH s' env tr')
                                    dsimp only [F]; sep_perm
                        | none =>
                            rw [hStr] at hChk; dsimp only at hChk
                            cases hLdp : checkArm64EpilogueLdpReload cc insn st with
                            | some p =>
                                rcases p with ⟨eaOff, st'⟩
                                rw [hLdp] at hChk; dsimp only at hChk
                                split at hChk
                                · cases hChk
                                · rename_i hOffMod
                                  have hOffAl16 : st.spOffset % 16 = 0 := by simpa using hOffMod
                                  have hSpAl := sp_aligned_of_offset hEntrySpAl hOffAl16 hSpEq
                                  have hIH := ih (curOff + 4) st' (eaOff :: (eaOff + 8) :: freeSlots) remOps hChk
                                  have hStep := checkArm64EpilogueLdpReload_sound .erased ctxEff
                                    { tlsBase := tp } cc (fun out _ => onExit out)
                                    (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn st st' eaOff
                                    fs env tr s hLdp hSpAl hSavedTy
                                  let F := l1Ctx arm64L0Machine .erased ctxEff ∗
                                    freeSlotsRes fs.entrySp freeSlots ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) remOps env k
                                  have hFramed := L0Machine.wpAtEffAt_frame arm64L0Machine F hStep
                                  refine Entails.trans ?_ (L0Machine.wpAtEffAt_bind arm64L0Machine hFramed ?_)
                                  · refine Entails.trans (sepConj_mono_left _ hDup) ?_
                                    dsimp only [F]
                                    change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _) ∗ _)
                                    sep_perm
                                  · rw [hNextPc]
                                    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                      (sepExists_elim fun s' => ?_)
                                    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                      (sepExists_elim fun tr' => ?_)
                                    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                      (sepExists_elim fun bs1 => ?_)
                                    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                      (sepExists_elim fun bs2 => ?_)
                                    refine Entails.trans (by sep_perm : _ ⊢
                                      ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗ _)
                                      (pure_sepConj_elim_left fun ⟨hl1, hl2⟩ => ?_)
                                    refine Entails.trans ?_ (hIH s' env tr')
                                    dsimp only [F, freeSlotsRes]
                                    refine Entails.trans (by sep_perm : _ ⊢
                                      l1Ctx arm64L0Machine .erased ctxEff ∗
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                        (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                      (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                        ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ∗
                                        freeSlotsRes fs.entrySp freeSlots) ∗
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) remOps env k) ?_
                                    exact sepConj_mono_right _ (sepConj_mono_right _
                                      (sepConj_mono_left _ (sepConj_mono (ptsTo_to_wpWritable hl1)
                                        (sepConj_mono (ptsTo_to_wpWritable hl2) (Entails.refl _)))))
                            | none =>
                                rw [hLdp] at hChk; dsimp only at hChk
                                cases hLdrR : checkArm64EpilogueLdrReload cc insn st with
                                | some p =>
                                    rcases p with ⟨eaOff, st'⟩
                                    rw [hLdrR] at hChk; dsimp only at hChk
                                    split at hChk
                                    · cases hChk
                                    · rename_i hOffMod
                                      have hOffAl16 : st.spOffset % 16 = 0 := by simpa using hOffMod
                                      have hSpAl := sp_aligned_of_offset hEntrySpAl hOffAl16 hSpEq
                                      have hIH := ih (curOff + 4) st' (eaOff :: freeSlots) remOps hChk
                                      have hStep := checkArm64EpilogueLdrReload_sound .erased ctxEff
                                        { tlsBase := tp } cc (fun out _ => onExit out)
                                        (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn st st' eaOff
                                        fs env tr s hLdrR hSpAl hSavedTy
                                      let F := l1Ctx arm64L0Machine .erased ctxEff ∗
                                        freeSlotsRes fs.entrySp freeSlots ∗
                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) remOps env k
                                      have hFramed := L0Machine.wpAtEffAt_frame arm64L0Machine F hStep
                                      refine Entails.trans ?_ (L0Machine.wpAtEffAt_bind arm64L0Machine hFramed ?_)
                                      · refine Entails.trans (sepConj_mono_left _ hDup) ?_
                                        dsimp only [F]
                                        change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _) ∗ _)
                                        sep_perm
                                      · rw [hNextPc]
                                        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                          (sepExists_elim fun s' => ?_)
                                        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                          (sepExists_elim fun tr' => ?_)
                                        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
                                          (sepExists_elim fun bs1 => ?_)
                                        refine Entails.trans (by sep_perm : _ ⊢
                                          ⌜bs1.length = 8⌝ ∗ _)
                                          (pure_sepConj_elim_left fun hl1 => ?_)
                                        refine Entails.trans ?_ (hIH s' env tr')
                                        dsimp only [F, freeSlotsRes]
                                        refine Entails.trans (by sep_perm : _ ⊢
                                          l1Ctx arm64L0Machine .erased ctxEff ∗
                                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                            (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                          (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                            freeSlotsRes fs.entrySp freeSlots) ∗
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) remOps env k) ?_
                                        exact sepConj_mono_right _ (sepConj_mono_right _
                                          (sepConj_mono_left _ (sepConj_mono (ptsTo_to_wpWritable hl1)
                                            (Entails.refl _))))
                                | none =>
                                    rw [hLdrR] at hChk; dsimp only at hChk
                                    cases hAlu : findPrefixSplit (checkArm64AluInsn .erased cc insn st) remOps with
                                    | some p =>
                                        rcases p with ⟨st', ops1, opsRest⟩
                                        rw [hAlu] at hChk; dsimp only at hChk
                                        obtain ⟨hAluChk, rfl⟩ := findPrefixSplit_sound _ _ hAlu
                                        have hIH := ih (curOff + 4) st' freeSlots opsRest hChk
                                        have hStep := checkArm64AluInsn_sound .erased ctxEff cc
                                          (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn st st' ops1 hAluChk
                                          envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                          (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) opsRest env' k)
                                        rw [hNextPc] at hStep
                                        exact step_with_ops_chain hModeEff hCodeEff hStep hIH
                                    | none =>
                                        rw [hAlu] at hChk; dsimp only at hChk
                                        cases hLdr : findPrefixSplit (checkStraightLdrInsn cc insn st) remOps with
                                        | some p =>
                                            rcases p with ⟨st', ops1, opsRest⟩
                                            rw [hLdr] at hChk; dsimp only at hChk
                                            obtain ⟨hLdrChk, rfl⟩ := findPrefixSplit_sound _ _ hLdr
                                            have hIH := ih (curOff + 4) st' freeSlots opsRest hChk
                                            have hStep := checkStraightLdrInsn_sound ctxEff cc
                                              (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn st st' ops1 hLdrChk
                                              envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                              (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                (fun out _ => onExit out) opsRest env' k)
                                            rw [hNextPc] at hStep
                                            exact step_with_ops_chain hModeEff hCodeEff hStep hIH
                                        | none =>
                                            rw [hLdr] at hChk; dsimp only at hChk
                                            cases hExt : findPrefixSplit (checkArm64MemExtInsn cc localBaseOff? insn st) remOps with
                                            | some p =>
                                                rcases p with ⟨st', ops1, opsRest⟩
                                                rw [hExt] at hChk; dsimp only at hChk
                                                obtain ⟨hExtChk, rfl⟩ := findPrefixSplit_sound _ _ hExt
                                                have hIH := ih (curOff + 4) st' freeSlots opsRest hChk
                                                have hStep := checkArm64MemExtInsn_sound .erased ctxEff cc localBaseOff?
                                                  (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn st st' ops1 hExtChk
                                                  envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                                  (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                    (fun out _ => onExit out) opsRest env' k)
                                                  (fun baseOff hb => ⟨hAb baseOff hb, hEntrySpAl⟩)
                                                rw [hNextPc] at hStep
                                                exact step_with_ops_chain hModeEff hCodeEff hStep hIH
                                            | none => simp [hExt] at hChk

/-! ## 2. Exported Whole-Atom Cert 1 + Cert 2 Lowering -/

public section

/-- Whole-atom Cert 1 + Cert 2 V4 lowering for `start_cAtom` (`_start_c`). -/
theorem startC_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded start_cAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded start_cAtom pl)
    (hGotFini : envCtx.symAddr 10 = pl.targetBase (.sym "_fini" true) ∧
      envCtx.symAddr 11 = Arm64.Obj.pageOf (pl.gotSlot (.sym "_fini" true)) ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "_fini" true)))
    (hGotInit : envCtx.symAddr 12 = pl.targetBase (.sym "_init" true) ∧
      envCtx.symAddr 13 = Arm64.Obj.pageOf (pl.gotSlot (.sym "_init" true)) ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "_init" true)))
    (hGotMain : envCtx.symAddr 14 = pl.targetBase (.sym "main" false) ∧
      envCtx.symAddr 15 = Arm64.Obj.pageOf (pl.gotSlot (.sym "main" false)) ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "main" false)))
    (hCallLsm : ∀ spec, envCtx.calls 1 11 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_start_main")
        (V4CallSpec.toCallSpec (CallSig.c 6 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr start_cAtom.id) ctx envCtx cc1_1 0 .sysv
      startC_l2 := by
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit start_cAtom pl ctx muslCcTable
    cc1_1 startC_hints startC_l1 envCtx rfl (fun _ h => h) hCode hVen startC_cert1
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [startC_hints, List.mem_singleton] at hMem
      subst hMem
      simp only [muslCcTable] at hCc; cases hCc
      simp only [callConvToCallSig?_cc6_1] at hSig; cases hSig
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallLsm spec hCall⟩)
    (hGotRefs := fun desc hMem => by
      simp only [startC_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · exact hGotFini
      · exact hGotInit
      · exact hGotMain)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      startC_l2 startC_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      startC_l1 startC_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h)
      startC_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := startC_l1) rfl (Entails.refl _) hRef hLower1

/-- Whole-atom Cert 1 + Cert 2 V4 lowering for `libc_start_main_stage2Atom`. -/
theorem libcStartMainStage2_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded libc_start_main_stage2Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded libc_start_main_stage2Atom pl)
    (hNdefInit : pl.undefWeak "__libc_start_init" = false)
    (hCallInit : ∀ spec, envCtx.calls 1 0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_start_init")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hCallExit : ∀ spec, envCtx.calls 2 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "exit")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 0 .sysv) spec))
    (hCallMain : ∀ fnPtr spec, envCtx.callsInd fnPtr 7 spec →
      ctx ⊢ FnSpecAt onExit fnPtr
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr libc_start_main_stage2Atom.id) ctx envCtx
      cc3_0 48 .sysv libcStartMainStage2_l2 := by
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit libc_start_main_stage2Atom pl ctx
    muslCcTable cc3_0 libcStartMainStage2_hints libcStartMainStage2_l1 envCtx rfl (fun _ h => h)
    hCode hVen libcStartMainStage2_cert1
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [libcStartMainStage2_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simp only [muslCcTable] at hCc; cases hCc
        simp only [callConvToCallSig?_cc0_0] at hSig; cases hSig
        exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hNdefInit,
          by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallInit spec hCall⟩
      · simp only [muslCcTable] at hCc; cases hCc
        simp only [callConvToCallSig?_cc1_0] at hSig; cases hSig
        exact ⟨rfl,
          by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallExit spec hCall⟩)
    (hIndCalls := fun desc calleeCc sig fnPtr spec hMem hCc hSig hCall => by
      simp only [libcStartMainStage2_hints, List.mem_singleton] at hMem
      subst hMem
      simp only [muslCcTable] at hCc; cases hCc
      simp only [callConvToCallSig?_cc3_1] at hSig; cases hSig
      exact hCallMain fnPtr spec hCall)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      libcStartMainStage2_l2 libcStartMainStage2_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      libcStartMainStage2_l1 libcStartMainStage2_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h)
      libcStartMainStage2_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := libcStartMainStage2_l1) rfl (Entails.refl _)
    hRef hLower1

/-- Whole-atom Cert 1 + Cert 2 V4 lowering for `libc_start_mainAtom` (`__libc_start_main`). -/
theorem libcStartMain_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded libc_start_mainAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded libc_start_mainAtom pl)
    (hStage2Addr : envCtx.symAddr 10 = pl.atomAddr libc_start_main_stage2Atom.id)
    (hCallInitLibc : ∀ spec, envCtx.calls 1 4 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__init_libc")
        (V4CallSpec.toCallSpec (CallSig.c 2 0 0 .sysv) spec))
    (hCallStage2 : ∀ fnPtr spec, envCtx.callsInd fnPtr 7 spec →
      ctx ⊢ FnSpecAt onExit fnPtr
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr libc_start_mainAtom.id) ctx envCtx
      cc6_1 48 .sysv libcStartMain_l2 := by
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit libc_start_mainAtom pl ctx
    muslCcTable cc6_1 libcStartMain_hints libcStartMain_l1 envCtx rfl (fun _ h => h)
    hCode hVen libcStartMain_cert1
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [libcStartMain_hints, List.mem_singleton] at hMem
      subst hMem
      simp only [muslCcTable] at hCc; cases hCc
      simp only [callConvToCallSig?_cc2_0] at hSig; cases hSig
      exact ⟨rfl,
        by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallInitLibc spec hCall⟩)
    (hDataRefs := fun desc hMem => by
      simp only [libcStartMain_hints, List.mem_singleton] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libc_start_main_stage2Atom,
        libc_start_main_stage2AtomId] using hStage2Addr)
    (hIndCalls := fun desc calleeCc sig fnPtr spec hMem hCc hSig hCall => by
      simp only [libcStartMain_hints, List.mem_singleton] at hMem
      subst hMem
      simp only [muslCcTable] at hCc; cases hCc
      simp only [callConvToCallSig?_cc3_1] at hSig; cases hSig
      exact hCallStage2 fnPtr spec hCall)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      libcStartMain_l2 libcStartMain_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      libcStartMain_l1 libcStartMain_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h)
      libcStartMain_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := libcStartMain_l1) rfl (Entails.refl _)
    hRef hLower1

end -- public section

/-! ## 3. V4 Split-Stage Segment Lowering Lemmas for Polymorphic CRT Hooks -/

private theorem mk_pres_inReg (fs : FrameState Arm64Loc) (s0 : _root_.Arm64.State)
    (hSaved : fs.savedPreserved = fun l => Arm64Loc.readLoc s0 l) :
    emp ⊢ PreservedMap.interp arm64L0Machine fs startupSavedInReg s0 := by
  simp only [startupSavedInReg, PreservedMap.interp, PreservedMap.entryRes, hSaved]
  change emp ⊢ _
  repeat' (refine Entails.trans (by sep_perm : emp ⊢ emp ∗ emp) (sepConj_mono (pure_intro rfl) ?_))
  exact Entails.refl emp

private theorem mk_l1Ctx_eff (ctx : SepProp) [SepPersistent ctx] :
    (effErased ∗ ctx) ⊢ l1Ctx arm64L0Machine .erased (effErased ∗ ctx) := by
  unfold l1Ctx
  refine Entails.trans (by sep_perm : (effErased ∗ ctx) ⊢ (effErased ∗ ctx) ∗ emp) ?_
  exact sepConj_mono (SepPersistent.persistent (P := effErased ∗ ctx)) (Entails.refl emp)

private theorem mk_initial_state (rb : MachineRegs) (tp : BitVec 64) :
    ∃ s0 : _root_.Arm64.State,
      MachineRegs.ofState s0 = rb ∧ s0.tpidrEl0 = tp ∧ s0.sp = rb.sp := by
  let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  exact ⟨s0, arm64ApplyRegs_ofState rb _, arm64ApplyRegs_tpidr rb _, by
    have h := arm64ApplyRegs_ofState rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
    exact congrArg MachineRegs.sp h⟩

private theorem l1StepRel_unpack_local {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {lm : LocMap Arm64Loc} {sm : PreservedMap Arm64Loc}
    {rs : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} :
    L1StepRel arm64L0Machine .erased cfg cc fs lm sm rs env tr s =
      (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s ∧
        s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
       (regsOwn (MachineRegs.ofState s) ∗ tpidrOwn .discarded s.tpidrEl0) ∗
       arm64L0Machine.leakRes .erased tr ∗
       PreservedMap.interp arm64L0Machine fs sm s ∗
       retAddrRes arm64L0Machine cc fs rs s) := rfl

private theorem envMatch_read_x {lm : LocMap Arm64Loc} {env : List Val} {s : _root_.Arm64.State}
    {i : Fin 31} {idx : Nat} {v : BitVec 64}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s)
    (hLk : @LocMap.lookup Arm64Loc arm64LocDecEq lm (.x i) = some idx)
    (hEnv : envGet env idx = .int .w64 v) :
    s.regs.read (BitVec.ofNat 5 i.val) = v := by
  have h := hMatch (.x i) idx hLk
  rw [hEnv] at h
  cases h
  rfl

private theorem savedTy_of_state (s0 : _root_.Arm64.State) :
    ∀ l : Arm64Loc, (Arm64Loc.readLoc s0 l).ty = l.ty := by
  intro l
  cases l <;> rfl

private theorem ptsToUninit_48_split (sp : BitVec 64) :
    ptsToUninit (sp - 48#64) 48 ⊢
      freeSlotsRes sp [-48, -40, -32, -24, -16, -8] := by
  have h1 := ptsToUninit_split (sp - 48#64) 8 40 (by omega)
  have h2 := ptsToUninit_split (sp - 48#64 + 8#64) 8 32 (by omega)
  have h3 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64) 8 24 (by omega)
  have h4 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64 + 8#64) 8 16 (by omega)
  have h5 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by omega)
  rw [h1, h2, h3, h4, h5]
  have ha0 : sp - 48#64 = sp + intToBv64 (-48) := by unfold intToBv64; bv_omega
  have ha1 : sp - 48#64 + 8#64 = sp + intToBv64 (-40) := by unfold intToBv64; bv_omega
  have ha2 : sp - 48#64 + 8#64 + 8#64 = sp + intToBv64 (-32) := by unfold intToBv64; bv_omega
  have ha3 : sp - 48#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-24) := by unfold intToBv64; bv_omega
  have ha4 : sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-16) := by unfold intToBv64; bv_omega
  have ha5 : sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-8) := by unfold intToBv64; bv_omega
  rw [ha5, ha4, ha3, ha2, ha1, ha0]
  dsimp only [freeSlotsRes]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (sp + intToBv64 (-48)) 8 ∗
      ptsToUninit (sp + intToBv64 (-40)) 8 ∗
      ptsToUninit (sp + intToBv64 (-32)) 8 ∗
      ptsToUninit (sp + intToBv64 (-24)) 8 ∗
      ptsToUninit (sp + intToBv64 (-16)) 8 ∗
      ptsToUninit (sp + intToBv64 (-8)) 8 ∗ emp) ?_
  have hw (a : BitVec 64) : ptsToUninit a 8 ⊢ wpWritable arm64V4Arch.logic a 8 := by
    unfold wpWritable
    change ptsToUninit a 8 ⊢ ptsToUninit a 8 ∨ₛ _
    exact sepOr_intro_left _ _
  exact sepConj_mono (hw _) (sepConj_mono (hw _) (sepConj_mono (hw _)
    (sepConj_mono (hw _) (sepConj_mono (hw _) (sepConj_mono (hw _) (Entails.refl _))))))

private theorem ptsToUninit_48_split_pad8 (sp : BitVec 64) :
    ptsToUninit (sp - 48#64) 48 ⊢
      freeSlotsRes sp [-48, -40, -32, -24, -16] ∗ ptsToUninit (sp + intToBv64 (-8)) 8 := by
  have h1 := ptsToUninit_split (sp - 48#64) 8 40 (by omega)
  have h2 := ptsToUninit_split (sp - 48#64 + 8#64) 8 32 (by omega)
  have h3 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64) 8 24 (by omega)
  have h4 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64 + 8#64) 8 16 (by omega)
  have h5 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by omega)
  rw [h1, h2, h3, h4, h5]
  have ha0 : sp - 48#64 = sp + intToBv64 (-48) := by unfold intToBv64; bv_omega
  have ha1 : sp - 48#64 + 8#64 = sp + intToBv64 (-40) := by unfold intToBv64; bv_omega
  have ha2 : sp - 48#64 + 8#64 + 8#64 = sp + intToBv64 (-32) := by unfold intToBv64; bv_omega
  have ha3 : sp - 48#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-24) := by unfold intToBv64; bv_omega
  have ha4 : sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-16) := by unfold intToBv64; bv_omega
  have ha5 : sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-8) := by unfold intToBv64; bv_omega
  rw [ha5, ha4, ha3, ha2, ha1, ha0]
  dsimp only [freeSlotsRes]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (sp + intToBv64 (-48)) 8 ∗
        ptsToUninit (sp + intToBv64 (-40)) 8 ∗
        ptsToUninit (sp + intToBv64 (-32)) 8 ∗
        ptsToUninit (sp + intToBv64 (-24)) 8 ∗
        ptsToUninit (sp + intToBv64 (-16)) 8 ∗ emp) ∗
      ptsToUninit (sp + intToBv64 (-8)) 8) ?_
  have hw (a : BitVec 64) : ptsToUninit a 8 ⊢ wpWritable arm64V4Arch.logic a 8 := by
    unfold wpWritable
    change ptsToUninit a 8 ⊢ ptsToUninit a 8 ∨ₛ _
    exact sepOr_intro_left _ _
  exact sepConj_mono
    (sepConj_mono (hw _) (sepConj_mono (hw _) (sepConj_mono (hw _)
      (sepConj_mono (hw _) (sepConj_mono (hw _) (Entails.refl _))))))
    (Entails.refl _)

private theorem freeSlots_48_to_bupd_uninit (sp : BitVec 64) :
    (freeSlotsRes sp [-48, -40, -16, -32, -24] ∗ ptsToUninit (sp + intToBv64 (-8)) 8) ⊢
      |==> ptsToUninit (sp - 48#64) 48 := by
  dsimp only [freeSlotsRes]
  have h1 := ptsToUninit_split (sp - 48#64) 8 40 (by omega)
  have h2 := ptsToUninit_split (sp - 48#64 + 8#64) 8 32 (by omega)
  have h3 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64) 8 24 (by omega)
  have h4 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64 + 8#64) 8 16 (by omega)
  have h5 := ptsToUninit_split (sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by omega)
  have ha0 : sp - 48#64 = sp + intToBv64 (-48) := by unfold intToBv64; bv_omega
  have ha1 : sp - 48#64 + 8#64 = sp + intToBv64 (-40) := by unfold intToBv64; bv_omega
  have ha2 : sp - 48#64 + 8#64 + 8#64 = sp + intToBv64 (-32) := by unfold intToBv64; bv_omega
  have ha3 : sp - 48#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-24) := by unfold intToBv64; bv_omega
  have ha4 : sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-16) := by unfold intToBv64; bv_omega
  have ha5 : sp - 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-8) := by unfold intToBv64; bv_omega
  rw [h1, h2, h3, h4, h5, ha5, ha4, ha3, ha2, ha1, ha0]
  refine Entails.trans (by sep_perm : _ ⊢
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-48)) 8 ∗
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-40)) 8 ∗
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-32)) 8 ∗
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-24)) 8 ∗
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-16)) 8 ∗
      ptsToUninit (sp + intToBv64 (-8)) 8) ?_
  refine Entails.trans (sepConj_mono (wpWritable_to_bupd_uninit _ 8)
    (sepConj_mono (wpWritable_to_bupd_uninit _ 8)
      (sepConj_mono (wpWritable_to_bupd_uninit _ 8)
        (sepConj_mono (wpWritable_to_bupd_uninit _ 8)
          (sepConj_mono (wpWritable_to_bupd_uninit _ 8) (bupd_intro _)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (bupd_sepConj _ _)

private theorem bupd_elim_wpAtEff {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {P : SepProp} {cont : BitVec 64 → SepProp}
    (h : P ⊢ arm64L0Machine.wpAtEff onExit pc cont) :
    (|==> P) ⊢ arm64L0Machine.wpAtEff onExit pc cont :=
  Entails.trans (bupd_mono h) arm64L0Machine.wpAtEff_bupd

public section

/-- The 48-byte stack frame saved by `libc_start_mainAtom` (`x29, x30, x19, x20, x21` spilled at
    `-48..-16` plus the 8-byte uninitialized pad at `-8`). -/
@[expose] def lsmSavedFrame (sp0 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp0 + intToBv64 (-48)) .full (leBytes64 rb0.x29) ∗
  ptsTo (sp0 + intToBv64 (-40)) .full (leBytes64 rb0.x30) ∗
  ptsTo (sp0 + intToBv64 (-32)) .full (leBytes64 rb0.x19) ∗
  ptsTo (sp0 + intToBv64 (-24)) .full (leBytes64 rb0.x20) ∗
  ptsTo (sp0 + intToBv64 (-16)) .full (leBytes64 rb0.x21) ∗
  ptsToUninit (sp0 + intToBv64 (-8)) 8

instance instSepNoTpidrLsmSavedFrame (sp0 : BitVec 64) (rb0 : MachineRegs) :
    SepNoTpidr (lsmSavedFrame sp0 rb0) := by
  unfold lsmSavedFrame; infer_instance

end -- public section

-- Segment 1: `libc_start_main_stage2Atom` prologue (`+0x00..+0x24`, 9 insns)
private def stage2PrologueSt0 : Arm64StepState :=
  { locMap := [(.x 2, 0), (.x 1, 1), (.x 0, 2)], spOffset := 0,
    savedMap := startupSavedInReg, retState := .inReg, spills := [] }

private def stage2PrologueStEnd : Arm64StepState :=
  { locMap := [(.x 20, 0), (.x 19, 2), (.x 22, 6), (.x 21, 8),
               (.x 29, 15), (.x 2, 16), (.x 1, 17), (.x 0, 18)],
    spOffset := -48, savedMap := stage2SavedSpilled,
    retState := .spilled (-40) .w64, spills := [] }

private def stage2PrologueOps : List Op :=
  [.pure (.allocaAddr 0 0) [],
   .pure (.trunc .w64 .w32) [2],
   .pure (.sext .w32 .w64) [0],
   .pure (.const .w64 0x3#64) [],
   .pure (.bin .shl .w64) [1, 0],
   .pure (.bin .add .w64) [5, 0],
   .pure (.const .w64 0x0#64) [],
   .pure (.bin .or .w64) [0, 9],
   .pure (.const .w64 0x8#64) [],
   .pure (.bin .add .w64) [3, 0],
   .pure (.const .w32 0x0#32) [],
   .pure (.trunc .w64 .w32) [12],
   .pure (.bin .or .w32) [1, 0],
   .pure (.zext .w32 .w64) [0],
   .pure (.const .w64 0x0#64) [],
   .pure (.bin .or .w64) [0, 15]]

private theorem stage2Prologue_cert :
    checkStraightSeg libc_start_main_stage2Atom cc3_0 libcStartMainStage2_hints (some (-48))
      0x24 stage2PrologueStEnd [] 9 0 stage2PrologueSt0 [-48, -40, -32, -24, -16, -8]
      stage2PrologueOps = true := by
  decide +kernel

-- Segment 2: `libc_start_main_stage2Atom` prep-main (`+0x28..+0x34`, 3 insns)
private def stage2PrepSt0 : Arm64StepState :=
  { locMap := [(.x 19, 0), (.x 20, 1), (.x 21, 2), (.x 22, 3)],
    spOffset := 0, savedMap := [], retState := .inReg, spills := [] }

private def stage2PrepStEnd : Arm64StepState :=
  { locMap := [(.x 0, 0), (.x 1, 4), (.x 2, 6),
               (.x 19, 8), (.x 20, 9), (.x 21, 10), (.x 22, 11)],
    spOffset := 0, savedMap := [], retState := .inReg, spills := [] }

private def stage2PrepOps : List Op :=
  [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 4],
   .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 4],
   .pure (.const .w32 0#32) [], .pure (.trunc .w64 .w32) [5],
   .pure (.bin .or .w32) [1, 0], .pure (.zext .w32 .w64) [0]]

private theorem stage2Prep_cert :
    checkStraightSeg libc_start_main_stage2Atom cc0_0 libcStartMainStage2_hints none
      0x34 stage2PrepStEnd [] 3 0x28 stage2PrepSt0 [] stage2PrepOps = true := by
  decide +kernel

-- Segment 3: `libc_start_mainAtom` prologue (`+0x00..+0x28`, 10 insns)
private def lsmPrologueSt0 : Arm64StepState :=
  { locMap := [(.x 2, 0), (.x 1, 1), (.x 0, 2)], spOffset := 0,
    savedMap := startupSavedInReg, retState := .inReg, spills := [] }

private def lsmPrologueStEnd : Arm64StepState :=
  { locMap := [(.x 1, 0), (.x 0, 1), (.x 21, 3), (.x 2, 5),
               (.x 20, 10), (.x 19, 14), (.x 29, 16)],
    spOffset := -48, savedMap := lsmSavedSpilled,
    retState := .spilled (-40) .w64, spills := [] }

private def lsmPrologueOps : List Op :=
  [.pure (.allocaAddr 0 0) [],
   .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 2],
   .pure (.const .w32 0x0#32) [], .pure (.trunc .w64 .w32) [5],
   .pure (.bin .or .w32) [1, 0], .pure (.zext .w32 .w64) [0],
   .pure (.trunc .w64 .w32) [8], .pure (.sext .w32 .w64) [0],
   .pure (.const .w64 0x3#64) [], .pure (.bin .shl .w64) [1, 0],
   .pure (.bin .add .w64) [11, 0],
   .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 15],
   .pure (.const .w64 0x8#64) [], .pure (.bin .add .w64) [3, 0],
   .load .w64 13]

private theorem lsmPrologue_cert :
    checkStraightSeg libc_start_mainAtom cc6_1 libcStartMain_hints (some (-48))
      0x28 lsmPrologueStEnd [] 10 0 lsmPrologueSt0 [-48, -40, -32, -24, -16]
      lsmPrologueOps = true := by
  decide +kernel

-- Segment 4a: `libc_start_mainAtom` epilogue arg setup (`+0x2c..+0x38`, 3 insns)
private def lsmEpi1St0 : Arm64StepState :=
  { locMap := [(.x 19, 0), (.x 20, 1), (.x 21, 2)],
    spOffset := 0, savedMap := [], retState := .inReg, spills := [] }

private def lsmEpi1StEnd : Arm64StepState :=
  { locMap := [(.x 0, 0), (.x 1, 2), (.x 2, 6),
               (.x 19, 8), (.x 20, 9), (.x 21, 10)],
    spOffset := 0, savedMap := [], retState := .inReg, spills := [] }

private def lsmEpi1Ops : List Op :=
  [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1],
   .pure (.const .w32 0#32) [], .pure (.trunc .w64 .w32) [4],
   .pure (.bin .or .w32) [1, 0], .pure (.zext .w32 .w64) [0],
   .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 9]]

private theorem lsmEpi1_cert :
    checkStraightSeg libc_start_mainAtom cc0_0 libcStartMain_hints none
      0x38 lsmEpi1StEnd [] 3 0x2c lsmEpi1St0 [] lsmEpi1Ops = true := by
  decide +kernel

-- Segment 4b: `libc_start_mainAtom` epilogue reload + frame free (`+0x40..+0x50`, 4 insns)
private def lsmEpi2St0 : Arm64StepState :=
  { locMap := [(.x 0, 0), (.x 1, 1), (.x 2, 2), (.x 3, 3)],
    spOffset := -48, savedMap := lsmSavedSpilled,
    retState := .spilled (-40) .w64, spills := [] }

private def lsmEpi2StEnd : Arm64StepState :=
  { locMap := [(.x 16, 0), (.x 0, 2), (.x 1, 3), (.x 2, 4), (.x 3, 5)],
    spOffset := 0, savedMap := startupSavedInReg,
    retState := .inReg, spills := [] }

private def lsmEpi2Ops : List Op :=
  [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 4]]

private theorem lsmEpi2_cert :
    checkStraightSeg libc_start_mainAtom cc6_1 libcStartMain_hints none
      0x50 lsmEpi2StEnd [-48, -40, -16, -32, -24] 4 0x40 lsmEpi2St0 [] lsmEpi2Ops = true := by
  decide +kernel

-- Segment 5: `start_cAtom` body (`+0x00..+0x24`, 9 insns)
private def startCBodySt0 : Arm64StepState :=
  { locMap := [(.x 0, 0)], spOffset := 0,
    savedMap := startupSavedInReg, retState := .inReg, spills := [] }

private def startCBodyStEnd : Arm64StepState :=
  { locMap := [(.x 1, 0), (.x 2, 1), (.x 0, 3), (.x 3, 6), (.x 5, 9), (.x 4, 10)],
    spOffset := 0, savedMap := startupSavedInReg, retState := .inReg, spills := [] }

private def startCBodyOps : List Op := startC_l1.blocks[0]!.ops

private theorem startCBody_cert :
    checkStraightSeg start_cAtom cc1_1 startC_hints none
      0x24 startCBodyStEnd [] 9 0 startCBodySt0 [] startCBodyOps = true := by
  decide +kernel

public section

/-- V4 lowering of the 9-instruction prologue of `libc_start_main_stage2Atom` (`+0x00..+0x20`),
    stopping at `+0x24` before `bl __libc_start_init` and discharging `tpidrOwn` via
    `reaches_elim_tpidr_discarded`. -/
theorem libc_start_main_stage2_prologue_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 48 ≤ cap) :
    Reaches onExit (pl.atomAddr libc_start_main_stage2Atom.id)
      (CodeAtomLoaded libc_start_main_stage2Atom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap)
      (fun pc' =>
        ⌜pc' = pl.atomAddr libc_start_main_stage2Atom.id + 0x24#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = rb.sp - 48#64 ∧
            rb1.x19 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
            rb1.x20 = rb.x2 ∧
            rb1.x21 = rb.x0 ∧
            rb1.x22 = (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48)) := by
  let base := pl.atomAddr libc_start_main_stage2Atom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x24#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜rb1.sp = rb.sp - 48#64 ∧
        rb1.x19 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
        rb1.x20 = rb.x2 ∧
        rb1.x21 = rb.x0 ∧
        rb1.x22 = (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64⌝ ∗
      regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48)
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  have hPc0 : pl.atomAddr libc_start_main_stage2Atom.id =
      pl.atomAddr libc_start_main_stage2Atom.id + BitVec.ofNat 64 0 := by simp
  rw [hPc0]
  refine Entails.trans (by sep_perm : _ ⊢
      StackBelow rb.sp cap ∗
      ((effErased ∗ CodeAtomLoaded libc_start_main_stage2Atom pl) ∗
        (regsOwn rb ∗ tpidrOwn .discarded tp))) ?_
  refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hcap)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜48 ≤ rb.sp.toNat⌝ ∗
      (StackBelow (rb.sp - 48#64) (cap - 48) ∗ ptsToUninit (rb.sp - 48#64) 48 ∗
        (effErased ∗ CodeAtomLoaded libc_start_main_stage2Atom pl) ∗
        (regsOwn rb ∗ tpidrOwn .discarded tp)))
    (pure_sepConj_elim_left fun _hSp48 => ?_)
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l,
      ab := fun _ => rb.sp + intToBv64 (-48) }
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let env0 : List Val := [.int .w64 rb.x2, .int .w64 rb.x1, .int .w64 rb.x0]
  let envp := (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64
  let k : List Val → SepProp := fun env' =>
    ⌜envGet env' 0 = .int .w64 rb.x2 ∧
      envGet env' 2 = .int .w64 (BitVec.zeroExtend 64 (rb.x1.truncate 32)) ∧
      envGet env' 6 = .int .w64 envp ∧
      envGet env' 8 = .int .w64 rb.x0⌝ ∗ StackBelow (rb.sp - 48#64) (cap - 48)
  have hWp : StackBelow (rb.sp - 48#64) (cap - 48) ⊢
      wpOps arm64V4Arch .erased envCtx0 { tlsBase := tp } fs0.ab (fun out _ => onExit out)
        stage2PrologueOps env0 k := by
    dsimp only [stage2PrologueOps, env0, k]
    wp_erased_pure
    simp only [wpOps, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, BitVec.zero_or]
    exact pure_sepConj_intro_left ⟨trivial, trivial, rfl, trivial⟩ (Entails.refl _)
  have hSeg := checkStraightSeg_sound (atom := libc_start_main_stage2Atom) (pl := pl)
    (ctx := CodeAtomLoaded libc_start_main_stage2Atom pl) (cc := cc3_0)
    (hints := libcStartMainStage2_hints) (localBaseOff? := some (-48))
    (endOff := 0x24) (stEnd := stage2PrologueStEnd) (freeSlotsEnd := [])
    (onExit := onExit) (envCtx := envCtx0) (tp := tp) (fs := fs0) (k := k)
    (cont := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp)
    (by decide) (Entails.refl _) hsp (fun _ h => by cases h; rfl) (savedTy_of_state s0)
    (fun _ h => by cases h)
    9 0 stage2PrologueSt0 [-48, -40, -32, -24, -16, -8] stage2PrologueOps stage2Prologue_cert
    (fun s' env' tr' => by
      rw [l1StepRel_unpack_local]
      dsimp only [freeSlotsRes, k]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc stage2PrologueStEnd.locMap env' s' ∧
          s'.sp = (fs0.withSpOffset stage2PrologueStEnd.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
        ⌜envGet env' 0 = .int .w64 rb.x2 ∧
          envGet env' 2 = .int .w64 (BitVec.zeroExtend 64 (rb.x1.truncate 32)) ∧
          envGet env' 6 = .int .w64 envp ∧
          envGet env' 8 = .int .w64 rb.x0⌝ ∗
        (regsOwn (MachineRegs.ofState s') ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
          tpidrOwn .discarded s'.tpidrEl0) ∗
        (l1Ctx arm64L0Machine .erased (effErased ∗ CodeAtomLoaded libc_start_main_stage2Atom pl) ∗
          arm64L0Machine.leakRes .erased tr' ∗
          PreservedMap.interp arm64L0Machine (fs0.withSpOffset stage2PrologueStEnd.spOffset)
            stage2PrologueStEnd.savedMap s' ∗
          retAddrRes arm64L0Machine cc3_0 (fs0.withSpOffset stage2PrologueStEnd.spOffset)
            stage2PrologueStEnd.retState s' ∗ emp)) ?_
      refine pure_sepConj_elim_left fun ⟨hM, hSp', hTp'⟩ =>
        pure_sepConj_elim_left fun ⟨he0, he2, he6, he8⟩ => ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      rw [hTp']
      have hSpEq : (MachineRegs.ofState s').sp = rb.sp - 48#64 := by
        change s'.sp = _; rw [hSp']; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, stage2PrologueStEnd, intToBv64]
        bv_omega
      have hx20 : (MachineRegs.ofState s').x20 = rb.x2 := envMatch_read_x hM (i := 20) (idx := 0) rfl he0
      have hx19 : (MachineRegs.ofState s').x19 = BitVec.zeroExtend 64 (rb.x1.truncate 32) :=
        envMatch_read_x hM (i := 19) (idx := 2) rfl he2
      have hx22 : (MachineRegs.ofState s').x22 = envp := envMatch_read_x hM (i := 22) (idx := 6) rfl he6
      have hx21 : (MachineRegs.ofState s').x21 = rb.x0 := envMatch_read_x hM (i := 21) (idx := 8) rfl he8
      refine Entails.trans ?_ (L0Machine.wpAtEff_refl arm64L0Machine)
      dsimp only [finalPost, base]
      refine Entails.trans (by sep_perm : _ ⊢
        (regsOwn (MachineRegs.ofState s') ∗ StackBelow (rb.sp - 48#64) (cap - 48)) ∗
        tpidrOwn .discarded tp) ?_
      refine sepConj_mono_left _ ?_
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
      exact pure_sepConj_intro_left ⟨hSpEq, hx19, hx20, hx21, hx22⟩ (Entails.refl _))
    s0 env0 []
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc3_0 (fs0.withSpOffset stage2PrologueSt0.spOffset)
        stage2PrologueSt0.locMap stage2PrologueSt0.savedMap stage2PrologueSt0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) = (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc3_0 (fs0.withSpOffset stage2PrologueSt0.spOffset)
        stage2PrologueSt0.retState s0 := by
      unfold retAddrRes
      simp only [stage2PrologueSt0, cc3_0, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0,
        FrameState.withSpOffset]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        stage2PrologueSt0.locMap env0 s0 := by
      intro l v hLook
      simp only [stage2PrologueSt0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 2) = .int .w64 (MachineRegs.ofState s0).x2 := rfl
        rw [hx, hRb0]; rfl
      · split at hLook
        · rename_i heq; subst heq; cases hLook
          have hx : Arm64Loc.readLoc s0 (.x 1) = .int .w64 (MachineRegs.ofState s0).x1 := rfl
          rw [hx, hRb0]; rfl
        · split at hLook
          · rename_i heq; subst heq; cases hLook
            have hx : Arm64Loc.readLoc s0 (.x 0) = .int .w64 (MachineRegs.ofState s0).x0 := rfl
            rw [hx, hRb0]; rfl
          · cases hLook
    have hSpEq : s0.sp = (fs0.withSpOffset stage2PrologueSt0.spOffset).currentSp := by
      rw [hSp0]; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, stage2PrologueSt0, intToBv64]
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (mk_pres_inReg _ s0 rfl) hRet))
  refine Entails.trans ?_ hSeg
  refine Entails.trans (by sep_perm : _ ⊢
      (effErased ∗ CodeAtomLoaded libc_start_main_stage2Atom pl) ∗
      (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
      ptsToUninit (rb.sp - 48#64) 48 ∗
      StackBelow (rb.sp - 48#64) (cap - 48)) ?_
  exact sepConj_mono (mk_l1Ctx_eff _) (sepConj_mono hEntryRel
    (sepConj_mono (ptsToUninit_48_split rb.sp) hWp))

/-- V4 lowering of the 3-instruction `main` argument setup in `libc_start_main_stage2Atom`
    (`+0x28..+0x30`: `mov x2, x22; mov x1, x20; mov w0, w19`), discharging `tpidrOwn` cleanly via
    `reaches_elim_tpidr_discarded`. -/
theorem libc_start_main_stage2_prep_main_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) :
    Reaches onExit (pl.atomAddr libc_start_main_stage2Atom.id + 0x28#64)
      (CodeAtomLoaded libc_start_main_stage2Atom pl ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr libc_start_main_stage2Atom.id + 0x34#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = rb.sp ∧
            rb1.x0 = BitVec.zeroExtend 64 (rb.x19.truncate 32) ∧
            rb1.x1 = rb.x20 ∧
            rb1.x2 = rb.x22 ∧
            rb1.x21 = rb.x21⌝ ∗
          regsOwn rb1) := by
  let base := pl.atomAddr libc_start_main_stage2Atom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x34#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜rb1.sp = rb.sp ∧
        rb1.x0 = BitVec.zeroExtend 64 (rb.x19.truncate 32) ∧
        rb1.x1 = rb.x20 ∧
        rb1.x2 = rb.x22 ∧
        rb1.x21 = rb.x21⌝ ∗
      regsOwn rb1
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let env0 : List Val := [.int .w64 rb.x19, .int .w64 rb.x20, .int .w64 rb.x21, .int .w64 rb.x22]
  let k : List Val → SepProp := fun env' =>
    ⌜envGet env' 0 = .int .w64 (BitVec.zeroExtend 64 (rb.x19.truncate 32)) ∧
      envGet env' 4 = .int .w64 rb.x20 ∧
      envGet env' 6 = .int .w64 rb.x22 ∧
      envGet env' 10 = .int .w64 rb.x21⌝
  have hWp : emp ⊢
      wpOps arm64V4Arch .erased envCtx0 { tlsBase := tp } fs0.ab (fun out _ => onExit out)
        stage2PrepOps env0 k := by
    dsimp only [stage2PrepOps, env0, k]
    wp_erased_pure
    simp only [wpOps, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, BitVec.zero_or]
    exact pure_intro ⟨trivial, trivial, trivial, trivial⟩
  have hSeg := checkStraightSeg_sound (atom := libc_start_main_stage2Atom) (pl := pl)
    (ctx := CodeAtomLoaded libc_start_main_stage2Atom pl) (cc := cc0_0)
    (hints := libcStartMainStage2_hints) (localBaseOff? := none)
    (endOff := 0x34) (stEnd := stage2PrepStEnd) (freeSlotsEnd := [])
    (onExit := onExit) (envCtx := envCtx0) (tp := tp) (fs := fs0) (k := k)
    (cont := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp)
    (by decide) (Entails.refl _) hsp (fun _ h => by cases h) (savedTy_of_state s0)
    (fun _ h => by cases h)
    3 0x28 stage2PrepSt0 [] stage2PrepOps stage2Prep_cert
    (fun s' env' tr' => by
      rw [l1StepRel_unpack_local]
      dsimp only [freeSlotsRes, k]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc stage2PrepStEnd.locMap env' s' ∧
          s'.sp = (fs0.withSpOffset stage2PrepStEnd.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
        ⌜envGet env' 0 = .int .w64 (BitVec.zeroExtend 64 (rb.x19.truncate 32)) ∧
          envGet env' 4 = .int .w64 rb.x20 ∧
          envGet env' 6 = .int .w64 rb.x22 ∧
          envGet env' 10 = .int .w64 rb.x21⌝ ∗
        (regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded s'.tpidrEl0) ∗
        (l1Ctx arm64L0Machine .erased (effErased ∗ CodeAtomLoaded libc_start_main_stage2Atom pl) ∗
          arm64L0Machine.leakRes .erased tr' ∗
          PreservedMap.interp arm64L0Machine (fs0.withSpOffset stage2PrepStEnd.spOffset)
            stage2PrepStEnd.savedMap s' ∗
          retAddrRes arm64L0Machine cc0_0 (fs0.withSpOffset stage2PrepStEnd.spOffset)
            stage2PrepStEnd.retState s' ∗ emp)) ?_
      refine pure_sepConj_elim_left fun ⟨hM, hSp', hTp'⟩ =>
        pure_sepConj_elim_left fun ⟨he0, he4, he6, he10⟩ => ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      rw [hTp']
      have hSpEq : (MachineRegs.ofState s').sp = rb.sp := by
        change s'.sp = _; rw [hSp']; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, stage2PrepStEnd, intToBv64]
      have hx0 : (MachineRegs.ofState s').x0 = BitVec.zeroExtend 64 (rb.x19.truncate 32) :=
        envMatch_read_x hM (i := 0) (idx := 0) rfl he0
      have hx1 : (MachineRegs.ofState s').x1 = rb.x20 := envMatch_read_x hM (i := 1) (idx := 4) rfl he4
      have hx2 : (MachineRegs.ofState s').x2 = rb.x22 := envMatch_read_x hM (i := 2) (idx := 6) rfl he6
      have hx21 : (MachineRegs.ofState s').x21 = rb.x21 := envMatch_read_x hM (i := 21) (idx := 10) rfl he10
      refine Entails.trans ?_ (L0Machine.wpAtEff_refl arm64L0Machine)
      dsimp only [finalPost, base]
      refine sepConj_mono_left _ ?_
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
      exact pure_sepConj_intro_left ⟨hSpEq, hx0, hx1, hx2, hx21⟩ (Entails.refl _))
    s0 env0 []
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc0_0 (fs0.withSpOffset stage2PrepSt0.spOffset)
        stage2PrepSt0.locMap stage2PrepSt0.savedMap stage2PrepSt0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) = (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc0_0 (fs0.withSpOffset stage2PrepSt0.spOffset)
        stage2PrepSt0.retState s0 := by
      unfold retAddrRes
      simp only [stage2PrepSt0, cc0_0, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0,
        FrameState.withSpOffset]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        stage2PrepSt0.locMap env0 s0 := by
      intro l v hLook
      simp only [stage2PrepSt0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 19) = .int .w64 (MachineRegs.ofState s0).x19 := rfl
        rw [hx, hRb0]; rfl
      · split at hLook
        · rename_i heq; subst heq; cases hLook
          have hx : Arm64Loc.readLoc s0 (.x 20) = .int .w64 (MachineRegs.ofState s0).x20 := rfl
          rw [hx, hRb0]; rfl
        · split at hLook
          · rename_i heq; subst heq; cases hLook
            have hx : Arm64Loc.readLoc s0 (.x 21) = .int .w64 (MachineRegs.ofState s0).x21 := rfl
            rw [hx, hRb0]; rfl
          · split at hLook
            · rename_i heq; subst heq; cases hLook
              have hx : Arm64Loc.readLoc s0 (.x 22) = .int .w64 (MachineRegs.ofState s0).x22 := rfl
              rw [hx, hRb0]; rfl
            · cases hLook
    have hSpEq : s0.sp = (fs0.withSpOffset stage2PrepSt0.spOffset).currentSp := by
      rw [hSp0]; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, stage2PrepSt0, intToBv64]
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRet))
  refine Entails.trans ?_ hSeg
  dsimp only [freeSlotsRes]
  refine Entails.trans (by sep_perm : _ ⊢
      (effErased ∗ CodeAtomLoaded libc_start_main_stage2Atom pl) ∗
      (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗ emp) ?_
  exact sepConj_mono (mk_l1Ctx_eff _) (sepConj_mono hEntryRel (sepConj_mono (Entails.refl _) hWp))

/-- V4 lowering of the 10-instruction prologue of `libc_start_mainAtom` (`+0x00..+0x24`),
    loading `argv[0] = *argv` and stopping at `+0x28` before `bl __init_libc`, discharging
    `tpidrOwn` via `reaches_elim_tpidr_discarded`. -/
theorem libc_start_main_prologue_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) (cap : Nat)
    (argv0Dq : Dfrac) (argv0Ptr : BitVec 64)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 48 ≤ cap) :
    Reaches onExit (pl.atomAddr libc_start_mainAtom.id)
      (CodeAtomLoaded libc_start_mainAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToU64 rb.x2 argv0Dq argv0Ptr)
      (fun pc' =>
        ⌜pc' = pl.atomAddr libc_start_mainAtom.id + 0x28#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = rb.sp - 48#64 ∧
            48 ≤ rb.sp.toNat ∧
            rb1.x0 = (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64 ∧
            rb1.x1 = argv0Ptr ∧
            rb1.x19 = rb.x2 ∧
            rb1.x20 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
            rb1.x21 = rb.x0⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
          ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ lsmSavedFrame rb.sp rb) := by
  let base := pl.atomAddr libc_start_mainAtom.id
  let envp := (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x28#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜rb1.sp = rb.sp - 48#64 ∧
        48 ≤ rb.sp.toNat ∧
        rb1.x0 = envp ∧
        rb1.x1 = argv0Ptr ∧
        rb1.x19 = rb.x2 ∧
        rb1.x20 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
        rb1.x21 = rb.x0⌝ ∗
      regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
      ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ lsmSavedFrame rb.sp rb
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  have hPc0 : pl.atomAddr libc_start_mainAtom.id =
      pl.atomAddr libc_start_mainAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hPc0]
  refine Entails.trans (by sep_perm : _ ⊢
      StackBelow rb.sp cap ∗
      ((effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
        (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
        ptsToU64 rb.x2 argv0Dq argv0Ptr)) ?_
  refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hcap)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜48 ≤ rb.sp.toNat⌝ ∗
      (StackBelow (rb.sp - 48#64) (cap - 48) ∗ ptsToUninit (rb.sp - 48#64) 48 ∗
        (effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
        (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
        ptsToU64 rb.x2 argv0Dq argv0Ptr))
    (pure_sepConj_elim_left fun hSp48 => ?_)
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l,
      ab := fun _ => rb.sp + intToBv64 (-48) }
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let env0 : List Val := [.int .w64 rb.x2, .int .w64 rb.x1, .int .w64 rb.x0]
  let k : List Val → SepProp := fun env' =>
    ⌜envGet env' 0 = .int .w64 argv0Ptr ∧
      envGet env' 1 = .int .w64 envp ∧
      envGet env' 3 = .int .w64 rb.x0 ∧
      envGet env' 10 = .int .w64 (BitVec.zeroExtend 64 (rb.x1.truncate 32)) ∧
      envGet env' 14 = .int .w64 rb.x2⌝ ∗
    StackBelow (rb.sp - 48#64) (cap - 48) ∗ ptsToU64 rb.x2 argv0Dq argv0Ptr ∗
    ptsToUninit (rb.sp + intToBv64 (-8)) 8
  have hWp :
      (StackBelow (rb.sp - 48#64) (cap - 48) ∗ ptsToU64 rb.x2 argv0Dq argv0Ptr ∗
        ptsToUninit (rb.sp + intToBv64 (-8)) 8) ⊢
      wpOps arm64V4Arch .erased envCtx0 { tlsBase := tp } fs0.ab (fun out _ => onExit out)
        lsmPrologueOps env0 k := by
    dsimp only [lsmPrologueOps, env0, k]
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo rb.x2 argv0Dq (leBytes64 argv0Ptr) ∗
        (StackBelow (rb.sp - 48#64) (cap - 48) ∗ ptsToUninit (rb.sp + intToBv64 (-8)) 8)) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (by simp [envGet, BitVec.zero_or]) (by simp [leBytes64]) ?_
    rw [val_decodeLE_w64]
    simp only [wpOps, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, BitVec.zero_or]
    change (ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ _) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
        StackBelow (rb.sp - 48#64) (cap - 48) ∗ ptsToU64 rb.x2 argv0Dq argv0Ptr ∗
        ptsToUninit (rb.sp + intToBv64 (-8)) 8) ?_
    exact pure_sepConj_intro_left ⟨trivial, rfl, trivial, trivial, trivial⟩ (Entails.refl _)
  have hSeg := checkStraightSeg_sound (atom := libc_start_mainAtom) (pl := pl)
    (ctx := CodeAtomLoaded libc_start_mainAtom pl) (cc := cc6_1)
    (hints := libcStartMain_hints) (localBaseOff? := some (-48))
    (endOff := 0x28) (stEnd := lsmPrologueStEnd) (freeSlotsEnd := [])
    (onExit := onExit) (envCtx := envCtx0) (tp := tp) (fs := fs0) (k := k)
    (cont := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp)
    (by decide) (Entails.refl _) hsp (fun _ h => by cases h; rfl) (savedTy_of_state s0)
    (fun _ h => by cases h)
    10 0 lsmPrologueSt0 [-48, -40, -32, -24, -16] lsmPrologueOps lsmPrologue_cert
    (fun s' env' tr' => by
      rw [l1StepRel_unpack_local]
      dsimp only [freeSlotsRes, k]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lsmPrologueStEnd.locMap env' s' ∧
          s'.sp = (fs0.withSpOffset lsmPrologueStEnd.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
        ⌜envGet env' 0 = .int .w64 argv0Ptr ∧
          envGet env' 1 = .int .w64 envp ∧
          envGet env' 3 = .int .w64 rb.x0 ∧
          envGet env' 10 = .int .w64 (BitVec.zeroExtend 64 (rb.x1.truncate 32)) ∧
          envGet env' 14 = .int .w64 rb.x2⌝ ∗
        (regsOwn (MachineRegs.ofState s') ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
          ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ ptsToUninit (rb.sp + intToBv64 (-8)) 8 ∗
          PreservedMap.interp arm64L0Machine (fs0.withSpOffset lsmPrologueStEnd.spOffset)
            lsmPrologueStEnd.savedMap s' ∗
          retAddrRes arm64L0Machine cc6_1 (fs0.withSpOffset lsmPrologueStEnd.spOffset)
            lsmPrologueStEnd.retState s' ∗
          tpidrOwn .discarded s'.tpidrEl0) ∗
        (l1Ctx arm64L0Machine .erased (effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
          arm64L0Machine.leakRes .erased tr' ∗ emp)) ?_
      refine pure_sepConj_elim_left fun ⟨hM, hSp', hTp'⟩ =>
        pure_sepConj_elim_left fun ⟨he0, he1, he3, he10, he14⟩ => ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      rw [hTp']
      have hSpEq : (MachineRegs.ofState s').sp = rb.sp - 48#64 := by
        change s'.sp = _; rw [hSp']; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, lsmPrologueStEnd, intToBv64]
        bv_omega
      have hx1 : (MachineRegs.ofState s').x1 = argv0Ptr := envMatch_read_x hM (i := 1) (idx := 0) rfl he0
      have hx0 : (MachineRegs.ofState s').x0 = envp := envMatch_read_x hM (i := 0) (idx := 1) rfl he1
      have hx21 : (MachineRegs.ofState s').x21 = rb.x0 := envMatch_read_x hM (i := 21) (idx := 3) rfl he3
      have hx20 : (MachineRegs.ofState s').x20 = BitVec.zeroExtend 64 (rb.x1.truncate 32) :=
        envMatch_read_x hM (i := 20) (idx := 10) rfl he10
      have hx19 : (MachineRegs.ofState s').x19 = rb.x2 := envMatch_read_x hM (i := 19) (idx := 14) rfl he14
      -- Extract the 5 spilled slots from `PreservedMap.interp` + `retAddrRes`
      have hSavedExtract :
          (PreservedMap.interp arm64L0Machine (fs0.withSpOffset lsmPrologueStEnd.spOffset)
              lsmPrologueStEnd.savedMap s' ∗
            retAddrRes arm64L0Machine cc6_1 (fs0.withSpOffset lsmPrologueStEnd.spOffset)
              lsmPrologueStEnd.retState s' ∗
            ptsToUninit (rb.sp + intToBv64 (-8)) 8) ⊢
          lsmSavedFrame rb.sp rb := by
        have h19 : Arm64Loc.readLoc s0 (.x 19) = .int .w64 rb.x19 := by rw [← hRb0]; rfl
        have h20 : Arm64Loc.readLoc s0 (.x 20) = .int .w64 rb.x20 := by rw [← hRb0]; rfl
        have h21 : Arm64Loc.readLoc s0 (.x 21) = .int .w64 rb.x21 := by rw [← hRb0]; rfl
        have h29 : Arm64Loc.readLoc s0 (.x 29) = .int .w64 rb.x29 := by rw [← hRb0]; rfl
        simp only [lsmPrologueStEnd, lsmSavedSpilled, PreservedMap.interp, PreservedMap.entryRes,
          retAddrRes, cc6_1, aapcs64CallConv, arm64L0Machine, fs0, FrameState.withSpOffset,
          h19, h20, h21, h29, Val.encodeLE, lsmSavedFrame]
        change (ptsTo (rb.sp + intToBv64 (-32)) .full (leBytes64 rb.x19) ∗
          ptsTo (rb.sp + intToBv64 (-24)) .full (leBytes64 rb.x20) ∗
          ptsTo (rb.sp + intToBv64 (-16)) .full (leBytes64 rb.x21) ∗
          _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗
          ptsTo (rb.sp + intToBv64 (-48)) .full (leBytes64 rb.x29) ∗
          _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ emp) ∗
          ptsTo (rb.sp + intToBv64 (-40)) .full (leBytes64 rb.x30) ∗
          ptsToUninit (rb.sp + intToBv64 (-8)) 8 ⊢ _
        sep_cancel
      refine Entails.trans ?_ (L0Machine.wpAtEff_refl arm64L0Machine)
      dsimp only [finalPost, base]
      refine Entails.trans (by sep_perm : _ ⊢
        (regsOwn (MachineRegs.ofState s') ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
          ptsToU64 rb.x2 argv0Dq argv0Ptr ∗
          (PreservedMap.interp arm64L0Machine (fs0.withSpOffset lsmPrologueStEnd.spOffset)
              lsmPrologueStEnd.savedMap s' ∗
            retAddrRes arm64L0Machine cc6_1 (fs0.withSpOffset lsmPrologueStEnd.spOffset)
              lsmPrologueStEnd.retState s' ∗
            ptsToUninit (rb.sp + intToBv64 (-8)) 8)) ∗
        tpidrOwn .discarded tp) ?_
      refine sepConj_mono_left _ ?_
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hSavedExtract))) ?_
      refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
      exact pure_sepConj_intro_left ⟨hSpEq, hSp48, hx0, hx1, hx19, hx20, hx21⟩ (Entails.refl _))
    s0 env0 []
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs0.withSpOffset lsmPrologueSt0.spOffset)
        lsmPrologueSt0.locMap lsmPrologueSt0.savedMap lsmPrologueSt0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) = (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc6_1 (fs0.withSpOffset lsmPrologueSt0.spOffset)
        lsmPrologueSt0.retState s0 := by
      unfold retAddrRes
      simp only [lsmPrologueSt0, cc6_1, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0,
        FrameState.withSpOffset]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        lsmPrologueSt0.locMap env0 s0 := by
      intro l v hLook
      simp only [lsmPrologueSt0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 2) = .int .w64 (MachineRegs.ofState s0).x2 := rfl
        rw [hx, hRb0]; rfl
      · split at hLook
        · rename_i heq; subst heq; cases hLook
          have hx : Arm64Loc.readLoc s0 (.x 1) = .int .w64 (MachineRegs.ofState s0).x1 := rfl
          rw [hx, hRb0]; rfl
        · split at hLook
          · rename_i heq; subst heq; cases hLook
            have hx : Arm64Loc.readLoc s0 (.x 0) = .int .w64 (MachineRegs.ofState s0).x0 := rfl
            rw [hx, hRb0]; rfl
          · cases hLook
    have hSpEq : s0.sp = (fs0.withSpOffset lsmPrologueSt0.spOffset).currentSp := by
      rw [hSp0]; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, lsmPrologueSt0, intToBv64]
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (mk_pres_inReg _ s0 rfl) hRet))
  refine Entails.trans ?_ hSeg
  refine Entails.trans (by sep_perm : _ ⊢
      (effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
      (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
      ptsToUninit (rb.sp - 48#64) 48 ∗
      (StackBelow (rb.sp - 48#64) (cap - 48) ∗ ptsToU64 rb.x2 argv0Dq argv0Ptr)) ?_
  refine Entails.trans (sepConj_mono (mk_l1Ctx_eff _) (sepConj_mono hEntryRel
    (sepConj_mono (ptsToUninit_48_split_pad8 rb.sp) (Entails.refl _)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      l1Ctx arm64L0Machine .erased (effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs0.withSpOffset lsmPrologueSt0.spOffset)
        lsmPrologueSt0.locMap lsmPrologueSt0.savedMap lsmPrologueSt0.retState env0 [] s0 ∗
      freeSlotsRes rb.sp [-48, -40, -32, -24, -16] ∗
      (StackBelow (rb.sp - 48#64) (cap - 48) ∗ ptsToU64 rb.x2 argv0Dq argv0Ptr ∗
        ptsToUninit (rb.sp + intToBv64 (-8)) 8)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWp))

end -- public section

private theorem lsm_epi1_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) :
    Reaches onExit (pl.atomAddr libc_start_mainAtom.id + 0x2c#64)
      (CodeAtomLoaded libc_start_mainAtom pl ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr libc_start_mainAtom.id + 0x38#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = rb.sp ∧
            rb1.x0 = rb.x21 ∧
            rb1.x1 = BitVec.zeroExtend 64 (rb.x20.truncate 32) ∧
            rb1.x2 = rb.x19⌝ ∗
          regsOwn rb1) := by
  let base := pl.atomAddr libc_start_mainAtom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x38#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜rb1.sp = rb.sp ∧
        rb1.x0 = rb.x21 ∧
        rb1.x1 = BitVec.zeroExtend 64 (rb.x20.truncate 32) ∧
        rb1.x2 = rb.x19⌝ ∗
      regsOwn rb1
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let env0 : List Val := [.int .w64 rb.x19, .int .w64 rb.x20, .int .w64 rb.x21]
  let k : List Val → SepProp := fun env' =>
    ⌜envGet env' 0 = .int .w64 rb.x21 ∧
      envGet env' 2 = .int .w64 (BitVec.zeroExtend 64 (rb.x20.truncate 32)) ∧
      envGet env' 6 = .int .w64 rb.x19⌝
  have hWp : emp ⊢
      wpOps arm64V4Arch .erased envCtx0 { tlsBase := tp } fs0.ab (fun out _ => onExit out)
        lsmEpi1Ops env0 k := by
    dsimp only [lsmEpi1Ops, env0, k]
    wp_erased_pure
    simp only [wpOps, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, BitVec.zero_or]
    exact pure_intro ⟨trivial, trivial, trivial⟩
  have hSeg := checkStraightSeg_sound (atom := libc_start_mainAtom) (pl := pl)
    (ctx := CodeAtomLoaded libc_start_mainAtom pl) (cc := cc0_0)
    (hints := libcStartMain_hints) (localBaseOff? := none)
    (endOff := 0x38) (stEnd := lsmEpi1StEnd) (freeSlotsEnd := [])
    (onExit := onExit) (envCtx := envCtx0) (tp := tp) (fs := fs0) (k := k)
    (cont := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp)
    (by decide) (Entails.refl _) hsp (fun _ h => by cases h) (savedTy_of_state s0)
    (fun _ h => by cases h)
    3 0x2c lsmEpi1St0 [] lsmEpi1Ops lsmEpi1_cert
    (fun s' env' tr' => by
      rw [l1StepRel_unpack_local]
      dsimp only [freeSlotsRes, k]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lsmEpi1StEnd.locMap env' s' ∧
          s'.sp = (fs0.withSpOffset lsmEpi1StEnd.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
        ⌜envGet env' 0 = .int .w64 rb.x21 ∧
          envGet env' 2 = .int .w64 (BitVec.zeroExtend 64 (rb.x20.truncate 32)) ∧
          envGet env' 6 = .int .w64 rb.x19⌝ ∗
        (regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded s'.tpidrEl0) ∗
        (l1Ctx arm64L0Machine .erased (effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
          arm64L0Machine.leakRes .erased tr' ∗
          PreservedMap.interp arm64L0Machine (fs0.withSpOffset lsmEpi1StEnd.spOffset)
            lsmEpi1StEnd.savedMap s' ∗
          retAddrRes arm64L0Machine cc0_0 (fs0.withSpOffset lsmEpi1StEnd.spOffset)
            lsmEpi1StEnd.retState s' ∗ emp)) ?_
      refine pure_sepConj_elim_left fun ⟨hM, hSp', hTp'⟩ =>
        pure_sepConj_elim_left fun ⟨he0, he2, he6⟩ => ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      rw [hTp']
      have hSpEq : (MachineRegs.ofState s').sp = rb.sp := by
        change s'.sp = _; rw [hSp']; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, lsmEpi1StEnd, intToBv64]
      have hx0 : (MachineRegs.ofState s').x0 = rb.x21 := envMatch_read_x hM (i := 0) (idx := 0) rfl he0
      have hx1 : (MachineRegs.ofState s').x1 = BitVec.zeroExtend 64 (rb.x20.truncate 32) :=
        envMatch_read_x hM (i := 1) (idx := 2) rfl he2
      have hx2 : (MachineRegs.ofState s').x2 = rb.x19 := envMatch_read_x hM (i := 2) (idx := 6) rfl he6
      refine Entails.trans ?_ (L0Machine.wpAtEff_refl arm64L0Machine)
      dsimp only [finalPost, base]
      refine sepConj_mono_left _ ?_
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
      exact pure_sepConj_intro_left ⟨hSpEq, hx0, hx1, hx2⟩ (Entails.refl _))
    s0 env0 []
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc0_0 (fs0.withSpOffset lsmEpi1St0.spOffset)
        lsmEpi1St0.locMap lsmEpi1St0.savedMap lsmEpi1St0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) = (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc0_0 (fs0.withSpOffset lsmEpi1St0.spOffset)
        lsmEpi1St0.retState s0 := by
      unfold retAddrRes
      simp only [lsmEpi1St0, cc0_0, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0,
        FrameState.withSpOffset]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        lsmEpi1St0.locMap env0 s0 := by
      intro l v hLook
      simp only [lsmEpi1St0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 19) = .int .w64 (MachineRegs.ofState s0).x19 := rfl
        rw [hx, hRb0]; rfl
      · split at hLook
        · rename_i heq; subst heq; cases hLook
          have hx : Arm64Loc.readLoc s0 (.x 20) = .int .w64 (MachineRegs.ofState s0).x20 := rfl
          rw [hx, hRb0]; rfl
        · split at hLook
          · rename_i heq; subst heq; cases hLook
            have hx : Arm64Loc.readLoc s0 (.x 21) = .int .w64 (MachineRegs.ofState s0).x21 := rfl
            rw [hx, hRb0]; rfl
          · cases hLook
    have hSpEq : s0.sp = (fs0.withSpOffset lsmEpi1St0.spOffset).currentSp := by
      rw [hSp0]; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, lsmEpi1St0, intToBv64]
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRet))
  refine Entails.trans ?_ hSeg
  dsimp only [freeSlotsRes]
  refine Entails.trans (by sep_perm : _ ⊢
      (effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
      (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗ emp) ?_
  exact sepConj_mono (mk_l1Ctx_eff _) (sepConj_mono hEntryRel (sepConj_mono (Entails.refl _) hWp))

private theorem lsm_epi2_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (sp0 : BitVec 64) (rb0 rb : MachineRegs) (cap : Nat)
    (hsp0 : sp0.toNat % 16 = 0) (hspBound : 48 ≤ sp0.toNat) (hcap : 48 ≤ cap)
    (hrbSp : rb.sp = sp0 - 48#64) :
    Reaches onExit (pl.atomAddr libc_start_mainAtom.id + 0x40#64)
      (CodeAtomLoaded libc_start_mainAtom pl ∗ regsOwn rb ∗
        StackBelow (sp0 - 48#64) (cap - 48) ∗ lsmSavedFrame sp0 rb0)
      (fun pc' =>
        ⌜pc' = pl.atomAddr libc_start_mainAtom.id + 0x50#64⌝ ∗
        ∃ₛ rb2 : MachineRegs,
          ⌜rb2.sp = sp0 ∧ rb2.x0 = rb.x0 ∧ rb2.x1 = rb.x1 ∧ rb2.x2 = rb.x2 ∧ rb2.x16 = rb.x3⌝ ∗
          regsOwn rb2 ∗ StackBelow sp0 cap) := by
  let base := pl.atomAddr libc_start_mainAtom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x50#64⌝ ∗
    ∃ₛ rb2 : MachineRegs,
      ⌜rb2.sp = sp0 ∧ rb2.x0 = rb.x0 ∧ rb2.x1 = rb.x1 ∧ rb2.x2 = rb.x2 ∧ rb2.x16 = rb.x3⌝ ∗
      regsOwn rb2 ∗ StackBelow sp0 cap
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let savedFn : Arm64Loc → Val := fun l =>
    match l with
    | .x 19 => .int .w64 rb0.x19
    | .x 20 => .int .w64 rb0.x20
    | .x 21 => .int .w64 rb0.x21
    | .x 29 => .int .w64 rb0.x29
    | _ => Arm64Loc.readLoc s0 l
  have hSavedTy : ∀ l : Arm64Loc, (savedFn l).ty = l.ty := by
    intro l
    dsimp only [savedFn]
    split
    · rfl
    · rfl
    · rfl
    · rfl
    · exact savedTy_of_state s0 l
  let fs0 : FrameState Arm64Loc :=
    { entrySp := sp0, spOffset := -48, retAddr := rb0.x30,
      savedPreserved := savedFn, ab := fun _ => sp0 + intToBv64 (-48) }
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let env0 : List Val := [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3]
  let k : List Val → SepProp := fun env' =>
    ⌜envGet env' 0 = .int .w64 rb.x3 ∧
      envGet env' 2 = .int .w64 rb.x0 ∧
      envGet env' 3 = .int .w64 rb.x1 ∧
      envGet env' 4 = .int .w64 rb.x2⌝ ∗
    StackBelow (sp0 - 48#64) (cap - 48) ∗ ptsToUninit (sp0 + intToBv64 (-8)) 8
  have hWp :
      (StackBelow (sp0 - 48#64) (cap - 48) ∗ ptsToUninit (sp0 + intToBv64 (-8)) 8) ⊢
      wpOps arm64V4Arch .erased envCtx0 { tlsBase := tp } fs0.ab (fun out _ => onExit out)
        lsmEpi2Ops env0 k := by
    dsimp only [lsmEpi2Ops, env0, k]
    wp_erased_pure
    simp only [wpOps, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, BitVec.zero_or]
    exact pure_sepConj_intro_left ⟨trivial, trivial, trivial, trivial⟩ (Entails.refl _)
  have hSeg := checkStraightSeg_sound (atom := libc_start_mainAtom) (pl := pl)
    (ctx := CodeAtomLoaded libc_start_mainAtom pl) (cc := cc6_1)
    (hints := libcStartMain_hints) (localBaseOff? := none)
    (endOff := 0x50) (stEnd := lsmEpi2StEnd) (freeSlotsEnd := [-48, -40, -16, -32, -24])
    (onExit := onExit) (envCtx := envCtx0) (tp := tp) (fs := fs0) (k := k)
    (cont := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp)
    (by decide) (Entails.refl _) hsp0 (fun _ h => by cases h) hSavedTy
    (fun _ h => by cases h)
    4 0x40 lsmEpi2St0 [] lsmEpi2Ops lsmEpi2_cert
    (fun s' env' tr' => by
      rw [l1StepRel_unpack_local]
      dsimp only [k]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lsmEpi2StEnd.locMap env' s' ∧
          s'.sp = (fs0.withSpOffset lsmEpi2StEnd.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
        ⌜envGet env' 0 = .int .w64 rb.x3 ∧
          envGet env' 2 = .int .w64 rb.x0 ∧
          envGet env' 3 = .int .w64 rb.x1 ∧
          envGet env' 4 = .int .w64 rb.x2⌝ ∗
        ((freeSlotsRes sp0 [-48, -40, -16, -32, -24] ∗ ptsToUninit (sp0 + intToBv64 (-8)) 8) ∗
          StackBelow (sp0 - 48#64) (cap - 48) ∗
          regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded s'.tpidrEl0) ∗
        (l1Ctx arm64L0Machine .erased (effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
          arm64L0Machine.leakRes .erased tr' ∗
          PreservedMap.interp arm64L0Machine (fs0.withSpOffset lsmEpi2StEnd.spOffset)
            lsmEpi2StEnd.savedMap s' ∗
          retAddrRes arm64L0Machine cc6_1 (fs0.withSpOffset lsmEpi2StEnd.spOffset)
            lsmEpi2StEnd.retState s')) ?_
      refine pure_sepConj_elim_left fun ⟨hM, hSp', hTp'⟩ =>
        pure_sepConj_elim_left fun ⟨he0, he2, he3, he4⟩ => ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      rw [hTp']
      refine Entails.trans (sepConj_mono_left _ (freeSlots_48_to_bupd_uninit sp0)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_elim_wpAtEff ?_)
      have hFreeEq : (StackBelow (sp0 - 48#64) (cap - 48) ∗ ptsToUninit (sp0 - 48#64) 48) =
          StackBelow sp0 cap := by
        have h := stackBelow_free_uninit (sp := sp0) (rem := cap - 48) (frame := 48) hspBound
        have hCapEq : cap - 48 + 48 = cap := by omega
        rw [hCapEq] at h
        exact h
      have hSpEq : (MachineRegs.ofState s').sp = sp0 := by
        change s'.sp = _; rw [hSp']; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, lsmEpi2StEnd, intToBv64]
      have hx16 : (MachineRegs.ofState s').x16 = rb.x3 := envMatch_read_x hM (i := 16) (idx := 0) rfl he0
      have hx0 : (MachineRegs.ofState s').x0 = rb.x0 := envMatch_read_x hM (i := 0) (idx := 2) rfl he2
      have hx1 : (MachineRegs.ofState s').x1 = rb.x1 := envMatch_read_x hM (i := 1) (idx := 3) rfl he3
      have hx2 : (MachineRegs.ofState s').x2 = rb.x2 := envMatch_read_x hM (i := 2) (idx := 4) rfl he4
      refine Entails.trans ?_ (L0Machine.wpAtEff_refl arm64L0Machine)
      dsimp only [finalPost, base]
      refine Entails.trans (by sep_perm : _ ⊢
        (regsOwn (MachineRegs.ofState s') ∗
          (StackBelow (sp0 - 48#64) (cap - 48) ∗ ptsToUninit (sp0 - 48#64) 48)) ∗
        tpidrOwn .discarded tp) ?_
      rw [hFreeEq]
      refine sepConj_mono_left _ ?_
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
      exact pure_sepConj_intro_left ⟨hSpEq, hx0, hx1, hx2, hx16⟩ (Entails.refl _))
    s0 env0 []
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp ∗
        ptsTo (sp0 + intToBv64 (-48)) .full (leBytes64 rb0.x29) ∗
        ptsTo (sp0 + intToBv64 (-40)) .full (leBytes64 rb0.x30) ∗
        ptsTo (sp0 + intToBv64 (-32)) .full (leBytes64 rb0.x19) ∗
        ptsTo (sp0 + intToBv64 (-24)) .full (leBytes64 rb0.x20) ∗
        ptsTo (sp0 + intToBv64 (-16)) .full (leBytes64 rb0.x21)) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs0.withSpOffset lsmEpi2St0.spOffset)
        lsmEpi2St0.locMap lsmEpi2St0.savedMap lsmEpi2St0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) = (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        lsmEpi2St0.locMap env0 s0 := by
      intro l v hLook
      simp only [lsmEpi2St0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 0) = .int .w64 (MachineRegs.ofState s0).x0 := rfl
        rw [hx, hRb0]; rfl
      · split at hLook
        · rename_i heq; subst heq; cases hLook
          have hx : Arm64Loc.readLoc s0 (.x 1) = .int .w64 (MachineRegs.ofState s0).x1 := rfl
          rw [hx, hRb0]; rfl
        · split at hLook
          · rename_i heq; subst heq; cases hLook
            have hx : Arm64Loc.readLoc s0 (.x 2) = .int .w64 (MachineRegs.ofState s0).x2 := rfl
            rw [hx, hRb0]; rfl
          · split at hLook
            · rename_i heq; subst heq; cases hLook
              have hx : Arm64Loc.readLoc s0 (.x 3) = .int .w64 (MachineRegs.ofState s0).x3 := rfl
              rw [hx, hRb0]; rfl
            · cases hLook
    have hSpEq : s0.sp = (fs0.withSpOffset lsmEpi2St0.spOffset).currentSp := by
      rw [hSp0, hrbSp]; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, lsmEpi2St0, intToBv64]
      bv_omega
    have hPresAndRet :
        (ptsTo (sp0 + intToBv64 (-48)) .full (leBytes64 rb0.x29) ∗
          ptsTo (sp0 + intToBv64 (-40)) .full (leBytes64 rb0.x30) ∗
          ptsTo (sp0 + intToBv64 (-32)) .full (leBytes64 rb0.x19) ∗
          ptsTo (sp0 + intToBv64 (-24)) .full (leBytes64 rb0.x20) ∗
          ptsTo (sp0 + intToBv64 (-16)) .full (leBytes64 rb0.x21)) ⊢
        PreservedMap.interp arm64L0Machine (fs0.withSpOffset lsmEpi2St0.spOffset)
          lsmEpi2St0.savedMap s0 ∗
        retAddrRes arm64L0Machine cc6_1 (fs0.withSpOffset lsmEpi2St0.spOffset)
          lsmEpi2St0.retState s0 := by
      simp only [lsmEpi2St0, lsmSavedSpilled, PreservedMap.interp, PreservedMap.entryRes,
        retAddrRes, cc6_1, aapcs64CallConv, arm64L0Machine, fs0, FrameState.withSpOffset,
        savedFn, Val.encodeLE]
      change _ ⊢ (ptsTo (sp0 + intToBv64 (-32)) .full (leBytes64 rb0.x19) ∗
        ptsTo (sp0 + intToBv64 (-24)) .full (leBytes64 rb0.x20) ∗
        ptsTo (sp0 + intToBv64 (-16)) .full (leBytes64 rb0.x21) ∗
        ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗
        ptsTo (sp0 + intToBv64 (-48)) .full (leBytes64 rb0.x29) ∗
        ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ emp) ∗
        ptsTo (sp0 + intToBv64 (-40)) .full (leBytes64 rb0.x30)
      have hPure : emp ⊢
          (⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗
            ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝) := by
        repeat' (refine Entails.trans (by sep_perm : emp ⊢ emp ∗ emp) (sepConj_mono (pure_intro trivial) ?_))
        exact pure_intro trivial
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (sp0 + intToBv64 (-48)) .full (leBytes64 rb0.x29) ∗
            ptsTo (sp0 + intToBv64 (-40)) .full (leBytes64 rb0.x30) ∗
            ptsTo (sp0 + intToBv64 (-32)) .full (leBytes64 rb0.x19) ∗
            ptsTo (sp0 + intToBv64 (-24)) .full (leBytes64 rb0.x20) ∗
            ptsTo (sp0 + intToBv64 (-16)) .full (leBytes64 rb0.x21)) ∗ emp) ?_
      refine Entails.trans (sepConj_mono_right _ hPure) ?_
      sep_perm
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗
      (ptsTo (sp0 + intToBv64 (-48)) .full (leBytes64 rb0.x29) ∗
        ptsTo (sp0 + intToBv64 (-40)) .full (leBytes64 rb0.x30) ∗
        ptsTo (sp0 + intToBv64 (-32)) .full (leBytes64 rb0.x19) ∗
        ptsTo (sp0 + intToBv64 (-24)) .full (leBytes64 rb0.x20) ∗
        ptsTo (sp0 + intToBv64 (-16)) .full (leBytes64 rb0.x21))) ?_
    rw [hStOwn]
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hPresAndRet)
  refine Entails.trans ?_ hSeg
  dsimp only [freeSlotsRes, lsmSavedFrame]
  refine Entails.trans (by sep_perm : _ ⊢
      (effErased ∗ CodeAtomLoaded libc_start_mainAtom pl) ∗
      (regsOwn rb ∗ tpidrOwn .discarded tp ∗
        ptsTo (sp0 + intToBv64 (-48)) .full (leBytes64 rb0.x29) ∗
        ptsTo (sp0 + intToBv64 (-40)) .full (leBytes64 rb0.x30) ∗
        ptsTo (sp0 + intToBv64 (-32)) .full (leBytes64 rb0.x19) ∗
        ptsTo (sp0 + intToBv64 (-24)) .full (leBytes64 rb0.x20) ∗
        ptsTo (sp0 + intToBv64 (-16)) .full (leBytes64 rb0.x21)) ∗
      emp ∗
      (StackBelow (sp0 - 48#64) (cap - 48) ∗ ptsToUninit (sp0 + intToBv64 (-8)) 8)) ?_
  exact sepConj_mono (mk_l1Ctx_eff _) (sepConj_mono hEntryRel (sepConj_mono (Entails.refl _) hWp))

public section

/-- V4 lowering of the 9-instruction post-`__init_libc` epilogue of `libc_start_mainAtom`
    (`+0x2c..+0x4c`), restoring the 48-byte stack frame into `StackBelow sp0 cap` and resolving
    `x16 = pl.atomAddr libc_start_main_stage2Atom.id` before `br x16`. -/
theorem libc_start_main_epilogue_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (sp0 : BitVec 64) (rb0 rb1 : MachineRegs) (cap : Nat)
    (hsp0 : sp0.toNat % 16 = 0) (hspBound : 48 ≤ sp0.toNat) (hcap : 48 ≤ cap)
    (hrb1Sp : rb1.sp = sp0 - 48#64) :
    Reaches onExit (pl.atomAddr libc_start_mainAtom.id + 0x2c#64)
      (CodeAtomLoaded libc_start_mainAtom pl ∗ regsOwn rb1 ∗
        StackBelow (sp0 - 48#64) (cap - 48) ∗ lsmSavedFrame sp0 rb0)
      (fun pc' =>
        ⌜pc' = pl.atomAddr libc_start_mainAtom.id + 0x50#64⌝ ∗
        ∃ₛ rb2 : MachineRegs,
          ⌜rb2.sp = sp0 ∧
            rb2.x0 = rb1.x21 ∧
            rb2.x1 = BitVec.zeroExtend 64 (rb1.x20.truncate 32) ∧
            rb2.x2 = rb1.x19 ∧
            rb2.x16 = pl.atomAddr libc_start_main_stage2Atom.id⌝ ∗
          regsOwn rb2 ∗ StackBelow sp0 cap) := by
  have hsp1 : rb1.sp.toNat % 16 = 0 := by
    rw [hrb1Sp]; bv_omega
  let F1 := CodeAtomLoaded libc_start_mainAtom pl ∗
    StackBelow (sp0 - 48#64) (cap - 48) ∗ lsmSavedFrame sp0 rb0
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_start_mainAtom pl ∗ regsOwn rb1) ∗ F1)
    (by
      dsimp only [F1]
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
      sep_perm)
    (Reaches.bind (Reaches.frame F1 (lsm_epi1_reaches_v4 pl rb1 hsp1)) fun pc1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr libc_start_mainAtom.id + 0x38#64⌝ ∗
      ((∃ₛ rbMid : MachineRegs,
        ⌜rbMid.sp = rb1.sp ∧ rbMid.x0 = rb1.x21 ∧
          rbMid.x1 = BitVec.zeroExtend 64 (rb1.x20.truncate 32) ∧ rbMid.x2 = rb1.x19⌝ ∗
        regsOwn rbMid) ∗ F1))
    (by sep_perm)
    (Reaches.pure_left fun hpc1 => ?_)
  subst hpc1
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
    (Reaches.exists_left fun rbMid => ?_)
  refine Reaches.mono_pre (by dsimp only [F1]; sep_perm : _ ⊢
      ⌜rbMid.sp = rb1.sp ∧ rbMid.x0 = rb1.x21 ∧
        rbMid.x1 = BitVec.zeroExtend 64 (rb1.x20.truncate 32) ∧ rbMid.x2 = rb1.x19⌝ ∗
      (CodeAtomLoaded libc_start_mainAtom pl ∗ regsOwn rbMid ∗
        (StackBelow (sp0 - 48#64) (cap - 48) ∗ lsmSavedFrame sp0 rb0)))
    (Reaches.pure_left fun ⟨hMidSp, hMidX0, hMidX1, hMidX2⟩ => ?_)
  -- Step `+0x38..+0x3c`: `adrp+add x3, libc_start_main_stage2Atom`
  have hpair : relaxableAdrpAddAt libc_start_mainAtom 0x38 =
      some (3#32, { offset := 0x38, kind := .adrpHi21,
                    target := .atom libc_start_main_stage2Atom.id 0, addend := 0 }) := by decide
  refine step_atom_adrpAdd (atom := libc_start_mainAtom) (pl := pl) (off := 0x38)
    (Entails.refl _) hpair (by decide) ?_
  have hPc40 : pl.atomAddr libc_start_mainAtom.id + BitVec.ofNat 64 0x38 + 8#64 =
      pl.atomAddr libc_start_mainAtom.id + 0x40#64 := by bv_omega
  rw [hPc40]
  let rbAdrp := rbMid.writeReg64 (Reg.fromZRBits ((3#32).setWidth 5))
    (pl.resolveTarget (.atom libc_start_main_stage2Atom.id 0) 0)
  have hAdrpSp : rbAdrp.sp = sp0 - 48#64 := by
    change rbMid.sp = _; rw [hMidSp, hrb1Sp]
  have hAdrpX0 : rbAdrp.x0 = rb1.x21 := by change rbMid.x0 = _; exact hMidX0
  have hAdrpX1 : rbAdrp.x1 = BitVec.zeroExtend 64 (rb1.x20.truncate 32) := by change rbMid.x1 = _; exact hMidX1
  have hAdrpX2 : rbAdrp.x2 = rb1.x19 := by change rbMid.x2 = _; exact hMidX2
  have hAdrpX3 : rbAdrp.x3 = pl.atomAddr libc_start_main_stage2Atom.id := by
    simp [rbAdrp, Reg.fromZRBits, MachineRegs.writeReg64, MachineRegs.writeGpr,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  refine Reaches.conseq (by sep_perm) (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb2 =>
    pure_sepConj_elim_left fun ⟨h2Sp, h2X0, h2X1, h2X2, h2X16⟩ =>
      pure_sepConj_intro_left ⟨h2Sp, h2X0.trans hAdrpX0, h2X1.trans hAdrpX1, h2X2.trans hAdrpX2,
        h2X16.trans hAdrpX3⟩ (Entails.refl _)))
    (lsm_epi2_reaches_v4 pl sp0 rb0 rbAdrp cap hsp0 hspBound hcap hAdrpSp)

/-- V4 lowering of the 9-instruction body of `start_cAtom` (`+0x00..+0x20`: `mov x2, x0`, 3×
    interleaved GOT loads for `_fini`/`_init`/`main`, `mov x5, #0`, `ldr x1, [x2], #8`),
    stopping at `+0x24` before `b __libc_start_main` and discharging `tpidrOwn` via
    `reaches_elim_tpidr_discarded`. -/
theorem start_c_body_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) (argcVal : BitVec 64)
    (hx0 : rb.x0 = rb.sp) (hsp : rb.sp.toNat % 16 = 0) :
    Reaches onExit (pl.atomAddr start_cAtom.id)
      ((CodeAtomLoaded start_cAtom pl ∗
        GotSlotFrozen pl (.sym "_fini" true) ∗
        GotSlotFrozen pl (.sym "_init" true) ∗
        GotSlotFrozen pl (.sym "main" false)) ∗
        regsOwn rb ∗ ptsToU64 rb.sp .discarded argcVal)
      (fun pc' =>
        ⌜pc' = pl.atomAddr start_cAtom.id + 0x24#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = rb.sp ∧
            rb1.x0 = pl.symAddr "main" ∧
            rb1.x1 = argcVal ∧
            rb1.x2 = rb.sp + 8#64 ∧
            rb1.x3 = pl.targetBase (.sym "_init" true) ∧
            rb1.x4 = pl.targetBase (.sym "_fini" true) ∧
            rb1.x5 = 0#64⌝ ∗
          regsOwn rb1 ∗ ptsToU64 rb.sp .discarded argcVal) := by
  let ctxSC : SepProp :=
    CodeAtomLoaded start_cAtom pl ∗
    GotSlotFrozen pl (.sym "_fini" true) ∗
    GotSlotFrozen pl (.sym "_init" true) ∗
    GotSlotFrozen pl (.sym "main" false)
  let base := pl.atomAddr start_cAtom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x24#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜rb1.sp = rb.sp ∧
        rb1.x0 = pl.symAddr "main" ∧
        rb1.x1 = argcVal ∧
        rb1.x2 = rb.sp + 8#64 ∧
        rb1.x3 = pl.targetBase (.sym "_init" true) ∧
        rb1.x4 = pl.targetBase (.sym "_fini" true) ∧
        rb1.x5 = 0#64⌝ ∗
      regsOwn rb1 ∗ ptsToU64 rb.sp .discarded argcVal
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  have hPc0 : pl.atomAddr start_cAtom.id =
      pl.atomAddr start_cAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hPc0]
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let symFn : SymId → BitVec 64 := fun
    | 10 => pl.targetBase (.sym "_fini" true)
    | 11 => Arm64.Obj.pageOf (pl.gotSlot (.sym "_fini" true))
    | 12 => pl.targetBase (.sym "_init" true)
    | 13 => Arm64.Obj.pageOf (pl.gotSlot (.sym "_init" true))
    | 14 => pl.targetBase (.sym "main" false)
    | 15 => Arm64.Obj.pageOf (pl.gotSlot (.sym "main" false))
    | _ => 0#64
  let envCtx0 := Arm64EnvCtx.empty symFn
  let env0 : List Val := [.int .w64 rb.sp]
  let k : List Val → SepProp := fun env' =>
    ⌜envGet env' 0 = .int .w64 argcVal ∧
      envGet env' 1 = .int .w64 (rb.sp + 8#64) ∧
      envGet env' 3 = .int .w64 (pl.symAddr "main") ∧
      envGet env' 6 = .int .w64 (pl.targetBase (.sym "_init" true)) ∧
      envGet env' 9 = .int .w64 0#64 ∧
      envGet env' 10 = .int .w64 (pl.targetBase (.sym "_fini" true))⌝ ∗
    ptsToU64 rb.sp .discarded argcVal
  have hWp : ptsToU64 rb.sp .discarded argcVal ⊢
      wpOps arm64V4Arch .erased envCtx0 { tlsBase := tp } fs0.ab (fun out _ => onExit out)
        startCBodyOps env0 k := by
    dsimp only [startCBodyOps, startC_l1, env0, k]
    wp_erased_pure
    refine wpOps_assert_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_
    wp_erased_pure
    refine wpOps_assert_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_
    wp_erased_pure
    refine wpOps_assert_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo rb.sp .discarded (leBytes64 argcVal) ∗ emp) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (by simp [envGet, BitVec.zero_or]) (by simp [leBytes64]) ?_
    rw [val_decodeLE_w64]
    simp only [wpOps, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, BitVec.zero_or, envCtx0, Arm64EnvCtx.empty, symFn]
    change (ptsToU64 rb.sp .discarded argcVal ∗ emp) ⊢ _
    refine Entails.trans (by sep_perm : (ptsToU64 rb.sp .discarded argcVal ∗ emp) ⊢
        ptsToU64 rb.sp .discarded argcVal) ?_
    refine pure_sepConj_intro_left ⟨trivial, trivial, ?_, ?_, trivial, ?_⟩ (Entails.refl _)
    · rfl
    · rfl
    · rfl
  have hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ startC_hints.gotRefs →
      envCtx0.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx0.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctxSC ⊢ GotSlotFrozen pl desc.target) := by
    intro desc hMem
    simp only [startC_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact ⟨rfl, rfl, Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)⟩
    · exact ⟨rfl, rfl, Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))⟩
    · exact ⟨rfl, rfl, Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))⟩
  have hSeg := checkStraightSeg_sound (atom := start_cAtom) (pl := pl)
    (ctx := ctxSC) (cc := cc1_1) (hints := startC_hints) (localBaseOff? := none)
    (endOff := 0x24) (stEnd := startCBodyStEnd) (freeSlotsEnd := [])
    (onExit := onExit) (envCtx := envCtx0) (tp := tp) (fs := fs0) (k := k)
    (cont := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp)
    (by decide) (sepConj_elim_left _ _) hsp (fun _ h => by cases h) (savedTy_of_state s0)
    hGotRefs
    9 0 startCBodySt0 [] startCBodyOps startCBody_cert
    (fun s' env' tr' => by
      rw [l1StepRel_unpack_local]
      dsimp only [freeSlotsRes, k]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc startCBodyStEnd.locMap env' s' ∧
          s'.sp = (fs0.withSpOffset startCBodyStEnd.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
        ⌜envGet env' 0 = .int .w64 argcVal ∧
          envGet env' 1 = .int .w64 (rb.sp + 8#64) ∧
          envGet env' 3 = .int .w64 (pl.symAddr "main") ∧
          envGet env' 6 = .int .w64 (pl.targetBase (.sym "_init" true)) ∧
          envGet env' 9 = .int .w64 0#64 ∧
          envGet env' 10 = .int .w64 (pl.targetBase (.sym "_fini" true))⌝ ∗
        (regsOwn (MachineRegs.ofState s') ∗ ptsToU64 rb.sp .discarded argcVal ∗
          tpidrOwn .discarded s'.tpidrEl0) ∗
        (l1Ctx arm64L0Machine .erased (effErased ∗ ctxSC) ∗
          arm64L0Machine.leakRes .erased tr' ∗
          PreservedMap.interp arm64L0Machine (fs0.withSpOffset startCBodyStEnd.spOffset)
            startCBodyStEnd.savedMap s' ∗
          retAddrRes arm64L0Machine cc1_1 (fs0.withSpOffset startCBodyStEnd.spOffset)
            startCBodyStEnd.retState s' ∗ emp)) ?_
      refine pure_sepConj_elim_left fun ⟨hM, hSp', hTp'⟩ =>
        pure_sepConj_elim_left fun ⟨he0, he1, he3, he6, he9, he10⟩ => ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      rw [hTp']
      have hSpEq : (MachineRegs.ofState s').sp = rb.sp := by
        change s'.sp = _; rw [hSp']; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, startCBodyStEnd, intToBv64]
      have hx1 : (MachineRegs.ofState s').x1 = argcVal := envMatch_read_x hM (i := 1) (idx := 0) rfl he0
      have hx2 : (MachineRegs.ofState s').x2 = rb.sp + 8#64 := envMatch_read_x hM (i := 2) (idx := 1) rfl he1
      have hx0' : (MachineRegs.ofState s').x0 = pl.symAddr "main" := envMatch_read_x hM (i := 0) (idx := 3) rfl he3
      have hx3 : (MachineRegs.ofState s').x3 = pl.targetBase (.sym "_init" true) :=
        envMatch_read_x hM (i := 3) (idx := 6) rfl he6
      have hx5 : (MachineRegs.ofState s').x5 = 0#64 := envMatch_read_x hM (i := 5) (idx := 9) rfl he9
      have hx4 : (MachineRegs.ofState s').x4 = pl.targetBase (.sym "_fini" true) :=
        envMatch_read_x hM (i := 4) (idx := 10) rfl he10
      refine Entails.trans ?_ (L0Machine.wpAtEff_refl arm64L0Machine)
      dsimp only [finalPost, base]
      refine Entails.trans (by sep_perm : _ ⊢
        (regsOwn (MachineRegs.ofState s') ∗ ptsToU64 rb.sp .discarded argcVal) ∗
        tpidrOwn .discarded tp) ?_
      refine sepConj_mono_left _ ?_
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
      exact pure_sepConj_intro_left ⟨hSpEq, hx0', hx1, hx2, hx3, hx4, hx5⟩ (Entails.refl _))
    s0 env0 []
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc1_1 (fs0.withSpOffset startCBodySt0.spOffset)
        startCBodySt0.locMap startCBodySt0.savedMap startCBodySt0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) = (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc1_1 (fs0.withSpOffset startCBodySt0.spOffset)
        startCBodySt0.retState s0 := by
      unfold retAddrRes
      simp only [startCBodySt0, cc1_1, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0,
        FrameState.withSpOffset]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        startCBodySt0.locMap env0 s0 := by
      intro l v hLook
      simp only [startCBodySt0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 0) = .int .w64 (MachineRegs.ofState s0).x0 := rfl
        rw [hx, hRb0, hx0]; rfl
      · cases hLook
    have hSpEq : s0.sp = (fs0.withSpOffset startCBodySt0.spOffset).currentSp := by
      rw [hSp0]; simp [fs0, FrameState.withSpOffset, FrameState.currentSp, startCBodySt0, intToBv64]
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (mk_pres_inReg _ s0 rfl) hRet))
  refine Entails.trans ?_ hSeg
  dsimp only [freeSlotsRes]
  refine Entails.trans (by dsimp only [ctxSC]; sep_perm : _ ⊢
      (effErased ∗ ctxSC) ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗
      ptsToU64 rb.sp .discarded argcVal) ?_
  exact sepConj_mono (mk_l1Ctx_eff _) (sepConj_mono hEntryRel (sepConj_mono (Entails.refl _) hWp))

/-- Lowering of the 6-instruction non-ABI CRT entry body of `startAtom` (`+0x00..+0x14`:
    `mov x29, #0; mov x30, #0; mov x0, sp; adrp+add x1, _DYNAMIC; and sp, x0, #-16`),
    stopping at `+0x18` before `b _start_c`. -/
theorem start_body_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (CodeAtomLoaded startAtom pl ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr startAtom.id + 0x18#64⌝ ∗
        ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = rb.sp ∧ rb1.x0 = rb.sp⌝ ∗ regsOwn rb1) := by
  have hpc0 : pl.atomAddr startAtom.id = pl.atomAddr startAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  refine Reaches.mono_pre (P' := CodeAtomLoaded startAtom pl ∗ regsOwn rb ∗ emp) (by sep_perm) ?_
  -- `+0x00`: `mov x29, #0`
  let rb1 : MachineRegs := { rb with x29 := 0#64 }
  have hpc4 : pl.atomAddr startAtom.id + BitVec.ofNat 64 0 + 4#64 =
      pl.atomAddr startAtom.id + BitVec.ofNat 64 4 := by bv_omega
  refine step_atom_pure_noReloc (atom := startAtom) (pl := pl) (off := 0)
    (Entails.refl _) (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE startAtom.bytes 0) =
      some (.moveWide .W64 .MOVZ (.gpr 29#5) 0#16 0))
    (by
      change some (pl.atomAddr startAtom.id + BitVec.ofNat 64 0 + 4#64,
        rb.writeReg64 (.gpr 29#5) 0#64) = some (pl.atomAddr startAtom.id + BitVec.ofNat 64 4, rb1)
      rw [hpc4]; rfl) ?_
  -- `+0x04`: `mov x30, #0`
  let rb2 : MachineRegs := { rb1 with x30 := 0#64 }
  have hpc8 : pl.atomAddr startAtom.id + BitVec.ofNat 64 4 + 4#64 =
      pl.atomAddr startAtom.id + BitVec.ofNat 64 8 := by bv_omega
  refine step_atom_pure_noReloc (atom := startAtom) (pl := pl) (off := 4)
    (Entails.refl _) (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE startAtom.bytes 4) =
      some (.moveWide .W64 .MOVZ (.gpr 30#5) 0#16 0))
    (by
      change some (pl.atomAddr startAtom.id + BitVec.ofNat 64 4 + 4#64,
        rb1.writeReg64 (.gpr 30#5) 0#64) = some (pl.atomAddr startAtom.id + BitVec.ofNat 64 8, rb2)
      rw [hpc8]; rfl) ?_
  -- `+0x08`: `mov x0, sp`
  let rb3 : MachineRegs := { rb2 with x0 := rb.sp }
  have hpc12 : pl.atomAddr startAtom.id + BitVec.ofNat 64 8 + 4#64 =
      pl.atomAddr startAtom.id + BitVec.ofNat 64 12 := by bv_omega
  refine step_atom_pure_noReloc (atom := startAtom) (pl := pl) (off := 8)
    (Entails.refl _) (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE startAtom.bytes 8) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0#12 false))
    (by
      change some (pl.atomAddr startAtom.id + BitVec.ofNat 64 8 + 4#64,
        rb2.writeReg64 (.gpr 0#5) (rb2.sp + 0#64)) = some (pl.atomAddr startAtom.id + BitVec.ofNat 64 12, rb3)
      rw [hpc12, BitVec.add_zero]; rfl) ?_
  -- `+0x0c..+0x10`: `adrp+add x1, _DYNAMIC`
  have hpair : relaxableAdrpAddAt startAtom 0x0c =
      some (1#32, { offset := 0x0c, kind := .adrpHi21,
                    target := .sym "_DYNAMIC" true, addend := 0 }) := by decide
  refine step_atom_adrpAdd (atom := startAtom) (pl := pl) (off := 0x0c)
    (Entails.refl _) hpair (by decide) ?_
  have hpc20 : pl.atomAddr startAtom.id + BitVec.ofNat 64 0x0c + 8#64 =
      pl.atomAddr startAtom.id + BitVec.ofNat 64 0x14 := by bv_omega
  rw [hpc20]
  -- `+0x14`: `and sp, x0, #-16`
  let rb4 := rb3.writeReg64 (Reg.fromZRBits ((1#32).setWidth 5))
    (pl.resolveTarget (.sym "_DYNAMIC" true) 0)
  let rb5 : MachineRegs := { rb4 with sp := rb.sp }
  have hpc24 : pl.atomAddr startAtom.id + BitVec.ofNat 64 0x14 + 4#64 =
      pl.atomAddr startAtom.id + 0x18#64 := by bv_omega
  have hAndSp : rb4.x0 &&& 0xfffffffffffffff0#64 = rb.sp := by
    change rb.sp &&& 0xfffffffffffffff0#64 = rb.sp
    exact ElfInitCore.sp_and_neg16_eq_self hsp
  refine step_atom_pure_noReloc (atom := startAtom) (pl := pl) (off := 0x14)
    (Entails.refl _) (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE startAtom.bytes 0x14) =
      some (.logicalImm .W64 .AND .sp (.gpr 0#5) 0xfffffffffffffff0#64))
    (by
      change some (pl.atomAddr startAtom.id + BitVec.ofNat 64 0x14 + 4#64,
        rb4.writeReg64 .sp (rb4.x0 &&& 0xfffffffffffffff0#64)) =
        some (pl.atomAddr startAtom.id + 0x18#64, rb5)
      rw [hpc24, hAndSp]; rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left (by bv_omega) ?_
  refine Entails.trans (by sep_perm : (CodeAtomLoaded startAtom pl ∗ regsOwn rb5 ∗ emp) ⊢
      regsOwn rb5 ∗ CodeAtomLoaded startAtom pl) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans ?_ (sepExists_intro _ rb5)
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

end -- public section

end VerifiedLibraries.MuslRust.V4
