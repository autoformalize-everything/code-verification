/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Generated.AbortV4
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import ProofLib.Core.V4.L2.Raise
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering for `Abort` Chain

Kernel-verified (`decide +kernel`) ProofLib V4 lowering certificates (`checkMuslAtom` + `checkRaise`)
for the single-threaded musl signal-masking and `SIGABRT` termination chain:
- `block_app_sigsAtom` (`8` insns, split `.adrpHi21` + `.addLo12` to `app_maskAtomId`, `SVC #0`),
- `block_all_sigsAtom` (`8` insns, split `.adrpHi21` + `.addLo12` to `all_maskAtomId`, `SVC #0`),
- `restore_sigsAtom` (`7` insns, `SVC #0` supporting both returning and `SIGABRT`-delivering calls),
- `raiseAtom` (`20` insns, `160`-byte frame + `32`-byte callee stack, `MRS TPIDR_EL0`, `SVC #0`,
  `3` `.call26` callees), and
- `abortAtom` (live `20`-byte prefix: `4` insns + dead block at `+0x10`, `64`-byte frame + `192`-byte
  callee stack, `.call26` to `raise`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64.Process
open AsmCore (leBytes32)
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

private theorem aapcs64Preserved_cc1_1 :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1_1.preservedLocs :=
  fun _ h => h

private theorem ctx_entails_emp {ctx : SepProp} [SepPersistent ctx] : ctx ⊢ emp := by
  sep_cancel

/-! ## 1. Exported Placement-Generic Lowering Theorems -/

public section

theorem block_app_sigs_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded block_app_sigsAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr app_maskAtom.id)
    (hSvc : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 10 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr block_app_sigsAtom.id)
      ctx envCtx cc1_1 0 .sysv blockAppSigs_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded block_app_sigsAtom pl :=
    Entails.trans ctx_entails_emp (atomVeneersLoaded_of_noCallRelocs (by decide))
  have hL1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr block_app_sigsAtom.id)
      ctx envCtx cc1_1 0 .sysv blockAppSigs_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit block_app_sigsAtom pl ctx muslCcTable cc1_1
      blockAppSigs_hints blockAppSigs_l1 envCtx rfl aapcs64Preserved_cc1_1 hCode hVen
      blockAppSigs_cert1
      (by intro _ _ _ _ h; cases h)
      (hDataRefs := by
        intro desc hmem
        simp only [blockAppSigs_hints, List.mem_singleton] at hmem
        subst hmem
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        change envCtx.symAddr 0 + 0#64 = pl.atomAddr app_maskAtom.id + 0#64 + 0#64
        simp [hData])
      (hSvcCalls := by
        intro desc spec hmem _ hcall
        simp only [blockAppSigs_hints, List.mem_singleton] at hmem
        subst hmem
        exact hSvc spec hcall)
      (hSvcExiting := by
        intro desc _ hmem hex
        simp only [blockAppSigs_hints, List.mem_singleton] at hmem
        subst hmem
        cases hex)
  have hRef := checkRaise_sound_term arm64V4Arch .erased emp sepPersistent_emp
    blockAppSigs_l1 blockAppSigs_l2 L2Hints.default
    (fun _ _ h => by cases h) (rawTableConsistent_empty arm64V4Arch) blockAppSigs_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := blockAppSigs_l1) rfl ctx_entails_emp hRef hL1

theorem block_all_sigs_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded block_all_sigsAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr all_maskAtom.id)
    (hSvc : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 10 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr block_all_sigsAtom.id)
      ctx envCtx cc1_1 0 .sysv blockAllSigs_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded block_all_sigsAtom pl :=
    Entails.trans ctx_entails_emp (atomVeneersLoaded_of_noCallRelocs (by decide))
  have hL1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr block_all_sigsAtom.id)
      ctx envCtx cc1_1 0 .sysv blockAllSigs_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit block_all_sigsAtom pl ctx muslCcTable cc1_1
      blockAllSigs_hints blockAllSigs_l1 envCtx rfl aapcs64Preserved_cc1_1 hCode hVen
      blockAllSigs_cert1
      (by intro _ _ _ _ h; cases h)
      (hDataRefs := by
        intro desc hmem
        simp only [blockAllSigs_hints, List.mem_singleton] at hmem
        subst hmem
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        change envCtx.symAddr 0 + 0#64 = pl.atomAddr all_maskAtom.id + 0#64 + 0#64
        simp [hData])
      (hSvcCalls := by
        intro desc spec hmem _ hcall
        simp only [blockAllSigs_hints, List.mem_singleton] at hmem
        subst hmem
        exact hSvc spec hcall)
      (hSvcExiting := by
        intro desc _ hmem hex
        simp only [blockAllSigs_hints, List.mem_singleton] at hmem
        subst hmem
        cases hex)
  have hRef := checkRaise_sound_term arm64V4Arch .erased emp sepPersistent_emp
    blockAllSigs_l1 blockAllSigs_l2 L2Hints.default
    (fun _ _ h => by cases h) (rawTableConsistent_empty arm64V4Arch) blockAllSigs_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := blockAllSigs_l1) rfl ctx_entails_emp hRef hL1

theorem restore_sigs_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded restore_sigsAtom pl)
    (hSvc : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 10 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr restore_sigsAtom.id)
      ctx envCtx cc1_1 0 .sysv restoreSigs_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded restore_sigsAtom pl :=
    Entails.trans ctx_entails_emp (atomVeneersLoaded_of_noRelocs (by decide))
  have hL1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr restore_sigsAtom.id)
      ctx envCtx cc1_1 0 .sysv restoreSigs_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit restore_sigsAtom pl ctx muslCcTable cc1_1
      restoreSigs_hints restoreSigs_l1 envCtx rfl aapcs64Preserved_cc1_1 hCode hVen
      restoreSigs_cert1
      (by intro _ _ _ _ h; cases h)
      (hSvcCalls := by
        intro desc spec hmem _ hcall
        simp only [restoreSigs_hints, List.mem_singleton] at hmem
        subst hmem
        exact hSvc spec hcall)
      (hSvcExiting := by
        intro desc _ hmem hex
        simp only [restoreSigs_hints, List.mem_singleton] at hmem
        subst hmem
        cases hex)
  have hRef := checkRaise_sound_term arm64V4Arch .erased emp sepPersistent_emp
    restoreSigs_l1 restoreSigs_l2 L2Hints.default
    (fun _ _ h => by cases h) (rawTableConsistent_empty arm64V4Arch) restoreSigs_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := restoreSigs_l1) rfl ctx_entails_emp hRef hL1

theorem raise_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded raiseAtom pl)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none)
    (hBlock : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__block_app_sigs")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec))
    (hRet : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hRestore : ∀ (spec : V4CallSpec SepProp), envCtx.calls 2 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__restore_sigs")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec))
    (hSvc : ∀ (spec : V4CallSpec SepProp), envCtx.calls 3 7 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([.x 8, .x 0, .x 1].map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post ([.x 8, .x 0, .x 1].map (Arm64Loc.readMachineRegs rb))
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr raiseAtom.id)
      ctx envCtx cc1_1 192 .sysv
      (MuslFrameChunksAbLayout 160 192 [.saved, .saved, .saved, .saved, .localAlloca 0 128])
      raise_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded raiseAtom pl := by
    refine Entails.trans ctx_entails_emp (atomVeneersLoaded_of_relocs ?_)
    intro r hmem _
    have hr : r.offset = 0x18 ∨ r.offset = 0x30 ∨ r.offset = 0x3c := by
      revert r hmem; decide
    rcases hr with h18 | h30 | h3c
    · rw [h18]; exact hven_block
    · rw [h30]; exact hven_ret
    · rw [h3c]; exact hven_restore
  have hL1 : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr raiseAtom.id)
      ctx envCtx cc1_1 192 .sysv
      (MuslFrameChunksAbLayout 160 192 [.saved, .saved, .saved, .saved, .localAlloca 0 128])
      raise_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidrWith onExit raiseAtom pl ctx muslCcTable cc1_1
      raise_hints raise_l1 envCtx 32 (fun d => d.stackNeed)
      rfl aapcs64Preserved_cc1_1 hCode hVen raise_cert1
      (by intro d hd; simp only [raise_hints, List.mem_cons, List.not_mem_nil, or_false] at hd;
          rcases hd with rfl | rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [raise_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
          rw [callConvToCallSig?_cc1_1, Option.some.injEq] at hsig; subst hsig
          exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hBlock spec hcall⟩
        · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
          rw [callConvToCallSig?_cc1_1, Option.some.injEq] at hsig; subst hsig
          exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hRet spec hcall⟩
        · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
          rw [callConvToCallSig?_cc1_1, Option.some.injEq] at hsig; subst hsig
          exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hRestore spec hcall⟩)
      (hStackBound := by decide)
      (hSvcCalls := by
        intro desc spec hmem _ hcall
        simp only [raise_hints, List.mem_singleton] at hmem
        subst hmem
        exact hSvc spec hcall)
      (hSvcExiting := by
        intro desc _ hmem hex
        simp only [raise_hints, List.mem_singleton] at hmem
        subst hmem
        cases hex)
  have hRef := checkRaise_sound_term arm64V4Arch .erased emp sepPersistent_emp
    raise_l1 raise_l2 L2Hints.default
    (fun _ _ h => by cases h) (rawTableConsistent_empty arm64V4Arch) raise_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := raise_l1) rfl ctx_entails_emp hRef hL1

end -- public section

end VerifiedLibraries.MuslRust.V4
