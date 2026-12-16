/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers
public import VerifiedLibraries.RustStd.Generated.Io.StdoutLockWriteAllV4

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## `<StdoutLock as Write>::write_all` -/

private theorem lockWriteAllBounded_l2_allocas :
    lockWriteAllBounded_l2.allocas = lockWriteAllBounded_l1.allocas := rfl

public theorem lockWriteAllBounded_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom pl)
    (hVen_mr : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0x34 = none)
    (hVen_mc1 : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0x74 = none)
    (hVen_fl : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0x84 = none)
    (hVen_mc2 : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0xdc = none)
    (hVen_uw : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0xf0 = none)
    (hVen_mc3 : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0x13c = none)
    (hCallMr : ∀ spec, envCtx.calls 0 (ccId_gpr 3 2) spec →
      pl.isUndefWeakTarget (.sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr") (V4CallSpec.toCallSpec (CallSig.c 3 2 16 .sysv) spec))
    (hCallMc : ∀ spec, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "memcpy" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallFlush : ∀ spec, envCtx.calls 2 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id) (V4CallSpec.toCallSpec (CallSig.c 1 1 144 .sysv) spec))
    (hCallUw : ∀ spec, envCtx.calls 3 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id) (V4CallSpec.toCallSpec (CallSig.c 2 1 144 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id) ctx envCtx
      cc3_1 208 .sysv lockWriteAllBounded_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom lockWriteAllBounded_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom lockWriteAllBounded_hints pl
        [0x34, 0x74, 0x84, 0xdc, 0xf0, 0x13c] (by decide)
        (by
          intro off hoff
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hVen_mr
          · exact hVen_mc1
          · exact hVen_fl
          · exact hVen_mc2
          · exact hVen_uw
          · exact hVen_mc3))
  let cs : Arm64AtomCalleeDesc → Nat := fun d => match d.sym with | 0 => 16 | 3 => 144 | _ => d.stackNeed
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id) ctx envCtx
      cc3_1 (lockWriteAllBounded_hints.frameSize + 144) .sysv lockWriteAllBounded_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom pl ctx
      rustStdCallConvTable cc3_1 lockWriteAllBounded_hints lockWriteAllBounded_l1 envCtx 144 cs
      rfl (fun _ h => h) (by decide) hCode hVen lockWriteAllBounded_cert1
      (by
        intro d hd
        simp only [lockWriteAllBounded_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [lockWriteAllBounded_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> dsimp only [cs] at hcc hsig hcall ⊢
        · have hccEq : calleeCc = cc3_2 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 2 16 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_2 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr" false) 0 = pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallMr spec hcall
        · have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallMc spec hcall
        · have hccEq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 1 1 144 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc1_1 _ _))
          subst hsigEq
          refine ⟨rfl, ?_⟩
          have hEq : pl.resolveTarget (.atom { unit := "std", idx := 45 } 0) 0 = pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
          rw [hEq]; exact hCallFlush spec hcall
        · have hccEq : calleeCc = cc2_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 144 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc2_1 _ _))
          subst hsigEq
          refine ⟨rfl, ?_⟩
          have hEq : pl.resolveTarget (.atom { unit := "std", idx := 92 } 0) 0 = pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
          rw [hEq]; exact hCallUw spec hcall)
      (by intro d hd; simp [lockWriteAllBounded_hints] at hd)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      lockWriteAllBounded_l2 lockWriteAllBounded_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      lockWriteAllBounded_l1 lockWriteAllBounded_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      lockWriteAllBounded_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines lockWriteAllBounded_l2_allocas Entails.rfl hRef hL1

private theorem lockWriteAllFromEmpty_l2_allocas :
    lockWriteAllFromEmpty_l2.allocas = lockWriteAllFromEmpty_l1.allocas := rfl

public theorem lockWriteAllFromEmpty_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom pl)
    (hVen_mr : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0x34 = none)
    (hVen_mc2 : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0xdc = none)
    (hVen_uw : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0xf0 = none)
    (hVen_mc3 : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0x13c = none)
    (hVen_cold : pl.veneerAt rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id 0x184 = none)
    (hCallMr : ∀ spec, envCtx.calls 0 (ccId_gpr 3 2) spec →
      pl.isUndefWeakTarget (.sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr") (V4CallSpec.toCallSpec (CallSig.c 3 2 16 .sysv) spec))
    (hCallMc : ∀ spec, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "memcpy" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallUw : ∀ spec, envCtx.calls 3 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id) (V4CallSpec.toCallSpec (CallSig.c 2 1 144 .sysv) spec))
    (hCallWac : ∀ spec, envCtx.calls 4 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_") (V4CallSpec.toCallSpec (CallSig.c 3 1 192 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id) ctx envCtx
      cc3_1 256 .sysv lockWriteAllFromEmpty_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom lockWriteAllFromEmpty_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom lockWriteAllFromEmpty_hints pl
        [0x34, 0xdc, 0xf0, 0x13c, 0x184] (by decide)
        (by
          intro off hoff
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl | rfl | rfl
          · exact hVen_mr
          · exact hVen_mc2
          · exact hVen_uw
          · exact hVen_mc3
          · exact hVen_cold))
  let cs : Arm64AtomCalleeDesc → Nat := fun d => match d.sym with | 0 => 16 | 3 => 144 | 4 => 192 | _ => d.stackNeed
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom.id) ctx envCtx
      cc3_1 (lockWriteAllFromEmpty_hints.frameSize + 192) .sysv lockWriteAllFromEmpty_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom pl ctx
      rustStdCallConvTable cc3_1 lockWriteAllFromEmpty_hints lockWriteAllFromEmpty_l1 envCtx 192 cs
      rfl (fun _ h => h) (by decide) hCode hVen lockWriteAllFromEmpty_cert1
      (by
        intro d hd
        simp only [lockWriteAllFromEmpty_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [lockWriteAllFromEmpty_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> dsimp only [cs] at hcc hsig hcall ⊢
        · have hccEq : calleeCc = cc3_2 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 2 16 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_2 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr" false) 0 = pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallMr spec hcall
        · have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallMc spec hcall
        · have hccEq : calleeCc = cc2_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 144 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc2_1 _ _))
          subst hsigEq
          refine ⟨rfl, ?_⟩
          have hEq : pl.resolveTarget (.atom { unit := "std", idx := 92 } 0) 0 = pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
          rw [hEq]; exact hCallUw spec hcall
        · have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 192 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_" false) 0 = pl.symAddr "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallWac spec hcall)
      (by intro d hd; simp [lockWriteAllFromEmpty_hints] at hd)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      lockWriteAllFromEmpty_l2 lockWriteAllFromEmpty_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      lockWriteAllFromEmpty_l1 lockWriteAllFromEmpty_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      lockWriteAllFromEmpty_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines lockWriteAllFromEmpty_l2_allocas Entails.rfl hRef hL1

end VerifiedLibraries.RustStd
