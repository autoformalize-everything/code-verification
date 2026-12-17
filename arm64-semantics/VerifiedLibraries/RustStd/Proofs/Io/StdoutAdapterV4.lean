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
public import VerifiedLibraries.RustStd.Generated.Io.StdoutAdapterV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. `<Adapter<StdoutLock> as fmt::Write>::write_str` -/

@[expose] public def adapterWriteStrChunks : List FrameChunk :=
  [.localAlloca 0 16, .saved, .saved, .saved, .saved]

private theorem adapterWriteStr_l2_allocas : adapterWriteStr_l2.allocas = adapterWriteStr_l1.allocas := rfl

public theorem adapterWriteStr_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom pl)
    (hVen : pl.veneerAt
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id
      0x18 = none)
    (hCallWa : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" false) = false ∧
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 208 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id)
      ctx envCtx cc3_1 256 .sysv (FrameChunksAbLayout 48 adapterWriteStrChunks) adapterWriteStr_l2 := by
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom
      adapterWriteStr_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed _ _ _ [0x18] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; exact hVen))
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id)
      ctx envCtx cc3_1 (adapterWriteStr_hints.frameSize + 208) .sysv
      (FrameChunksAbLayout adapterWriteStr_hints.frameSize adapterWriteStr_hints.chunks) adapterWriteStr_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom
      pl ctx rustStdCallConvTable cc3_1 adapterWriteStr_hints adapterWriteStr_l1 envCtx 208 (fun d => d.stackNeed)
      rfl (fun _ h => h) (by decide) hCode hVenLive adapterWriteStr_cert1
      (by intro d hd; simp only [adapterWriteStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [adapterWriteStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; dsimp only at hcc hsig hcall ⊢
        have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 208 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
        subst hsigEq
        have hEq : pl.resolveTarget (.sym "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" false) 0 = pl.symAddr "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [hEq]; exact hCallWa spec hcall)
      (by intro d hd; simp [adapterWriteStr_hints] at hd)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      adapterWriteStr_l2 adapterWriteStr_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      adapterWriteStr_l1 adapterWriteStr_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      adapterWriteStr_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines adapterWriteStr_l2_allocas Entails.rfl hRef hL1

/-! ## 2. `<Adapter<StdoutLock> as fmt::Write>::write_char` -/

@[expose] public def adapterWriteCharChunks : List FrameChunk :=
  [.localAlloca 0 32, .saved, .saved, .saved, .saved]

private theorem adapterWriteChar_l2_allocas : adapterWriteChar_l2.allocas = adapterWriteChar_l1.allocas := rfl

public theorem adapterWriteChar_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom pl)
    (hVen : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id
      0x30 = none)
    (hCallWa : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" false) = false ∧
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 208 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id)
      ctx envCtx cc2_1 272 .sysv (FrameChunksAbLayout 64 adapterWriteCharChunks) adapterWriteChar_l2 := by
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom
      adapterWriteChar_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed _ _ _ [0x30] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; exact hVen))
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id)
      ctx envCtx cc2_1 (adapterWriteChar_hints.frameSize + 208) .sysv
      (FrameChunksAbLayout adapterWriteChar_hints.frameSize adapterWriteChar_hints.chunks) adapterWriteChar_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom
      pl ctx rustStdCallConvTable cc2_1 adapterWriteChar_hints adapterWriteChar_l1 envCtx 208 (fun d => d.stackNeed)
      rfl (fun _ h => h) (by decide) hCode hVenLive adapterWriteChar_cert1
      (by intro d hd; simp only [adapterWriteChar_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [adapterWriteChar_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; dsimp only at hcc hsig hcall ⊢
        have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 208 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
        subst hsigEq
        have hEq : pl.resolveTarget (.sym "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" false) 0 = pl.symAddr "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [hEq]; exact hCallWa spec hcall)
      (by intro d hd; simp [adapterWriteChar_hints] at hd)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      adapterWriteChar_l2 adapterWriteChar_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      adapterWriteChar_l1 adapterWriteChar_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      adapterWriteChar_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines adapterWriteChar_l2_allocas Entails.rfl hRef hL1

/-! ## 3. `<Adapter<StdoutLock> as fmt::Write>::write_fmt` -/

private theorem adapterWriteFmt_l2_allocas : adapterWriteFmt_l2.allocas = adapterWriteFmt_l1.allocas := rfl

public theorem adapterWriteFmt_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (innerNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom pl)
    (hVen : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id
      0x10 = none)
    (hSymVt : envCtx.symAddr 1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId)
    (hCallFmt : ∀ spec, envCtx.calls 0 (ccId_gpr 4 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
        (V4CallSpec.toCallSpec (CallSig.c 4 1 innerNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id)
      ctx envCtx cc3_1 innerNeed .sysv adapterWriteFmt_l2 := by
  have hVenAll : ctx ⊢ AtomLiveVeneersLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom
      adapterWriteFmt_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed _ _ _ [0x10] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; exact hVen))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id)
      ctx envCtx cc3_1 (adapterWriteFmt_hints.frameSize + innerNeed) .sysv adapterWriteFmt_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom
      pl ctx rustStdCallConvTable cc3_1 adapterWriteFmt_hints adapterWriteFmt_l1 envCtx innerNeed (fun _ => innerNeed)
      rfl (fun _ h => h) (by decide) hCode hVenAll adapterWriteFmt_cert1
      (by intro d _; exact Nat.le_refl innerNeed)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [adapterWriteFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; dsimp only at hcc hsig hcall ⊢
        have hccEq : calleeCc = cc4_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 4 1 innerNeed .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc4_1 _ _))
        subst hsigEq
        have hEq : pl.resolveTarget (.sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false) 0 = pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [hEq]; exact hCallFmt spec hcall)
      (by
        intro d hd
        simp only [adapterWriteFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; dsimp only
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hSymVt]
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      adapterWriteFmt_l2 adapterWriteFmt_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      adapterWriteFmt_l1 adapterWriteFmt_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      adapterWriteFmt_cert2
  rw [show adapterWriteFmt_hints.frameSize + innerNeed = innerNeed from Nat.zero_add innerNeed] at hL1
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines adapterWriteFmt_l2_allocas Entails.rfl hRef hL1

end VerifiedLibraries.RustStd
