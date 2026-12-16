/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmt
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.PrintV4
import VerifiedLibraries.RustStd.Proofs.Io.PrintV4Wp

/-!
# Parameterized `std::io::stdio::_print` (`Io.PrintBase`)

Layout-independent ProofLib V4 verification of `std::io::stdio::_print`
(`_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print`, `rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom`),
parameterized over `hfmt` (`coreFmtWriteTargetSpec`):

1. `stdio_print_ready_atom_ok` / `stdio_print_ready_sym_ok`: fast path when `STDOUT` is already
   initialized (`Once.state = 0#32` at `+56`).
2. `stdio_print_first_atom_ok` / `stdio_print_first_sym_ok`: cold-start path from uninitialized
   `RWDataAtomInit stdoutGlobalAtom pl` + `m.Heap`, running `OnceLock<Stdout>::initialize`
   (`stdout`) to allocate the 1024-byte `LineWriter` buffer and then formatting into `STDOUT`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd.Io.PrintV4 VerifiedLibraries.RustStd.Io.PrintV4Wp

abbrev stdioPrintAtom : CodeAtom := rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom
abbrev stdioPrintSym : String := "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print"

private theorem readArgs_cc2_0 (rb : MachineRegs) :
    readCallConvArgs cc2_0 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readRets_cc2_1 (rb' : MachineRegs) :
    readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] := rfl
private theorem readArgs_cc3_1 (rb : MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc3_1 (rb' : MachineRegs) :
    readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
private theorem readRets_cc0_0 (rb' : MachineRegs) :
    readCallConvRets cc0_0 rb' = [] := rfl

private theorem stdioPrintChunks_ab_align {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout 96 stdioPrintChunks ab) :
    (ab 0 + 16#64).toNat % 8 = 0 ∧ (ab 0 + 32#64).toNat % 8 = 0 := by
  rcases h with ⟨sp0, hsp16, rfl⟩
  have hab0 : frameChunksAb sp0 96 stdioPrintChunks 0 = sp0 + BitVec.ofInt 64 (-96) := rfl
  rw [hab0]
  have h96 : (BitVec.ofInt 64 (-96)).toNat = 2 ^ 64 - 96 := by decide
  have ha16 : (sp0 + BitVec.ofInt 64 (-96) + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h96]
    change ((sp0.toNat + (2 ^ 64 - 96)) % 2 ^ 64 + 16) % 2 ^ 64 % 8 = 0
    omega
  have ha32 : (sp0 + BitVec.ofInt 64 (-96) + 32#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h96]
    change ((sp0.toNat + (2 ^ 64 - 96)) % 2 ^ 64 + 32) % 2 ^ 64 % 8 = 0
    omega
  exact ⟨ha16, ha32⟩

private theorem abiCallOk_pure_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {P : Prop} {spec : AbiSpec}
    (h : P → AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ⌜P⌝ ∗ spec.pre rb
        post := spec.post } := by
  intro rb k hsp hle
  dsimp only at hle ⊢
  refine Reaches.mono_pre
    (P' := ⌜P⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗ spec.pre rb))
    (by sep_perm) (Reaches.pure_left fun hp => h hp rb k hsp hle)

private theorem abiCallOk_exists_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {α : Type} {stackNeed : Nat}
    {pre : α → MachineRegs → SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (h : ∀ a : α, AbiCallOk onExit entry ctx { stackNeed := stackNeed, pre := pre a, post := post }) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => ∃ₛ a : α, pre a rb
        post := post } := by
  intro rb k hsp hle
  dsimp only at hle ⊢
  have hpull :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗ (∃ₛ a : α, pre a rb)) ⊢
        ∃ₛ a : α, ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗ pre a rb := by
    simp only [sepExists_sepConj_right]
    exact Entails.rfl
  exact Reaches.mono_pre hpull (Reaches.exists_left fun a => h a rb k hsp hle)

private theorem elim_pure_perm {φ : Prop} {P R Q : SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → R ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (pure_sepConj_elim_left hk)

private theorem intro_pure_left {φ : Prop} {P Q : SepProp}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (Entails.of_eq (emp_sepConj P).symm)
    (sepConj_mono (pure_intro hφ) h)

/-! ## 1. Parameterized `stdio::_print` Contracts (`ready` & `first`) -/

/-- Pure layout and thread-ID invariants for `stdio::_print` when `STDOUT` is initialized. -/
@[expose] def StdioPrintReadyInvs (pl : LinkPlacement) (tp tid : BitVec 64) : Prop :=
  tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48

/-- Parameterized ABI contract for `stdio::_print` when `STDOUT` is already initialized
    (`Once.state = 0#32` at `STDOUT + 56`). -/
@[expose] def stdioPrintReadySpec (pl : LinkPlacement) (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqOnce dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp) : AbiSpec where
  stackNeed := 224 + fmtNeed
  pre := fun rb =>
    ⌜rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ StdioPrintReadyInvs pl tp tid⌝ ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
    ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPre
  post := fun _ _ =>
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
    ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPost

#derive_abi_frames stdioPrintReadySpec

/-- Atom-level proof of `stdio::_print` on initialized `STDOUT` (`Once.state = 0#32`),
    parameterized over `hfmt`. -/
theorem stdio_print_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqOnce dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl)
    (hcode_cap : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl)
    (hcode_wf : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hsym_wf : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cap : pl.veneerAt stdioPrintAtom.id 0x28 = none)
    (hven_wf : pl.veneerAt stdioPrintAtom.id 0x60 = none)
    (hven_wf_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_wf_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_wf_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt : ∀ (adapterPtr lockPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintReadySpec pl templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse lseFlag
        fmtNeed fmtPre fmtPost) := by
  let wfPre : SepProp :=
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
    ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPre
  let wfPost : SepProp :=
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
    ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPost
  let capSpec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun _ => ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 }
  let wfSpecOf (selfRefPtr stdoutStructPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 selfRefPtr, .int .w64 templatePtr, .int .w64 argsPtr] ∧
          StdioPrintReadyInvs pl tp tid⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗ wfPre
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗ wfPost }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym == 3 then pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_377AtomId
        else stdoutGlobalAddr pl
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 2 1 ∧ spec = capSpec) ∨
        (sym = 1 ∧ ccId = ccId_gpr 3 1 ∧
          ∃ selfRefPtr stdoutStructPtr : BitVec 64,
            selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
            spec = wfSpecOf selfRefPtr stdoutStructPtr)
      callsInd := fun _ _ _ => False }
  have hLower := stdio_print_ready_lower_l2 onExit pl ctx envCtx
    (128 + fmtNeed) 96 (128 + fmtNeed) (by omega) (Nat.le_refl _)
    hcode hven_cap hven_wf
    (fun spec hcall => by
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 96) (flavor := .sysv)
          (by simp [callConvToCallSig?_cc2_1]) (Nat.le_refl _)
          (fun _ => Entails.rfl)
          (fun _ rb' => by
            rw [readRets_cc2_1]
            dsimp only [printToBufferIfCaptureUsedSpec, capSpec]
            apply pure_sepConj_elim_left; intro hr0
            rw [hr0]
            exact intro_pure_left rfl Entails.rfl)
          (print_to_buffer_if_capture_used_atom_ok dqCap hcode_cap)⟩
      · cases h01)
    (fun spec hcall => by
      rcases hcall with ⟨h10, _, _⟩ | ⟨_, _, selfRefPtr, stdoutStructPtr, href_al, hstr_al, rfl⟩
      · cases h10
      · have hwf_raw := stdout_write_fmt_sym_ok selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
          .full .full dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost
          hsym_wf hcode_wf hcas4 hswp4 hven_wf_cas hven_wf_fw hven_wf_swp hfmt
        refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 128 + fmtNeed) (flavor := .sysv)
          (by simp [callConvToCallSig?_cc3_1]) (Nat.le_refl _)
          (fun rb => by
            rw [readArgs_cc3_1]
            dsimp only [wfSpecOf, stdoutWriteFmtSpec, stdoutWriteFmtPre, wfPre]
            apply pure_sepConj_elim_left; rintro ⟨hargs, htid_ne0, htls_al, hstd_al, hstd_bnd48⟩
            have hr0 : rb.x0 = selfRefPtr := by
              have h := congrArg (fun l => l[0]?) hargs; simpa using h
            have hr1 : rb.x1 = templatePtr := by
              have h := congrArg (fun l => l[1]?) hargs; simpa using h
            have hr2 : rb.x2 = argsPtr := by
              have h := congrArg (fun l => l[2]?) hargs; simpa using h
            have hinvs : StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid :=
              ⟨href_al, hstr_al, htid_ne0, htls_al, hstd_al, by omega⟩
            exact intro_pure_left ⟨hr0, hr1, hr2, hinvs⟩ (by sep_perm))
          (fun _ rb' => by
            rw [readRets_cc3_1]
            dsimp only [wfSpecOf, stdoutWriteFmtSpec, stdoutWriteFmtPost, wfPost]
            apply pure_sepConj_elim_left; intro hr0
            rw [hr0]
            exact intro_pure_left rfl (by sep_perm))
          hwf_raw⟩)
    rfl rfl
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 0
      pre := fun args =>
        ⌜args = [.int .w64 templatePtr, .int .w64 argsPtr] ∧ StdioPrintReadyInvs pl tp tid⌝ ∗
        ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ wfPre
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ wfPost }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec)
    (by dsimp only [stdioPrintReadySpec]; omega)
    (fun rb => by
      rw [readArgs_cc2_0]
      dsimp only [stdioPrintReadySpec, v4Spec, wfPre]
      apply pure_sepConj_elim_left; rintro ⟨hr0, hr1, hinvs⟩
      rw [hr0, hr1]
      exact intro_pure_left ⟨rfl, hinvs⟩ (by sep_perm))
    (fun _ _ => by
      dsimp only [stdioPrintReadySpec, v4Spec, wfPost]
      apply pure_sepConj_elim_left; intro _
      sep_perm)
    hLower ?_
  intro args ab hab
  obtain ⟨hslot16_al, hslot32_al⟩ := stdioPrintChunks_ab_align hab
  dsimp only [v4Spec]
  refine elim_pure_perm
    (φ := args = [.int .w64 templatePtr, .int .w64 argsPtr] ∧ StdioPrintReadyInvs pl tp tid)
    (by sep_perm) fun ⟨hargs, hinvs⟩ => ?_
  subst hargs
  have hOnceAl : (stdoutGlobalAddr pl + 56#64).toNat % 4 = 0 :=
    stdoutGlobal_once_align hinvs.2.2.1 hinvs.2.2.2
  have hwp := stdio_print_ready_v4_wp onExit envCtx { tlsBase := 0#64 } ab
    templatePtr argsPtr (stdoutGlobalAddr pl) dqOnce
    (ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8)
    (ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8)
    wfPre wfPost capSpec (wfSpecOf (ab 0 + 32#64) (ab 0 + 16#64))
    rfl hOnceAl
    (Or.inl ⟨rfl, rfl, rfl⟩)
    Entails.rfl
    (fun _ => Entails.rfl)
    (Or.inr ⟨rfl, rfl, ab 0 + 32#64, ab 0 + 16#64, hslot32_al, hslot16_al, rfl⟩)
    (by
      dsimp only [wfSpecOf]
      exact intro_pure_left ⟨rfl, hinvs⟩ (by sep_perm))
    (fun _ => Entails.rfl)
  refine Entails.trans (by sep_perm)
    (Entails.trans hwp (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 }
      stdio_print_ready_l2 ab
      (fun _ => bupd_mono (by sep_perm))
      (fun _ => bupd_mono (by sep_perm))
      (fun _ _ h => h) _))

theorem stdio_print_ready_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqOnce dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp)
    (hsym : pl.symAddr stdioPrintSym = pl.atomAddr stdioPrintAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl)
    (hcode_cap : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl)
    (hcode_wf : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hsym_wf : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cap : pl.veneerAt stdioPrintAtom.id 0x28 = none)
    (hven_wf : pl.veneerAt stdioPrintAtom.id 0x60 = none)
    (hven_wf_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_wf_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_wf_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt : ∀ (adapterPtr lockPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintReadySpec pl templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse lseFlag
        fmtNeed fmtPre fmtPost) := by
  rw [hsym]
  exact stdio_print_ready_atom_ok templatePtr argsPtr tp tid dqCap dqOnce dqTp dqTid dqLse lseFlag
    fmtNeed fmtPre fmtPost hcode hcode_cap hcode_wf hsym_wf hcas4 hswp4
    hven_cap hven_wf hven_wf_cas hven_wf_fw hven_wf_swp hfmt

/-- Pure invariants for `stdio::_print` on first call (uninitialized `STDOUT`). -/
@[expose] def StdioPrintFirstInvs (pl : LinkPlacement) (tp tid : BitVec 64)
    (physAvail slotsAvail : Nat) : Prop :=
  stdoutGlobalAddr pl ≠ 0#64 ∧ tid ≠ 0#64 ∧
  (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
  Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail

/-- Parameterized ABI contract for `stdio::_print` starting from uninitialized
    `RWDataAtomInit stdoutGlobalAtom pl` + `m.Heap physAvail slotsAvail`. -/
@[expose] def stdioPrintFirstSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed fmtNeed : Nat)
    (outBuf : List (BitVec 8)) (fmtPre fmtPost : SepProp) : AbiSpec where
  stackNeed := 96 + Nat.max (176 + allocStackNeed) (128 + fmtNeed)
  pre := fun rb =>
    ⌜rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ StdioPrintFirstInvs pl tp tid physAvail slotsAvail⌝ ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗ m.Heap physAvail slotsAvail ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ fmtPre
  post := fun _ _ =>
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    StdoutInstanceReady pl m outBuf ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ fmtPost

#derive_abi_frames stdioPrintFirstSpec

theorem pack_stdoutPayloadReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (outBuf : List (BitVec 8))
    {P Q R : SepProp}
    (h1 : stdoutGlobalAddr pl ≠ 0#64) (h2 : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (h3 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48) (b1 : bufPtr ≠ 0#64) (b2 : bufPtr.toNat % 16 = 0)
    (b3 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT)
    (b4 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64)
    (b5 : Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf)
    (hperm : P ⊢ (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP) ∗ R)
    (hrest : StdoutPayloadReady pl m outBuf ∗ R ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (stdoutPayloadReady_of_refCell pl m bufPtr outBuf h1 h2 h3 b1 b2 b3 b4 b5))
    hrest)

/-- Atom-level proof of `stdio::_print` from uninitialized `STDOUT` (`Once.state = 3#32`),
    parameterized over `hinit` (`OnceLock<Stdout>::initialize`) and `hfmt` (`core::fmt::write`). -/
theorem stdio_print_first_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed fmtNeed : Nat)
    (outBuf : List (BitVec 8)) (fmtPre fmtPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl)
    (hcode_cap : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl)
    (hcode_wf : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hsym_wf : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hinit : AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) ctx
      (stdoutInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cap : pl.veneerAt stdioPrintAtom.id 0x28 = none)
    (hven_wf : pl.veneerAt stdioPrintAtom.id 0x60 = none)
    (hven_init : pl.veneerAt stdioPrintAtom.id 0x78 = none)
    (hven_wf_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_wf_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_wf_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt : ∀ (adapterPtr lockPtr bufPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 → bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
            stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗ fmtPre)
          (⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ ∗
            ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
            stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintFirstSpec pl m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
        physAvail slotsAvail allocStackNeed fmtNeed outBuf fmtPre fmtPost) := by
  let extraPre : SepProp :=
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗ fmtPre
  let extraPost : SepProp :=
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗ fmtPost
  let initPreRest : SepProp :=
    ⌜StdioPrintFirstInvs pl tp tid physAvail slotsAvail ∧
      (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ ∗
    StdoutPayloadZero pl ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    m.Heap physAvail slotsAvail ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ extraPre
  let wfPre : SepProp :=
    ⌜tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗
    StdoutPayloadReady pl m [] ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ extraPre
  let wfPost : SepProp :=
    StdoutPayloadReady pl m outBuf ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ extraPost
  let initPostRest : SepProp :=
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)
  let capSpec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun _ => ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 }
  let initSpec : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun _ => ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ initPreRest
      post := fun _ rets => ⌜rets = []⌝ ∗ wfPre ∗ initPostRest }
  let wfSpecOf (selfRefPtr stdoutStructPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 selfRefPtr, .int .w64 templatePtr, .int .w64 argsPtr]⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗ wfPre
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗ wfPost }
  let maxCallee := Nat.max (176 + allocStackNeed) (128 + fmtNeed)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym == 3 then pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_377AtomId
        else stdoutGlobalAddr pl
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 2 1 ∧ spec = capSpec) ∨
        (sym = 1 ∧ ccId = ccId_gpr 3 1 ∧
          ∃ selfRefPtr stdoutStructPtr : BitVec 64,
            selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
            spec = wfSpecOf selfRefPtr stdoutStructPtr) ∨
        (sym = 2 ∧ ccId = ccId_gpr 0 0 ∧ spec = initSpec)
      callsInd := fun _ _ _ => False }
  have hLower := stdio_print_first_lower_l2 onExit pl ctx envCtx
    maxCallee 96 (128 + fmtNeed) (176 + allocStackNeed)
    (Nat.le_trans (by omega) (Nat.le_max_right _ _))
    (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    hcode hven_cap hven_wf hven_init
    (fun spec hcall => by
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩ | ⟨h02, _, _⟩
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 96) (flavor := .sysv)
          (by simp [callConvToCallSig?_cc2_1]) (Nat.le_refl _)
          (fun _ => Entails.rfl)
          (fun _ rb' => by
            rw [readRets_cc2_1]
            dsimp only [printToBufferIfCaptureUsedSpec, capSpec]
            apply pure_sepConj_elim_left; intro hr0
            rw [hr0]
            exact intro_pure_left rfl Entails.rfl)
          (print_to_buffer_if_capture_used_atom_ok dqCap hcode_cap)⟩
      · cases h01
      · cases h02)
    (fun spec hcall => by
      rcases hcall with ⟨h10, _, _⟩ | ⟨_, _, selfRefPtr, stdoutStructPtr, href_al, hstr_al, rfl⟩ | ⟨h12, _, _⟩
      · cases h10
      · have hwf_unpacked : AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) ctx
            { stackNeed := 128 + fmtNeed
              pre := fun rb =>
                ∃ₛ bufPtr : BitVec 64,
                  ⌜rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
                    tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
                    stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
                    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧
                    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                    bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
                    bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
                    Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP []⌝ ∗
                  ptsToU64 selfRefPtr .full stdoutStructPtr ∗
                  ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗
                  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
                  ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
                  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
                  stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
                  ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
                  m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
                  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ extraPre
              post := fun _ rb' =>
                ⌜rb'.x0 = 0#64⌝ ∗
                ptsToU64 selfRefPtr .full stdoutStructPtr ∗
                ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗ wfPost } := by
          refine abiCallOk_exists_pre fun bufPtr => ?_
          let PureInv : Prop :=
            tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
            stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
            (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64
          let innerSpec : AbiSpec :=
            { stackNeed := 128 + fmtNeed
              pre := fun rb =>
                ⌜rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr⌝ ∗
                ptsToU64 selfRefPtr .full stdoutStructPtr ∗
                ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗
                ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
                ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
                ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
                stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
                ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
                m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
                ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ extraPre
              post := fun _ rb' =>
                ⌜rb'.x0 = 0#64⌝ ∗
                ptsToU64 selfRefPtr .full stdoutStructPtr ∗
                ptsToU64 stdoutStructPtr .full (stdoutGlobalAddr pl) ∗ wfPost }
          have hInner : AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) ctx
              { stackNeed := innerSpec.stackNeed
                pre := fun rb => ⌜PureInv⌝ ∗ innerSpec.pre rb
                post := innerSpec.post } := by
            refine abiCallOk_pure_pre (P := PureInv) (spec := innerSpec)
              fun ⟨htid_ne0, htls_al, hstd_ne0, hstd_al, hstd_bnd48,
                hbuf_ne0, hbuf_al16, hbuf_va, hbuf_bnd64⟩ => ?_
            have hwf_raw := stdout_write_fmt_sym_ok selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
              .full .full dqTp dqTid dqLse lseFlag fmtNeed
              (stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
                ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
                m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ fmtPre)
              (⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ ∗
                stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗
                ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
                m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ fmtPost)
              hsym_wf hcode_wf hcas4 hswp4 hven_wf_cas hven_wf_fw hven_wf_swp
              (fun adapterPtr lockPtr had_eq had_al hlk_al => by
                have hc := hfmt adapterPtr lockPtr bufPtr had_eq had_al hlk_al hbuf_ne0 hbuf_al16 hbuf_bnd64
                have hc' := AbiCallOk.frame
                  (ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
                    m.Block bufPtr Pure.STDOUT_BUF_CAP) hc
                refine AbiCallOk.conseq ?_ ?_ ?_ hc'
                · exact Nat.le_refl _
                · intro _; dsimp only [coreFmtWriteTargetSpec, AbiSpec.frame]; sep_perm
                · intro _ rb'
                  dsimp only [coreFmtWriteTargetSpec, AbiSpec.frame]
                  sep_perm)
            refine AbiCallOk.conseq ?_ ?_ ?_ hwf_raw
            · exact Nat.le_refl _
            · intro rb
              dsimp only [innerSpec, stdoutWriteFmtSpec, stdoutWriteFmtPre, extraPre]
              apply pure_sepConj_elim_left; rintro ⟨hr0, hr1, hr2⟩
              have hinvs : StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid :=
                ⟨href_al, hstr_al, htid_ne0, htls_al, hstd_al, by omega⟩
              exact intro_pure_left ⟨hr0, hr1, hr2, hinvs⟩ (by sep_perm)
            · intro _ rb'
              dsimp only [innerSpec, stdoutWriteFmtSpec, stdoutWriteFmtPost, wfPost, extraPost]
              refine elim_pure_perm (φ := rb'.x0 = 0#64) (by sep_perm) fun hr0 => ?_
              refine elim_pure_perm (φ := Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf)
                (by sep_perm) fun hinv_out => ?_
              refine Entails.trans (by sep_perm)
                (Entails.trans (sepConj_mono_left _
                  (stdoutPayloadReady_of_refCell pl m bufPtr outBuf
                    hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hinv_out)) ?_)
              exact intro_pure_left hr0 (by sep_perm)
          refine AbiCallOk.conseq ?_ ?_ ?_ hInner
          · exact Nat.le_refl _
          · intro rb
            dsimp only [innerSpec]
            apply pure_sepConj_elim_left
            rintro ⟨hr0, hr1, hr2, htid_ne0, htls_al, hstd_ne0, hstd_al, hstd_bnd48,
              hbuf_ne0, hbuf_al16, hbuf_va, hbuf_bnd64, _⟩
            exact intro_pure_left (φ := PureInv)
              ⟨htid_ne0, htls_al, hstd_ne0, hstd_al, hstd_bnd48, hbuf_ne0, hbuf_al16, hbuf_va, hbuf_bnd64⟩
              (intro_pure_left (φ := rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr)
                ⟨hr0, hr1, hr2⟩ Entails.rfl)
          · intro _ _; exact Entails.rfl
        refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 128 + fmtNeed) (flavor := .sysv)
          (by simp [callConvToCallSig?_cc3_1]) (Nat.le_refl _)
          (fun rb => by
            rw [readArgs_cc3_1]
            dsimp only [wfSpecOf, wfPre]
            refine elim_pure_perm
              (φ := [Val.int W.w64 rb.x0, Val.int W.w64 rb.x1, Val.int W.w64 rb.x2] =
                [.int .w64 selfRefPtr, .int .w64 templatePtr, .int .w64 argsPtr])
              (by sep_perm) fun hargs => ?_
            refine elim_pure_perm
              (φ := tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
              (by sep_perm) fun ⟨htid_ne0, htls_al⟩ => ?_
            have hr0 : rb.x0 = selfRefPtr := by
              have h := congrArg (fun l => l[0]?) hargs; simpa using h
            have hr1 : rb.x1 = templatePtr := by
              have h := congrArg (fun l => l[1]?) hargs; simpa using h
            have hr2 : rb.x2 = argsPtr := by
              have h := congrArg (fun l => l[2]?) hargs; simpa using h
            refine Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono_left _ (stdoutPayloadReady_to_refCell pl m [])) ?_)
            simp only [sepExists_sepConj_left]
            apply sepExists_mono; intro bufPtr
            refine elim_pure_perm
              (φ := stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
                (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧
                bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
                bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
                Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP [])
              (by sep_perm) fun ⟨h1, h2, h3, b1, b2, b3, b4, b5⟩ => ?_
            exact intro_pure_left
              ⟨hr0, hr1, hr2, htid_ne0, htls_al, h1, h2, h3, b1, b2, b3, b4, b5⟩ (by sep_perm))
          (fun _ rb' => by
            rw [readRets_cc3_1]
            dsimp only [wfSpecOf]
            apply pure_sepConj_elim_left; intro hr0
            rw [hr0]
            exact intro_pure_left rfl (by sep_perm))
          hwf_unpacked⟩
      · cases h12)
    (fun spec hcall => by
      rcases hcall with ⟨h20, _, _⟩ | ⟨h21, _, _⟩ | ⟨_, _, rfl⟩
      · cases h20
      · cases h21
      · have hinit_f := AbiCallOk.frame
          (⌜tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗ extraPre) hinit
        refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 176 + allocStackNeed) (flavor := .sysv)
          (by simp [callConvToCallSig?_cc0_0]) (Nat.le_refl _)
          (fun _ => by
            dsimp only [initSpec, initPreRest, stdoutInitializeIncompleteSpec, AbiSpec.frame]
            refine elim_pure_perm
              (φ := StdioPrintFirstInvs pl tp tid physAvail slotsAvail ∧
                (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
              (by sep_perm) fun ⟨⟨hstd_ne0, htid_ne0, htls_al, hphys, hslots⟩, hstd_al, hstd_bnd48⟩ => ?_
            refine Entails.trans
              (intro_pure_left
                (φ := stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
                  (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧
                  Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
                  Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail)
                ⟨hstd_ne0, hstd_al, hstd_bnd48, hphys, hslots⟩
                (intro_pure_left (φ := tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
                  ⟨htid_ne0, htls_al⟩ Entails.rfl)) ?_
            sep_perm)
          (fun _ _ => by
            rw [readRets_cc0_0]
            dsimp only [initSpec, wfPre, initPostRest, StdoutInstanceReady,
              stdoutInitializeIncompleteSpec, AbiSpec.frame]
            exact intro_pure_left rfl (by sep_perm))
          hinit_f⟩)
    rfl rfl
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 0
      pre := fun args =>
        ⌜args = [.int .w64 templatePtr, .int .w64 argsPtr] ∧
          StdioPrintFirstInvs pl tp tid physAvail slotsAvail ∧
          (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ ∗
        ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
        StdoutPayloadZero pl ∗
        ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
        m.Heap physAvail slotsAvail ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ extraPre
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
        wfPost ∗ initPostRest }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec)
    (by dsimp only [stdioPrintFirstSpec, maxCallee]; omega)
    (fun rb => by
      rw [readArgs_cc2_0]
      dsimp only [stdioPrintFirstSpec, v4Spec, extraPre]
      apply pure_sepConj_elim_left; rintro ⟨hr0, hr1, hinvs⟩
      rw [hr0, hr1]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (stdoutGlobal_rwInit_split pl)) ?_)
      dsimp only
      refine elim_pure_perm
        (φ := (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
        (by sep_perm) fun ⟨hstd_al, hstd_bnd48⟩ => ?_
      exact intro_pure_left ⟨rfl, hinvs, hstd_al, hstd_bnd48⟩ (by sep_perm))
    (fun _ _ => by
      dsimp only [stdioPrintFirstSpec, v4Spec, wfPost, initPostRest, extraPost, StdoutInstanceReady]
      apply pure_sepConj_elim_left; intro _
      sep_perm)
    hLower ?_
  intro args ab hab
  obtain ⟨hslot16_al, hslot32_al⟩ := stdioPrintChunks_ab_align hab
  dsimp only [v4Spec]
  refine elim_pure_perm
    (φ := args = [.int .w64 templatePtr, .int .w64 argsPtr] ∧
      StdioPrintFirstInvs pl tp tid physAvail slotsAvail ∧
      (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    (by sep_perm) fun ⟨hargs, hinvs, hstd_al, hstd_bnd48⟩ => ?_
  subst hargs
  have hOnceAl : (stdoutGlobalAddr pl + 56#64).toNat % 4 = 0 :=
    stdoutGlobal_once_align hstd_al hstd_bnd48
  have hwp := stdio_print_first_v4_wp onExit envCtx { tlsBase := 0#64 } ab
    templatePtr argsPtr (stdoutGlobalAddr pl)
    (ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8)
    (ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8)
    initPreRest initPostRest wfPre wfPost
    capSpec initSpec (wfSpecOf (ab 0 + 32#64) (ab 0 + 16#64))
    rfl hOnceAl
    (Or.inl ⟨rfl, rfl, rfl⟩)
    Entails.rfl
    (fun _ => Entails.rfl)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    Entails.rfl
    (fun _ => Entails.rfl)
    (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 32#64, ab 0 + 16#64, hslot32_al, hslot16_al, rfl⟩))
    (by
      dsimp only [wfSpecOf]
      exact intro_pure_left rfl (by sep_perm))
    (fun _ => Entails.rfl)
  refine Entails.trans ?_
    (Entails.trans hwp (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 }
      stdio_print_first_l2 ab
      (fun _ => bupd_mono (by sep_perm))
      (fun _ => bupd_mono (by sep_perm))
      (fun _ _ h => h) _))
  dsimp only [initPreRest]
  exact Entails.trans
    (intro_pure_left
      (φ := StdioPrintFirstInvs pl tp tid physAvail slotsAvail ∧
        (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
      ⟨hinvs, hstd_al, hstd_bnd48⟩ Entails.rfl)
    (by sep_perm)

theorem stdio_print_first_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (templatePtr argsPtr tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed fmtNeed : Nat)
    (outBuf : List (BitVec 8)) (fmtPre fmtPost : SepProp)
    (hsym : pl.symAddr stdioPrintSym = pl.atomAddr stdioPrintAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl)
    (hcode_cap : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl)
    (hcode_wf : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hsym_wf : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hinit : AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) ctx
      (stdoutInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cap : pl.veneerAt stdioPrintAtom.id 0x28 = none)
    (hven_wf : pl.veneerAt stdioPrintAtom.id 0x60 = none)
    (hven_init : pl.veneerAt stdioPrintAtom.id 0x78 = none)
    (hven_wf_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_wf_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_wf_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt : ∀ (adapterPtr lockPtr bufPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 → bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
            stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗ fmtPre)
          (⌜Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP outBuf⌝ ∗
            ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
            stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr outBuf ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintFirstSpec pl m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
        physAvail slotsAvail allocStackNeed fmtNeed outBuf fmtPre fmtPost) := by
  rw [hsym]
  exact stdio_print_first_atom_ok m templatePtr argsPtr tp tid dqCap dqTp dqTid dqLse lseFlag
    physAvail slotsAvail allocStackNeed fmtNeed outBuf fmtPre fmtPost
    hcode hcode_cap hcode_wf hsym_wf hinit hcas4 hswp4
    hven_cap hven_wf hven_init hven_wf_cas hven_wf_fw hven_wf_swp hfmt

end VerifiedLibraries.RustStd

end
