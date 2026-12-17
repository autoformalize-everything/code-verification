/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookSync
import ProofLib.ABI.FrameAuto

/-!
# Core `Formatter` & `Display::fmt` Leaf Proofs (`Cli.LinkPanicHookFmt1`)

Verifies the indirect call/tail-jump helpers and `core::fmt` leaf trait implementations used by
`std::panicking::panic_with_hook` and `std::panicking::default_hook` in
[LibsignalBinary](../../../README.md):
1. `ptsTo_length_lt_errThreshold`, `exec_abi_tail_jump`, `step_atom_call_blr`, & `step_atom_jump_br`,
2. `core::fmt::Formatter::write_str` and unpadded `core::fmt::Formatter::pad`,
3. `<str as Display>::fmt`, `<&str as Display>::fmt` (`Runtime` and `PanicHook` copies),
   `<StaticStrPayload as Display>::fmt`, `<FormatStringPayload as Display>::fmt` (materialized
   `String` branch), and `<&dyn PanicPayload as Display>::fmt`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved CodeAtomLoaded Dfrac Entails MachineRegs
  Reaches ReachesAt SepPersistent SepProp StackBelow
  calleeSavedPreserved_with_x30_left emp evalPureInstr? pers_dup
  ptsTo ptsToU64 ptsTo_va_bound
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_mono_right sepExists_mono sepExists_sepConj_left
  step_atom_pure_noReloc
)
open AtomSep.ObjLink (CodeAtom LinkPlacement relocSiteAt)
open VerifiedLibraries.MuslRust (syscallErrThreshold)
open VerifiedLibraries.RustStd (
  FmtWriteVtable defaultFmtFlags fmtArgSpec fmtWriteStrSpec
  fmtWriteStrSpec_frameX16 fmtWriteStrSpec_frameX30
  formatterBytes
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookPlacement PanicHookChunk0
)
open LibsignalBinary.Generated.PanicHook (
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom
)
open LibsignalBinary.Generated.Runtime (
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
  rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraCtx PanicHookExtraPlacement
)

attribute [local simp]
  fmtWriteStrSpec_frameX16 fmtWriteStrSpec_frameX30

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp]
private theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    AtomSep.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

/-! ## 1. `ptsTo` Length Bound & Indirect / Tail-Call Execution Helpers -/

/-- Any `ptsTo` slice in user VA space has length strictly below `syscallErrThreshold` (`2^48 < 2^64 - 4095`). -/
theorem ptsTo_length_lt_errThreshold (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜bs.length < syscallErrThreshold.toNat⌝ := by
  by_cases hne : bs = []
  · subst hne; exact pure_intro (by decide)
  · refine Entails.trans (ptsTo_va_bound hne) (AtomSep.pure_elim fun hva => pure_intro ?_)
    have hlim : USER_VA_LIMIT < syscallErrThreshold.toNat := by decide
    omega

theorem calleeSavedPreserved_trans {r0 r1 r2 : MachineRegs}
    (h01 : CalleeSavedPreserved r0 r1) (h12 : CalleeSavedPreserved r1 r2) :
    CalleeSavedPreserved r0 r2 :=
  { x19_eq := h12.x19_eq.trans h01.x19_eq
    x20_eq := h12.x20_eq.trans h01.x20_eq
    x21_eq := h12.x21_eq.trans h01.x21_eq
    x22_eq := h12.x22_eq.trans h01.x22_eq
    x23_eq := h12.x23_eq.trans h01.x23_eq
    x24_eq := h12.x24_eq.trans h01.x24_eq
    x25_eq := h12.x25_eq.trans h01.x25_eq
    x26_eq := h12.x26_eq.trans h01.x26_eq
    x27_eq := h12.x27_eq.trans h01.x27_eq
    x28_eq := h12.x28_eq.trans h01.x28_eq
    x29_eq := h12.x29_eq.trans h01.x29_eq
    sp_eq  := h12.sp_eq.trans h01.sp_eq
    d8_eq  := h12.d8_eq.trans h01.d8_eq
    d9_eq  := h12.d9_eq.trans h01.d9_eq
    d10_eq := h12.d10_eq.trans h01.d10_eq
    d11_eq := h12.d11_eq.trans h01.d11_eq
    d12_eq := h12.d12_eq.trans h01.d12_eq
    d13_eq := h12.d13_eq.trans h01.d13_eq
    d14_eq := h12.d14_eq.trans h01.d14_eq
    d15_eq := h12.d15_eq.trans h01.d15_eq }

/-- Complete a tail call once PC has jumped to `entry` (`sym_jump` or `BR`). -/
theorem exec_abi_tail_jump {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx] {Qpost : MachineRegs → SepProp}
    {rb0 rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    (hpre_perm : P ⊢ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
    (hpost_ent : ∀ rb', CalleeSavedPreserved rb0 rb' →
      StackBelow rb0.sp cap ∗ spec.post rb rb' ∗ R ⊢ StackBelow rb0.sp cap ∗ Qpost rb')
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp0 : rb.sp = rb0.sp) (hx30 : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb) :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Qpost rb') := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hpre_perm)) ?_
  have hpre_eq :
      (ctx ∗ regsOwn rb ∗ (StackBelow rb.sp cap ∗ spec.pre rb ∗ R)) =
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (spec.frame R).pre rb) := by
    dsimp only [AbiSpec.frame]
  rw [hpre_eq]
  refine Reaches.mono_post (fun pc' => ?_) (AbiCallOk.frame R hok rb cap hsp hcap)
  rw [hx30, hsp0]
  refine sepConj_mono_right ⌜pc' = rb0.x30⌝ (sepExists_mono fun rb' => ?_)
  refine pure_sepConj_elim_left fun hcs1 => ?_
  have hcs_tot := calleeSavedPreserved_trans hcs0 hcs1
  refine pure_sepConj_intro_left hcs_tot ?_
  dsimp only [AbiSpec.frame]
  have hassoc :
      (regsOwn rb' ∗ StackBelow rb0.sp cap ∗ (spec.post rb rb' ∗ R)) =
        (regsOwn rb' ∗ (StackBelow rb0.sp cap ∗ spec.post rb rb' ∗ R)) := by sep_perm
  rw [hassoc]
  exact sepConj_mono_right (regsOwn rb') (hpost_ent rb' hcs_tot)

/-- Step an indirect `BLR rn` instruction at `off` in `atom` against `AbiCallOk onExit entry ctx spec`. -/
theorem step_atom_call_blr {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hfx30 : spec.FrameX30)
    (hpre_perm : P ⊢ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide)
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hpre_perm)) ?_
  let retPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)
  have hpc_add : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 = retPc := by
    rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 4).symm
  have heval :
      evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.blr rn) rb =
        some (entry, { rb with
          x30 := retPc }) := by
    change some (rb.readReg64 rn, { rb with
      x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 }) = _
    rw [htarget, hpc_add]
  apply step_atom_pure_noReloc hcode hoff_align hoff_bound hnone halign_atom hdec heval
  let rb1 : MachineRegs := { rb with
    x30 := retPc }
  have hpre_eq :
      (ctx ∗ regsOwn rb1 ∗ (StackBelow rb.sp cap ∗ spec.pre rb ∗ R)) =
        ((ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R)) := by
    change (ctx ∗ regsOwn rb1 ∗ (StackBelow rb.sp cap ∗ spec.pre rb ∗ R)) =
      ((ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R))
    rw [hfx30.1 rb retPc]
    conv => lhs; rw [pers_dup ctx]
    sep_perm
  rw [hpre_eq]
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) (hok rb1 cap hsp hcap)) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb' => ?_
  have hpure_front :
      ((⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗ spec.post rb1 rb') ∗ (ctx ∗ R)) =
        (⌜CalleeSavedPreserved rb1 rb'⌝ ∗
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)) := by
    change ((⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗ spec.post rb1 rb') ∗ (ctx ∗ R)) = _
    rw [hfx30.2 rb rb' retPc]
    sep_perm
  rw [hpure_front]
  refine Reaches.pure_left fun hcs => ?_
  exact hcont rb' ((calleeSavedPreserved_with_x30_left rb rb' retPc).mp hcs)

/-- Step an indirect tail-jump `BR rn` instruction at `off` in `atom` against `AbiCallOk`. -/
theorem step_atom_jump_br {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx] {Qpost : MachineRegs → SepProp}
    {rb0 rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    (hpre_perm : P ⊢ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
    (hpost_ent : ∀ rb', CalleeSavedPreserved rb0 rb' →
      StackBelow rb0.sp cap ∗ spec.post rb rb' ∗ R ⊢ StackBelow rb0.sp cap ∗ Qpost rb')
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.br rn) := by decide)
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp0 : rb.sp = rb0.sp) (hx30 : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Qpost rb') := by
  have heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.br rn) rb = some (entry, rb) := by
    change some (rb.readReg64 rn, rb) = _; rw [htarget]
  apply step_atom_pure_noReloc hcode hoff_align hoff_bound hnone halign_atom hdec heval
  exact exec_abi_tail_jump hpre_perm hpost_ent hsp hcap hok hsp0 hx30 hcs0

theorem intro_pure_in_tail_pre {φ : Prop} {SB Pre R P : SepProp}
    (hφ : φ) (hperm : P ⊢ SB ∗ Pre ∗ R) :
    P ⊢ SB ∗ (⌜φ⌝ ∗ Pre) ∗ R := by
  have hp : (SB ∗ (⌜φ⌝ ∗ Pre) ∗ R) = (⌜φ⌝ ∗ (SB ∗ Pre ∗ R)) := by sep_perm
  rw [hp]; exact pure_sepConj_intro_left hφ hperm

/-! ## 2. Unpadded `Formatter::pad` -/

/-- Contract for `core::fmt::Formatter::pad` on an unpadded `Formatter` (`flags &&& 0x18000000#32 = 0#32`). -/
@[expose] def formatterPadUnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 80 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames formatterPadUnpaddedSpec

private theorem flags_pad_mask_zero {flags : BitVec 32} (hf : flags &&& 0x18000000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags &&& 0x1800000018000000#64).truncate 32 = 0#32 := by
  have htr : (BitVec.zeroExtend 64 flags &&& 0x1800000018000000#64).truncate 32 =
      flags &&& 0x18000000#32 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.setWidth_and,
      BitVec.setWidth_setWidth_of_le _ (by decide)]
    rfl
  rw [htr, hf]

set_option maxRecDepth 8000 in
theorem formatter_pad_unpadded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hplEx : PanicHookExtraPlacement pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad")
      ctx (formatterPadUnpaddedSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  let cap := Nat.max 80 vt.stackNeed
  have hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hvt_align := vt.slot_align
  rw [hplEx.sym_fmt_pad]; apply AbiCallOk.of_exact_stack; intro rb hsp
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _) _
  dsimp only [formatterPadUnpaddedSpec, formatterBytes]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
          (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)))) ∗
        ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hx2, hfmt_align, hfmt_bnd, hstr_bnd, hflags⟩
  subst hx0
  have hfmt16_align : (rb.x0 + 16#64).toNat % 4 = 0 := by
    have hadd : (rb.x0 + 16#64).toNat = rb.x0.toNat + 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  have hcap80 : 80 ≤ cap := Nat.le_max_left 80 vt.stackNeed
  have hcap_vt : vt.stackNeed ≤ cap := Nat.le_max_right 80 vt.stackNeed
  apply Reaches.with_ctx_ptsTo_discarded vt.hvtable_slot
  sym_stack_alloc 80
  sym_steps 10
  sym_branch hbeq
  · -- Taken (`+0x244`): unpadded fast path restores frame and tail-calls `vt.writeStrFn`
    sym_step
    simp only [readSlice_zero_leBytes64_pair_append, word64OfBytesLE_leBytes64_pair_0, word64OfBytesLE_leBytes64_pair_8]
    sym_steps 8
    simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_leBytes64_pair_0, word64OfBytesLE_leBytes64_pair_8]
    sym_stack_free
    have hfront : ∀ (SB C Regs Tail : SepProp), (SB ∗ C ∗ Regs ∗ Tail) = (C ∗ Regs ∗ SB ∗ Tail) := by
      intro SB C Regs Tail
      rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm SB C, AtomSep.sepConj_assoc,
        ← AtomSep.sepConj_assoc (P := SB), AtomSep.sepConj_comm SB Regs, AtomSep.sepConj_assoc]
    rw [hfront]
    refine step_atom_jump_br
      (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom) (pl := pl) (off := 0x268)
      (rn := .gpr 3#5) (entry := vt.writeStrFn)
      (R := ptsTo rb.x0 fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
          (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)))) ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn))
      (rb0 := rb) (cap := cap)
      ?_ ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ ?_ hcap_vt (vt.hwrite_str dataPtr strPtr sdq bs s) ?_ ?_ ?_
    · dsimp only [fmtWriteStrSpec]
      exact intro_pure_in_tail_pre ⟨rfl, hx1, hx2, hstr_bnd⟩ (by sep_cancel)
    · intro _ _; dsimp only [fmtWriteStrSpec]; sep_cancel
    all_goals first | rfl | exact hsp | exact {}
  · exfalso
    have hz := flags_pad_mask_zero hflags
    rw [hz] at hbeq; cases hbeq

/-! ## 3. `<str>`, `<&str>`, `<StaticStrPayload>`, `<FormatStringPayload>`, & `<&dyn PanicPayload>` `Display::fmt` -/

/-- Contract for `<str as Display>::fmt(x0 = strPtr, x1 = strLen, x2 = fmtPtr)` on unpadded `Formatter`. -/
@[expose] def strDisplayFmtSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 80 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

theorem str_display_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt")
      ctx (strDisplayFmtSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hpad := formatter_pad_unpadded_sym_ok vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s hplEx hctxEx
  have hven := hplPh.no_veneers rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id 0x10
  rw [hplEx.sym_str_display]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [strDisplayFmtSpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 80 vt.stackNeed) ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hx2, hfmt_align, hfmt_bnd, hstr_bnd, hflags⟩
  sym_steps 4
  sym_jump
  refine exec_abi_tail_jump (rb0 := rb) (R := emp) ?_ ?_ hsp (Nat.le_refl _) hpad ?_ ?_ ?_
  · dsimp only [formatterPadUnpaddedSpec]
    exact intro_pure_in_tail_pre ⟨hx2, hx0, hx1, hfmt_align, hfmt_bnd, hstr_bnd, hflags⟩ (by sep_perm)
  · intro _ _; dsimp only [formatterPadUnpaddedSpec]; rw [AtomSep.sepConj_emp]; exact Entails.rfl
  all_goals first | rfl | exact {}

/-- `PanicHook` copy of `<&str as Display>::fmt` (used by `Location::Display::fmt` & `with_current_name`). -/
theorem ref_str_display_ph_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (refPtr strPtr fmtPtr dataPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (href_align : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (fmtArgSpec vt (Nat.max 80 vt.stackNeed)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs)
        bs refPtr fmtPtr dataPtr s) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hsd := str_display_fmt_sym_ok vt fmtPtr dataPtr .full defaultFmtFlags 0#16 0#16 strPtr sdq bs s hplPh hplEx hctxEx
  have hven := hplPh.no_veneers rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id 0x10
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [fmtArgSpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = refPtr ∧ rb.x1 = fmtPtr⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 80 vt.stackNeed) ∗
        ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr s false)) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, hx1⟩; subst hx0
  sym_steps 4
  sym_jump
  refine exec_abi_tail_jump (rb0 := rb)
    (R := ptsTo rb.x0 rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)))
    ?_ ?_ hsp (Nat.le_refl _) hsd ?_ ?_ ?_
  · dsimp only [strDisplayFmtSpec]
    exact intro_pure_in_tail_pre ⟨rfl, rfl, hx1, hfmt_align, hfmt_bnd, hstr_bnd, by decide⟩ (by sep_perm)
  · intro _ _; dsimp only [strDisplayFmtSpec]; sep_perm
  all_goals first | rfl | exact {}

end LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1
