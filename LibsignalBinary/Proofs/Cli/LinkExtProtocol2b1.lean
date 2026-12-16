/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkPanicHookPayload

/-!
# Direct `String` Receiver & String `Display::fmt` Proofs (`Cli.LinkExtProtocol2b1`)

Defines the bounded `StringRecvAt` receiver state, non-failing `directWriteStrSpec` and
`directFmtArgSpec` callback contracts, and proves `Formatter::pad`, `<str as Display>::fmt`,
`Cli`'s two `<&str as Display>::fmt` shims, and `Protocol`'s `<String as Display>::fmt` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 emp sepConj_emp
  ptsTo_nil ptsTo_append sepConj_assoc sepConj_comm
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (defaultFmtFlags formatterBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.Placement2 (displayStrSym)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (
  exec_abi_tail_jump intro_pure_in_tail_pre step_atom_jump_br
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (fmtOneCbArgSpec)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (
  reaches_pull_exists_raw reaches_pull_pure_after_regs
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  StringBufAt stringBufAt_empty_intro stringBufAt_alloc_intro stringBufAt_to_rustVecU8Own
  stringWriteNewCap stringWritePhysNeed stringWriteSlotsNeed reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a (stringWriteStrSpec)

abbrev handshakeRefStrDisplayAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev ratchetRefStrDisplayAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom

abbrev runtimeFormatterPadAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom

abbrev runtimeStrDisplayAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom

/-! ## 1. Bounded `StringRecvAt` & Direct Non-Failing Callback Contracts -/

/-- Existentially-buffered `String` state with deterministic capacity `cap`, accumulated bytes `bs`,
and lower bounds `(paMin, saMin)` on remaining `m.Heap` budget. -/
@[expose] def StringRecvAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (paMin saMin : Nat) : SepProp :=
  ∃ₛ (bufPtr : BitVec 64) (pa sa : Nat),
    ⌜paMin ≤ pa ∧ saMin ≤ sa⌝ ∗
    StringBufAt m.Block hdrPtr cap bufPtr bs ∗
    m.Heap pa sa

theorem stringRecvAt_empty_intro {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (pa sa : Nat)
    (halign : hdrPtr.toNat % 8 = 0) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 1#64 ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗ m.Heap pa sa) ⊢
    StringRecvAt m hdrPtr 0 [] pa sa := by
  unfold StringRecvAt
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
  have hemp := stringBufAt_empty_intro m.Block hdrPtr halign hbnd
  refine Entails.trans ?_ (sepConj_mono_left (m.Heap pa sa) hemp)
  sep_perm

theorem stringRecvAt_alloc_intro {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr bufPtr : BitVec 64) (cap pa sa : Nat)
    (halign : hdrPtr.toNat % 8 = 0) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hpos : 1 ≤ cap) (hmax : cap ≤ MAX_MALLOC_REQ)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗
      m.Heap pa sa) ⊢
    StringRecvAt m hdrPtr cap [] pa sa := by
  unfold StringRecvAt
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
  have halloc := stringBufAt_alloc_intro m.Block hdrPtr bufPtr cap halign hbnd hpos hmax hbuf_nz hbuf_bnd
  refine Entails.trans ?_ (sepConj_mono_left (m.Heap pa sa) halloc)
  sep_perm

theorem stringRecvAt_weaken_budget {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    {paMin saMin paMin' saMin' : Nat} (hpa : paMin' ≤ paMin) (hsa : saMin' ≤ saMin) :
    StringRecvAt m hdrPtr cap bs paMin saMin ⊢
    StringRecvAt m hdrPtr cap bs paMin' saMin' := by
  unfold StringRecvAt
  refine sepExists_elim fun bufPtr => sepExists_elim fun pa => sepExists_elim fun sa => ?_
  refine pure_sepConj_elim_left fun ⟨hp0, hs0⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨Nat.le_trans hpa hp0, Nat.le_trans hsa hs0⟩ Entails.rfl

theorem stringRecvAt_to_rustVecU8Own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (paMin saMin : Nat) :
    StringRecvAt m hdrPtr cap bs paMin saMin ⊢
    ∃ₛ (pa sa : Nat) (fmtBytes : List (BitVec 8)),
      ⌜paMin ≤ pa ∧ saMin ≤ sa⌝ ∗
      RustVecU8Own m.Block hdrPtr .full fmtBytes ∗
      m.Heap pa sa := by
  unfold StringRecvAt
  refine sepExists_elim fun bufPtr => sepExists_elim fun pa => sepExists_elim fun sa => ?_
  refine pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine pure_sepConj_intro_left ⟨hp, hs⟩ ?_
  exact sepConj_mono_left (m.Heap pa sa) (stringBufAt_to_rustVecU8Own m.Block hdrPtr bufPtr cap bs)

/-- Non-failing single-shot `fmt::Write::write_str` contract (`w0 = 0#32`). -/
@[expose] def directWriteStrSpec (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (dataPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr sdq bs ∗ preRecv
  post := fun _ rb' =>
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directWriteStrSpec

/-- Lifts `stringWriteStrSpec` into `directWriteStrSpec` on `StringRecvAt`. -/
theorem string_write_str_to_direct {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wsFn hdrPtr : BitVec 64) (oldCap : Nat) (curBs : List (BitVec 8))
    (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (paMin saMin : Nat)
    (hnewMax : stringWriteNewCap oldCap curBs.length bs.length ≤ MAX_MALLOC_REQ)
    (hphys : stringWritePhysNeed oldCap curBs.length bs.length ≤ paMin)
    (hslots : stringWriteSlotsNeed oldCap curBs.length bs.length ≤ saMin)
    (hws : ∀ bufPtr pa sa,
      AbiCallOk onExit wsFn ctx
        (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
          pa sa m.mallocStackNeed m.reallocStackNeed)) :
    AbiCallOk onExit wsFn ctx
      (directWriteStrSpec (144 + Nat.max m.mallocStackNeed m.reallocStackNeed)
        (StringRecvAt m hdrPtr oldCap curBs paMin saMin)
        (StringRecvAt m hdrPtr (stringWriteNewCap oldCap curBs.length bs.length) (curBs ++ bs)
          (paMin - stringWritePhysNeed oldCap curBs.length bs.length)
          (saMin - stringWriteSlotsNeed oldCap curBs.length bs.length))
        hdrPtr srcPtr sdq bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [directWriteStrSpec, StringRecvAt]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hsrc_bnd⟩ => ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun bufPtr => ?_
  refine reaches_pull_exists_raw Nat (by sep_cancel; exact Entails.rfl) fun pa => ?_
  refine reaches_pull_exists_raw Nat (by sep_cancel; exact Entails.rfl) fun sa => ?_
  refine reaches_pull_pure_after_regs fun ⟨hpa, hsa⟩ => ?_
  refine exec_abi_tail_jump (rb0 := rb) (R := emp)
    (spec := stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
      pa sa m.mallocStackNeed m.reallocStackNeed)
    ?_ ?_ hsp (Nat.le_refl _) (hws bufPtr pa sa) rfl rfl {}
  · dsimp only [stringWriteStrSpec]
    exact intro_pure_in_tail_pre
      ⟨hx0, hx1, hx2, hsrc_bnd, hnewMax, Nat.le_trans hphys hpa, Nat.le_trans hslots hsa⟩
      (by sep_perm)
  · intro rb' _
    dsimp only [stringWriteStrSpec]
    rw [sepConj_emp]
    refine sepConj_mono_right _ ?_
    refine sepExists_elim fun bufPtr' => sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
    refine pure_sepConj_elim_left fun ⟨hx0', hpa', hsa'⟩ => ?_
    have hw0 : rb'.x0.truncate 32 = 0#32 := by rw [hx0']; rfl
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo srcPtr sdq bs ∗
        (StringBufAt m.Block hdrPtr (stringWriteNewCap oldCap curBs.length bs.length) bufPtr'
          (curBs ++ bs) ∗ m.Heap pa' sa')) ?_
    refine sepConj_mono_right _ ?_
    refine pure_sepConj_intro_left hw0 ?_
    refine Entails.trans ?_ (sepExists_intro _ bufPtr')
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Non-failing `Display::fmt` argument callback contract on `defaultFmtFlags`, `0#16`, `0#16`. -/
@[expose] def directFmtArgSpec (argStackNeed : Nat) (argRes preRecv postRecv : SepProp)
    (valPtr fmtPtr dataPtr vtablePtr : BitVec 64) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directFmtArgSpec

/-- Bridges `directFmtArgSpec` into `LinkPanicHookFmt3.fmtOneCbArgSpec` (`failed = false`). -/
theorem directFmtArg_to_oneCb {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {fn valPtr fmtPtr dataPtr vtablePtr : BitVec 64} {argStackNeed : Nat}
    {argRes preRecv postRecv : SepProp}
    (hok : AbiCallOk onExit fn ctx
      (directFmtArgSpec argStackNeed argRes preRecv postRecv valPtr fmtPtr dataPtr vtablePtr)) :
    AbiCallOk onExit fn ctx
      (fmtOneCbArgSpec argStackNeed argRes preRecv (fun failed => ⌜failed = false⌝ ∗ postRecv)
        valPtr fmtPtr dataPtr vtablePtr) := by
  refine AbiCallOk.conseq
    (spec := directFmtArgSpec argStackNeed argRes preRecv postRecv valPtr fmtPtr dataPtr vtablePtr)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ rb' => ?_) hok
  dsimp only [directFmtArgSpec, fmtOneCbArgSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine pure_sepConj_elim_left fun hw0 => ?_
  refine Entails.trans ?_ (sepExists_intro _ false)
  exact pure_sepConj_intro_left hw0 (pure_sepConj_intro_left rfl Entails.rfl)

/-! ## 2. `Formatter::pad`, `<str>`, `<&str>`, & `<String>` `Display::fmt` -/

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

/-- Direct `Formatter::pad` contract on `defaultFmtFlags`, `0#16`, `0#16`. -/
@[expose] def directFormatterPadSpec (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := Nat.max 80 wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ preRecv
  post := fun _ rb' =>
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directFormatterPadSpec

set_option maxRecDepth 8000 in
theorem direct_formatter_pad_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr writeStrFn strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (_hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad") ctx
      (directFormatterPadSpec wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr strPtr sdq bs) := by
  let cap := Nat.max 80 wsStackNeed
  rw [hsym_pad]; apply AbiCallOk.of_exact_stack; intro rb hsp
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _) _
  dsimp only [directFormatterPadSpec, formatterBytes]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo fmtPtr .full (leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
          (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
        ptsTo strPtr sdq bs ∗ preRecv)) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hx2, hfmt_align, hfmt_bnd, hstr_bnd⟩
  subst hx0
  have _hfmt16_align : (rb.x0 + 16#64).toNat % 4 = 0 := by
    have hadd : (rb.x0 + 16#64).toNat = rb.x0.toNat + 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  have _hcap80 : 80 ≤ cap := Nat.le_max_left 80 wsStackNeed
  have hcap_ws : wsStackNeed ≤ cap := Nat.le_max_right 80 wsStackNeed
  apply Reaches.with_ctx_ptsTo_discarded hvt_slot
  sym_stack_alloc 80
  sym_steps 10
  sym_branch _hbeq
  sym_step
  simp only [readSlice_zero_leBytes64_pair_append, word64OfBytesLE_leBytes64_pair_0,
    word64OfBytesLE_leBytes64_pair_8]
  sym_steps 8
  simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_leBytes64_pair_0,
    word64OfBytesLE_leBytes64_pair_8]
  sym_stack_free
  have hfront : ∀ (SB C Regs Tail : SepProp), (SB ∗ C ∗ Regs ∗ Tail) = (C ∗ Regs ∗ SB ∗ Tail) := by
    intro SB C Regs Tail
    rw [← sepConj_assoc, sepConj_comm SB C, sepConj_assoc,
      ← sepConj_assoc (P := SB), sepConj_comm SB Regs, sepConj_assoc]
  rw [hfront]
  refine step_atom_jump_br
    (atom := runtimeFormatterPadAtom) (pl := pl) (off := 0x268)
    (rn := .gpr 3#5) (entry := writeStrFn)
    (R := ptsTo rb.x0 .full (leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
        (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
      ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (rb0 := rb) (cap := cap)
    ?_ ?_ hcode_pad (by decide) (by decide) (by decide) (by decide) (by decide)
    ?_ ?_ hcap_ws hws ?_ ?_ ?_
  · dsimp only [directWriteStrSpec]
    exact intro_pure_in_tail_pre ⟨rfl, hx1, hx2, hstr_bnd⟩ (by sep_cancel)
  · intro _ _; dsimp only [directWriteStrSpec]; sep_cancel
  all_goals first | rfl | exact hsp | exact {}

/-- Direct `<str as Display>::fmt` contract (`displayStrSym`) on `defaultFmtFlags`, `0#16`, `0#16`. -/
@[expose] def directStrDisplaySpec (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr vtablePtr : BitVec 64) : AbiSpec where
  stackNeed := Nat.max 80 wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ preRecv
  post := fun _ rb' =>
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directStrDisplaySpec

theorem direct_str_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.symAddr displayStrSym) ctx
      (directStrDisplaySpec wsStackNeed preRecv postRecv strPtr sdq bs fmtPtr dataPtr vtablePtr) := by
  have hpad := direct_formatter_pad_ok wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr
    writeStrFn strPtr sdq bs hsym_pad hcode_pad hvt_align hvt_slot hws
  have _hven := hno_ven runtimeStrDisplayAtom.id 0x10
  rw [hsym_str]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [directStrDisplaySpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hfmt_align, hfmt_bnd, hstr_bnd⟩ => ?_
  sym_steps 4
  sym_jump
  refine exec_abi_tail_jump (rb0 := rb) (R := emp) ?_ ?_ hsp (Nat.le_refl _) hpad ?_ ?_ ?_
  · dsimp only [directFormatterPadSpec]
    exact intro_pure_in_tail_pre ⟨hx2, hx0, hx1, hfmt_align, hfmt_bnd, hstr_bnd⟩ (by sep_perm)
  · intro _ _; dsimp only [directFormatterPadSpec]; rw [sepConj_emp]; exact Entails.rfl
  all_goals first | rfl | exact {}

local macro "prove_cli_ref_str_display" strPtr:ident
    rdq:ident bs:ident href_align:ident href_bnd:ident hfmt_align:ident hfmt_bnd:ident
    hstr_bnd:ident hno_ven:ident hstr_disp:ident atom:ident : tactic => `(tactic| (
  have _hven := $hno_ven ($atom).id 0x10
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [directFmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_
  subst hx0
  have _hal := $href_align
  have _hbnd := $href_bnd
  sym_steps 4
  sym_jump
  refine exec_abi_tail_jump (rb0 := rb)
    (R := ptsTo rb.x0 $rdq (leBytes64 $strPtr ++ leBytes64 (BitVec.ofNat 64 ($bs).length)))
    ?_ ?_ hsp (Nat.le_refl _) $hstr_disp ?_ ?_ ?_
  · dsimp only [directStrDisplaySpec]
    exact intro_pure_in_tail_pre ⟨rfl, rfl, hx1, $hfmt_align, $hfmt_bnd, $hstr_bnd⟩ (by sep_perm)
  · intro _ _; dsimp only [directStrDisplaySpec]; sep_perm
  all_goals first | rfl | exact {}))

theorem direct_handshake_ref_str_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (refPtr strPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (rdq sdq : Dfrac) (bs : List (BitVec 8))
    (href_align : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_ref : ctx ⊢ CodeAtomLoaded handshakeRefStrDisplayAtom pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.atomAddr handshakeRefStrDisplayAtom.id) ctx
      (directFmtArgSpec (Nat.max 80 wsStackNeed)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs)
        preRecv postRecv refPtr fmtPtr dataPtr vtablePtr) := by
  have hstr_disp := direct_str_display_ok wsStackNeed preRecv postRecv strPtr sdq bs
    fmtPtr dataPtr vtablePtr writeStrFn hno_ven hsym_pad hsym_str hcode_pad hcode_str
    hvt_align hvt_slot hws
  prove_cli_ref_str_display strPtr rdq bs href_align href_bnd hfmt_align hfmt_bnd hstr_bnd
    hno_ven hstr_disp handshakeRefStrDisplayAtom

theorem direct_ratchet_ref_str_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (refPtr strPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (rdq sdq : Dfrac) (bs : List (BitVec 8))
    (href_align : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_ref : ctx ⊢ CodeAtomLoaded ratchetRefStrDisplayAtom pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.atomAddr ratchetRefStrDisplayAtom.id) ctx
      (directFmtArgSpec (Nat.max 80 wsStackNeed)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs)
        preRecv postRecv refPtr fmtPtr dataPtr vtablePtr) := by
  have hstr_disp := direct_str_display_ok wsStackNeed preRecv postRecv strPtr sdq bs
    fmtPtr dataPtr vtablePtr writeStrFn hno_ven hsym_pad hsym_str hcode_pad hcode_str
    hvt_align hvt_slot hws
  prove_cli_ref_str_display strPtr rdq bs href_align href_bnd hfmt_align hfmt_bnd hstr_bnd
    hno_ven hstr_disp ratchetRefStrDisplayAtom

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1
