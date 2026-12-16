/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 -- proof-setup: allow-public-import

/-!
# Compositional Non-Failing `core::fmt::write` Loop (`Cli.LinkExtProtocol2c`)

Specializes `LinkPanicHookFmt3.fmt_loop_*` (`rNvNtCs2kXltWtc1W_4core3fmt5writeAtom`) to
non-failing receiver transitions (`preRecv → midRecv → postRecv`, `w0 = 0#32`) under
`directWriteStrSpec` and `directFmtArgSpec` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  ptsTo pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_mono_right sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.RustStd (rNvNtCs2kXltWtc1W_4core3fmt5writeAtom)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (
  FmtLoopCallee FmtLoopFrame FmtLoopPost FmtLoopRegs fmtLoopWriteStrSpec
  fmt_loop_arg_at_74 fmt_loop_end_68 fmt_loop_entry fmt_loop_lit_at_74 fmt_loop_step_68
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  directFmtArgSpec directFmtArg_to_oneCb directWriteStrSpec
)

/-- Loop register invariant across `core::fmt::write` format-template steps. -/
abbrev DirectFmtRegs := FmtLoopRegs

/-- Saved callee registers + vtable slot inside `core::fmt::write`. -/
abbrev DirectFmtCallee := FmtLoopCallee

/-- Spatial frame across `core::fmt::write` loop iterations with current receiver `curRecv`. -/
abbrev DirectFmtFrame := FmtLoopFrame

/-- Return postcondition of non-failing `core::fmt::write` (`w0 = 0#32`). -/
abbrev DirectFmtPost (rb : MachineRegs) (cap : Nat) (invRes postRecv : SepProp) :
    BitVec 64 → SepProp :=
  FmtLoopPost rb cap invRes (fun w0 => ⌜w0 = 0#32⌝ ∗ postRecv)

private theorem direct_step_err {midRecv postRecv : SepProp} :
    (⌜true = false⌝ ∗ midRecv) ⊢ (⌜(1#32 : BitVec 32) = 0#32⌝ ∗ postRecv) :=
  pure_sepConj_elim_left fun h => by cases h

private theorem direct_step_ok {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {vtablePtr writeStrFn : BitVec 64} {rb rb_n : MachineRegs} {cap : Nat}
    {invRes midRecv : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes midRecv) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes (⌜false = false⌝ ∗ midRecv))
      post :=
  Reaches.mono_pre (P' := ⌜false = false⌝ ∗
      (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes midRecv))
    (by dsimp only [DirectFmtFrame, FmtLoopFrame]; sep_perm) (Reaches.pure_left fun _ => hk)

/-- Step a `< 0x80` literal run from `+0x74` (`+116`) to `+0x68` (`+104`) in `core::fmt::write`. -/
theorem direct_fmt_lit_at_74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap wsStackNeed : Nat) (invRes preRecv midRecv postRecv : SepProp)
    (dataPtr argsPtr curPtr : BitVec 64) (litBs : List (BitVec 8)) (idx : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap)
    (hcap_ws : wsStackNeed ≤ cap - 112)
    (hlen_hi : litBs.length < 128) (hlit_bnd : (curPtr + 1#64).toNat + litBs.length ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hlit : ctx ⊢ ptsTo (curPtr + 1#64) .discarded litBs)
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv midRecv dataPtr (curPtr + 1#64) .discarded litBs))
    (hx2 : rb_m.x2 = curPtr) (hx8 : rb_m.x8 = BitVec.zeroExtend 64 (BitVec.ofNat 8 litBs.length))
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x22 = (curPtr + 1#64) + BitVec.ofNat 64 litBs.length →
      DirectFmtRegs vtablePtr writeStrFn rb rb_n dataPtr argsPtr idx →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
        (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes midRecv)
        (DirectFmtPost rb cap invRes postRecv)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes preRecv)
      (DirectFmtPost rb cap invRes postRecv) := by
  have hws' : AbiCallOk onExit writeStrFn ctx
      (fmtLoopWriteStrSpec wsStackNeed preRecv (fun f => ⌜f = false⌝ ∗ midRecv)
        dataPtr (curPtr + 1#64) .discarded litBs) := by
    refine AbiCallOk.conseq
      (spec := directWriteStrSpec wsStackNeed preRecv midRecv dataPtr (curPtr + 1#64) .discarded litBs)
      (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ rb' => ?_) hws
    dsimp only [directWriteStrSpec, fmtLoopWriteStrSpec]
    refine sepConj_mono_right _ (pure_sepConj_elim_left fun hw0 => ?_)
    refine Entails.trans ?_
      (sepExists_intro (fun f => ⌜rb'.x0.truncate 32 = if f then 1#32 else 0#32⌝ ∗ ⌜f = false⌝ ∗ midRecv) false)
    exact pure_sepConj_intro_left hw0 (pure_sepConj_intro_left rfl Entails.rfl)
  exact fmt_loop_lit_at_74 vtablePtr writeStrFn rb rb_m cap wsStackNeed invRes preRecv
    (fun f => ⌜f = false⌝ ∗ midRecv) (fun w0 => ⌜w0 = 0#32⌝ ∗ postRecv)
    dataPtr argsPtr curPtr litBs idx hsp hsp_bound hcap112 hcap_ws hlen_hi hlit_bnd hcode hlit
    hws' hx2 hx8 hregs direct_step_err fun rb_n hx22_n hregs_n =>
      direct_step_ok (hk rb_n hx22_n hregs_n)

/-- Step a `0xc0` default-placeholder argument from `+0x74` (`+116`) to `+0x68` (`+104`). -/
theorem direct_fmt_arg_at_74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap argStackNeed : Nat)
    (invRes argRes restRes slotRest preRecv midRecv postRecv : SepProp)
    (dataPtr argsPtr curPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (idx : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap)
    (hcap_arg : argStackNeed ≤ cap - 112) (hidx_lt : 16 * idx < 2 ^ 64)
    (hslot_align : (argsPtr + BitVec.ofNat 64 (16 * idx)).toNat % 8 = 0)
    (hslot_eq : invRes =
      (ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ slotRest))
    (hres_eq : invRes = (argRes ∗ restRes))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (directFmtArgSpec argStackNeed argRes preRecv midRecv valPtr fmtPtr dataPtr vtablePtr))
    (hx2 : rb_m.x2 = curPtr) (hx8 : rb_m.x8 = 0xc0#64)
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x22 = curPtr + 1#64 →
      DirectFmtRegs vtablePtr writeStrFn rb rb_n dataPtr argsPtr (idx + 1) →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
        (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes midRecv)
        (DirectFmtPost rb cap invRes postRecv)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes preRecv)
      (DirectFmtPost rb cap invRes postRecv) :=
  fmt_loop_arg_at_74 vtablePtr writeStrFn rb rb_m cap argStackNeed invRes argRes restRes slotRest
    preRecv (fun f => ⌜f = false⌝ ∗ midRecv) (fun w0 => ⌜w0 = 0#32⌝ ∗ postRecv)
    dataPtr argsPtr curPtr valPtr fmtFn adq idx hsp hsp_bound hcap112 hcap_arg hidx_lt hslot_align
    hslot_eq hres_eq hcode (fun fmtPtr hfa hfb => directFmtArg_to_oneCb (hfmt_fn fmtPtr hfa hfb))
    hx2 hx8 hregs direct_step_err fun rb_n hx22_n hregs_n => direct_step_ok (hk rb_n hx22_n hregs_n)

/-- Read a non-zero tag byte at `+0x68` (`+104`) and advance to `+0x74` (`+116`). -/
theorem direct_fmt_step_68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap : Nat) (invRes curRecv postRecv : SepProp)
    (dataPtr argsPtr : BitVec 64) (atom : ObjDataAtom) (off idx : Nat)
    (tag : BitVec 8) (htag_ne : tag ≠ 0#8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (htag : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded [tag])
    (hx22 : rb_m.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x2 = pl.atomAddr atom.id + BitVec.ofNat 64 off →
      rb_n.x8 = BitVec.zeroExtend 64 tag →
      DirectFmtRegs vtablePtr writeStrFn rb rb_n dataPtr argsPtr idx →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
        (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes curRecv)
        (DirectFmtPost rb cap invRes postRecv)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes curRecv)
      (DirectFmtPost rb cap invRes postRecv) :=
  fmt_loop_step_68 vtablePtr writeStrFn rb rb_m cap invRes curRecv
    (fun w0 => ⌜w0 = 0#32⌝ ∗ postRecv) dataPtr argsPtr atom off idx tag htag_ne hcode htag hx22
    hregs hk

/-- Read the terminating `0x00#8` tag at `+0x68` (`+104`) and return `w0 = 0` via `+0x198`. -/
theorem direct_fmt_end_68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap : Nat) (invRes postRecv : SepProp)
    (dataPtr argsPtr : BitVec 64) (atom : ObjDataAtom) (off idx : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hnul : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded [0x00#8])
    (hx22 : rb_m.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes postRecv)
      (DirectFmtPost rb cap invRes postRecv) :=
  fmt_loop_end_68 vtablePtr writeStrFn rb rb_m cap invRes postRecv
    (fun w0 => ⌜w0 = 0#32⌝ ∗ postRecv) dataPtr argsPtr atom off idx hsp hsp_bound hcap112 hcode hnul
    hx22 hregs (pure_sepConj_intro_left rfl Entails.rfl)

/-- Enter `core::fmt::write` on a multi-argument template whose first tag byte is `firstTag ≠ 0`. -/
theorem direct_fmt_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb : MachineRegs) (cap : Nat) (invRes preRecv postRecv : SepProp)
    (dataPtr tplPtr argsPtr : BitVec 64) (firstTag : BitVec 8)
    (hsp : rb.sp.toNat % 16 = 0) (hcap112 : 112 ≤ cap)
    (hargs_align : argsPtr.toNat % 8 = 0) (htag_ne : firstTag ≠ 0#8)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hx0 : rb.x0 = dataPtr) (hx1 : rb.x1 = vtablePtr) (hx2 : rb.x2 = tplPtr) (hx3 : rb.x3 = argsPtr)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (htag : ctx ⊢ ptsTo tplPtr .discarded [firstTag])
    (hk : ∀ (rb_m : MachineRegs), 112 ≤ rb.sp.toNat →
      rb_m.x2 = tplPtr → rb_m.x8 = BitVec.zeroExtend 64 firstTag →
      DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr 0 →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
        (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes preRecv)
        (DirectFmtPost rb cap invRes postRecv)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ preRecv)
      (DirectFmtPost rb cap invRes postRecv) :=
  fmt_loop_entry vtablePtr writeStrFn rb cap invRes preRecv
    (fun w0 => ⌜w0 = 0#32⌝ ∗ postRecv) dataPtr tplPtr argsPtr firstTag hsp hcap112 hargs_align
    htag_ne hvt_align hvt_slot hx0 hx1 hx2 hx3 hcode htag hk

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2c
