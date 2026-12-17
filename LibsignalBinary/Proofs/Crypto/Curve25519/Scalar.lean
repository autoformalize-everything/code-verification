/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce -- proof-setup: allow-public-import

/-!
# Top-Level `Scalar` & `Scalar52` Bundle (`Scalar`)

Unifies placement invariants, persistent `.text` / `.rodata` contexts, and symbol-addressed
`AbiCallOk` contracts for all live `curve25519-dalek` `Scalar` and `Scalar52` entry points under
`LibsignalBinary`:
1. `Scalar::as_radix_16` and `Rev<Map<Range<usize>, Scalar::bits_le>>::nth` (`ScalarRecode`),
2. `Scalar52::montgomery_mul` (`Scalar52Mont`),
3. `Scalar::from_bytes_mod_order_wide` (`ScalarWide`), and
4. `Scalar::reduce` and `Scalar::from_bytes_mod_order` (`ScalarReduce`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches Entails)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Sym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont (scalar52MontgomeryMulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide (
  scalarFromBytesModOrderWideSym ScalarWideLoadedCtx ScalarWidePlacement
  scalarFromBytesModOrderWideStackSpec scalar_from_bytes_mod_order_wide_sym_stack_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce (
  scalarReduceSym scalarFromBytesModOrderSym ScalarReduceLoadedCtx ScalarReducePlacement
  scalarFromBytesModOrderSpec scalarFromBytesModOrderUninitSpec
  scalar_from_bytes_mod_order_sym_ok scalar_from_bytes_mod_order_uninit_ok
)

/-- Mangled symbol name for `<curve25519_dalek::scalar::Scalar>::as_radix_16`. -/
@[expose] def scalarAsRadix16Sym : String :=
  "_RNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16"

/-- Mangled symbol name for `<Rev<Map<Range<usize>, Scalar::bits_le>> as Iterator>::nth`. -/
@[expose] def scalarBitsLeRevNthSym : String :=
  "_RNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1M_"

/-- Unified placement invariants for all live `Scalar` and `Scalar52` entry points. -/
structure ScalarPlacement (pl : LinkPlacement) : Prop where
  sym_as_radix_16 :
    pl.symAddr scalarAsRadix16Sym =
      pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id := by decide
  sym_bits_le_rev_nth :
    pl.symAddr scalarBitsLeRevNthSym =
      pl.atomAddr rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom.id := by decide
  sym_mont_mul :
    pl.symAddr scalar52MontgomeryMulSym =
      pl.atomAddr rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id := by decide
  sym_black_box :
    pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide
  sym_wide :
    pl.symAddr scalarFromBytesModOrderWideSym =
      pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id := by decide
  sym_reduce :
    pl.symAddr scalarReduceSym =
      pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id := by decide
  sym_from_bytes_mod_order :
    pl.symAddr scalarFromBytesModOrderSym =
      pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id := by decide
  ven_wide_1f0 :
    pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x1f0 = none := by decide
  ven_wide_218 :
    pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x218 = none := by decide
  ven_wide_2dc :
    pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x2dc = none := by decide
  ven_mont_4a4 :
    pl.veneerAt rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id 0x4a4 = none := by decide
  ven_reduce :
    pl.veneerAt rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id 0x554 = none := by decide
  ven_from_bytes_mod_order :
    pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id 0x8 = none := by decide

theorem ScalarPlacement.toWide {pl : LinkPlacement} (hpl : ScalarPlacement pl) :
    ScalarWidePlacement pl :=
  { sym_wide := hpl.sym_wide, sym_mont_mul := hpl.sym_mont_mul,
    sym_black_box := hpl.sym_black_box, ven_wide_1f0 := hpl.ven_wide_1f0,
    ven_wide_218 := hpl.ven_wide_218, ven_wide_2dc := hpl.ven_wide_2dc,
    ven_mont_4a4 := hpl.ven_mont_4a4 }

theorem ScalarPlacement.toReduce {pl : LinkPlacement} (hpl : ScalarPlacement pl) :
    ScalarReducePlacement pl :=
  { sym_black_box := hpl.sym_black_box, sym_reduce := hpl.sym_reduce,
    sym_from_bytes_mod_order := hpl.sym_from_bytes_mod_order,
    ven_reduce := hpl.ven_reduce, ven_from_bytes_mod_order := hpl.ven_from_bytes_mod_order }

/-- Unified persistent loaded `.text` and `.rodata` context for all live `Scalar` / `Scalar52`
    entry points. -/
@[expose] def ScalarLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl ∗
  CodeAtomLoaded
    rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl ∗
  ScalarWideLoadedCtx pl ∗
  ScalarReduceLoadedCtx pl

instance instSepPersistentScalarLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarLoadedCtx pl) := by
  unfold ScalarLoadedCtx; infer_instance

private theorem abiCallOk_mono_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx ctx' : SepProp} {spec : AbiSpec} (h : ctx ⊢ ctx')
    (hok : AbiCallOk onExit entry ctx' spec) : AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hle
  exact Reaches.mono_pre (AtomSep.sepConj_mono_left _ h) (hok rb cap hsp hle)

theorem scalar_from_bytes_mod_order_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarPlacement pl) (hctx : ctx ⊢ ScalarLoadedCtx pl)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarFromBytesModOrderSpec inPtr sretPtr dq bs) := by
  refine abiCallOk_mono_ctx (Entails.trans hctx ?_)
    (scalar_from_bytes_mod_order_sym_ok onExit pl inPtr sretPtr dq bs hpl.toReduce)
  unfold ScalarLoadedCtx; sep_cancel

theorem scalar_from_bytes_mod_order_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarPlacement pl) (hctx : ctx ⊢ ScalarLoadedCtx pl)
    (stackNeed : Nat) (inPtr sretPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) (hstack : 192 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarFromBytesModOrderUninitSpec stackNeed inPtr sretPtr bs) := by
  refine abiCallOk_mono_ctx (Entails.trans hctx ?_)
    (scalar_from_bytes_mod_order_uninit_ok onExit pl stackNeed inPtr sretPtr bs hlen hstack
      hpl.toReduce)
  unfold ScalarLoadedCtx; sep_cancel

theorem scalar_from_bytes_mod_order_wide_stack_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarPlacement pl) (hctx : ctx ⊢ ScalarLoadedCtx pl)
    {stackNeed : Nat} (hstack : 448 ≤ stackNeed := by decide)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarFromBytesModOrderWideStackSpec stackNeed inPtr sretPtr dq bs) :=
  scalar_from_bytes_mod_order_wide_sym_stack_ok hpl.toWide
    (Entails.trans hctx (by unfold ScalarLoadedCtx; sep_cancel))
    hstack inPtr sretPtr dq bs

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar
