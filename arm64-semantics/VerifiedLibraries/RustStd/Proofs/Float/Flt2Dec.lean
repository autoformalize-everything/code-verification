/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragon
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecParts

/-!
# Closed `<f64 as core::fmt::Display>::fmt` Contract (`VerifiedLibraries.RustStd.Proofs.Float.Flt2Dec`)

Composes `Flt2DecParts` (Grisu3 fast path + `digits_to_dec_str` + `Formatter::write_formatted_parts`
+ `Formatter::pad_formatted_parts` + `float_to_decimal_common_shortest::<f64>` + `<f64 as Display>::fmt`)
with `Flt2DecDragon` (`dragon::format_shortest` + `Big32x40` bignum fallback) into a single
turnkey `AbiCallOk` theorem `f64_display_fmt_closed_sym_ok` requiring only `F64DisplayLoadedCtx`,
`memset`, and an abstract `FmtBufWriter`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.Float

/-- Full persistent loaded context for `<f64 as core::fmt::Display>::fmt`, combining the Grisu3
    fast path, `digits_to_dec_str`, `Formatter::{write,pad}_formatted_parts`, and the Dragon
    bignum fallback (`dragon::format_shortest`, `dragon::mul_pow10`, `Big32x40`). -/
@[expose] def F64DisplayLoadedCtx (pl : LinkPlacement) : SepProp :=
  FloatFmtPartsLoadedCtx pl ∗ DragonLoadedCtx pl

instance (pl : LinkPlacement) : SepPersistent (F64DisplayLoadedCtx pl) := by
  unfold F64DisplayLoadedCtx; infer_instance

/-- Stack requirement for closed `<f64 as core::fmt::Display>::fmt` with the Dragon fallback
    (`dragonStackNeed = 1712`). -/
@[expose] def f64DisplayClosedStackNeed (writerStackNeed : Nat) : Nat :=
  floatToDecShortestStackNeed writerStackNeed 1712

/-- Closed symbol-addressed `AbiCallOk` contract for `<f64 as core::fmt::Display>::fmt`:
    discharges the Dragon fallback internally via `dragon_format_shortest_pure_sym_ok`,
    emitting `pureF64Display bits` (which satisfies `pureF64DecimalDigits_rounds_ties_to_even`
    on every finite non-zero `f64`) to any abstract `FmtBufWriter`. -/
theorem f64_display_fmt_closed_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx)
    (hven_mp2 : pl.veneerAt rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id 0x74 = none)
    (hven_mp10 : ∀ off ∈ [0x158, 0x160, 0x17c, 0x190, 0x1a4, 0x1b8],
      pl.veneerAt rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id off = none)
    (hven_fs : ∀ off ∈ [0x17c, 0x188, 0x194, 0x1b8, 0x414, 0x454, 0x4a8, 0x930, 0x1d0, 0x1dc, 0x1e8, 0x9b8, 0xa0c],
      pl.veneerAt rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id off = none)
    (hctx : Ctx ⊢ F64DisplayLoadedCtx pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") Ctx (memsetSpec oldBs))
    (valPtr fmtPtr bufPtr : BitVec 64) (dq : Dfrac) (bits : BitVec 64) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr f64DisplayFmtSym) Ctx
      (f64DisplayFmtSpec w 1712 valPtr fmtPtr bufPtr dq bits curBs) := by
  have hparts : Ctx ⊢ FloatFmtPartsLoadedCtx pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hdrag : Ctx ⊢ DragonLoadedCtx pl :=
    Entails.trans hctx (sepConj_elim_right _ _)
  have hdragon_sym :
      pl.symAddr dragonFormatShortestSym =
        pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id →
      AbiCallOk onExit (pl.symAddr f64DisplayFmtSym) Ctx
        (f64DisplayFmtSpec w 1712 valPtr fmtPtr bufPtr dq bits curBs) := by
    intro hsym
    refine f64_display_fmt_sym_ok w 1712 hparts ?_ valPtr fmtPtr bufPtr dq bits curBs
    intro dbits dsign d hdec sretPtr decPtr dBufPtr ddq bufLen
    exact dragon_format_shortest_pure_sym_ok hsym hven_mp2 hven_mp10 hven_fs hdrag hmemset
      hdec sretPtr decPtr dBufPtr ddq bufLen
  have hdrag_sym : DragonLoadedCtx pl ⊢ ⌜pl.symAddr dragonFormatShortestSym =
      pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id⌝ := by
    dsimp only [DragonLoadedCtx]
    exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  have hpure : Ctx ⊢ ⌜pl.symAddr dragonFormatShortestSym =
      pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id⌝ :=
    Entails.trans hdrag hdrag_sym
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.pure_left fun hsym => hdragon_sym hsym rb cap hsp hcap)
  have hdup : Ctx ⊢ Ctx ∗ Ctx := Entails.of_eq (pers_dup Ctx)
  refine Entails.trans (sepConj_mono (Entails.trans hdup (sepConj_mono hpure Entails.rfl)) Entails.rfl) ?_
  sep_perm

end VerifiedLibraries.RustStd

end
