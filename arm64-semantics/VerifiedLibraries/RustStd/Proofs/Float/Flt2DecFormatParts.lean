/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisu
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecDisplay

import VerifiedLibraries.RustStd.Generated.RustStdAtoms
meta import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDigitsToDecStrV4
import ProofLib.Object.ReifyAtom
import ProofLib.ABI.FrameAuto

/-!
# Rust `flt2dec` Parts Formatting & `<f64 as Display>::fmt` (`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecFormatParts`)

Proves placement-parametric `AbiCallOk` contracts over a generic infallible-within-budget
`FmtBufWriter` (convertible from any deterministic `FmtWriteVtable`) for:
1. `core::num::imp::flt2dec::digits_to_dec_str` (`Flt2DecDigitsToDecStrV4`)
2. `core::fmt::Formatter::write_formatted_parts` (`AtomSep` `sym_*`, `Part::Zero`/`Part::Copy`)
3. `core::fmt::Formatter::pad_formatted_parts` unpadded fast path (`width = 0#16`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib
open VerifiedLibraries.RustStd.Pure.Float

/-! ## 0. Reified Code & `.rodata` Atoms, Symbols, and Loaded Context -/

@[expose] def digitsToDecStrAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec17digits_to_dec_strAtom"

@[expose] def fmtWritePartsAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter21write_formatted_partsAtom"

@[expose] def fmtPadPartsAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter19pad_formatted_partsAtom"

@[expose] def floatToDecShortestAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rINvNtNtCs2kXltWtc1W_4core3fmt5float32float_to_decimal_common_shortestdEB6Atom"

@[expose] def f64DisplayFmtAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvXs7_NtNtCs2kXltWtc1W_4core3fmt5floatdNtB7_7Display3fmtAtom"

@[expose] def fltMinusAtom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_17Atom"

@[expose] def fltPlusAtom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_18Atom"

@[expose] def fltNanAtom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_19Atom"

@[expose] def fltInfAtom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_20Atom"

@[expose] def fltZeroAtom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_21Atom"

@[expose] def fltZeroDotAtom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_22Atom"

@[expose] def fltZero64Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_106Atom"

@[expose] def fltDotAtom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_205Atom"

abbrev digitsToDecStrSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec17digits_to_dec_str"

abbrev fmtWritePartsSym : String :=
  "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter21write_formatted_parts"

abbrev fmtPadPartsSym : String :=
  "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter19pad_formatted_parts"

abbrev floatToDecShortestSym : String :=
  "_RINvNtNtCs2kXltWtc1W_4core3fmt5float32float_to_decimal_common_shortestdEB6_"

abbrev flt2decDragonSym : String :=
  "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortest"

abbrev f64DisplayFmtSym : String :=
  "_RNvXs7_NtNtCs2kXltWtc1W_4core3fmt5floatdNtB7_7Display3fmt"

/-- Persistent loaded context bundling Grisu3 + all `Flt2DecParts` code and `.rodata` atoms
    together with internal symbol resolutions and no-veneer obligations. -/
@[expose] def FloatFmtPartsLoadedCtx (pl : LinkPlacement) : SepProp :=
  GrisuLoadedCtx pl ∗
  CodeAtomLoaded digitsToDecStrAtom pl ∗
  CodeAtomLoaded fmtWritePartsAtom pl ∗
  CodeAtomLoaded fmtPadPartsAtom pl ∗
  CodeAtomLoaded floatToDecShortestAtom pl ∗
  CodeAtomLoaded f64DisplayFmtAtom pl ∗
  RODataAtomLoaded fltMinusAtom pl ∗
  RODataAtomLoaded fltPlusAtom pl ∗
  RODataAtomLoaded fltNanAtom pl ∗
  RODataAtomLoaded fltInfAtom pl ∗
  RODataAtomLoaded fltZeroAtom pl ∗
  RODataAtomLoaded fltZeroDotAtom pl ∗
  RODataAtomLoaded fltZero64Atom pl ∗
  RODataAtomLoaded fltDotAtom pl ∗
  ⌜pl.symAddr grisuFormatShortestSym = pl.atomAddr grisuFormatShortestAtom.id ∧
    pl.symAddr digitsToDecStrSym = pl.atomAddr digitsToDecStrAtom.id ∧
    pl.symAddr f64DisplayFmtSym = pl.atomAddr f64DisplayFmtAtom.id ∧
    (∀ off ∈ [0x1a4, 0x200, 0x218, 0x268], pl.veneerAt floatToDecShortestAtom.id off = none) ∧
    pl.veneerAt fmtPadPartsAtom.id 0x6c = none ∧
    pl.veneerAt f64DisplayFmtAtom.id 0x1c = none⌝

instance (pl : LinkPlacement) : SepPersistent (FloatFmtPartsLoadedCtx pl) := by
  unfold FloatFmtPartsLoadedCtx; infer_instance

/-! ## 1. Generic `FmtBufWriter`, Unpadded `Formatter`, `flt2dec::Part`, `Formatted`, & Dragon Interface -/

/-- AAPCS64 specification for an infallible-within-budget `core::fmt::Write::write_str` method
    that appends `bs` to the writer's accumulated byte buffer `curBs`. -/
@[expose] def fmtBufWriteStrSpec (stackNeed : Nat)
    (state : BitVec 64 → List (BitVec 8) → SepProp)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (curBs bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr dq bs ∗ state dataPtr curBs
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ ptsTo strPtr dq bs ∗ state dataPtr (curBs ++ bs)

#derive_abi_frames fmtBufWriteStrSpec

/-- Abstract infallible-within-budget byte-appending `core::fmt::Write` writer
    for `core::fmt::Formatter::{write_formatted_parts, pad_formatted_parts}` and `<f64 as Display>::fmt`. -/
structure FmtBufWriter (onExit : ProcessOutcome → Prop) (ctx : SepProp) where
  vtablePtr     : BitVec 64
  writeStrFn    : BitVec 64
  stackNeed     : Nat
  state         : BitVec 64 → List (BitVec 8) → SepProp
  limit         : Nat
  hvtable_bound : vtablePtr.toNat + 0x20 ≤ 2 ^ 64
  hvtable_align : vtablePtr.toNat % 8 = 0
  hvtable_slot  : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (Arm64.leBytes64 writeStrFn)
  hwrite_str    : ∀ (dataPtr strPtr : BitVec 64) (dq : Dfrac) (curBs bs : List (BitVec 8)),
    curBs.length + bs.length ≤ limit →
    AbiCallOk onExit writeStrFn ctx (fmtBufWriteStrSpec stackNeed state dataPtr strPtr dq curBs bs)

/-- Convert any `FmtWriteVtable` whose `onWrite` deterministically succeeds with
    `s' = f (curBs ++ bs)` whenever `curBs.length + bs.length ≤ limit` into a `FmtBufWriter`. -/
@[expose] def FmtBufWriter.ofFmtWriteVtable {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (f : List (BitVec 8) → σ) (limit : Nat)
    (honWrite : ∀ curBs bs s' failed, curBs.length + bs.length ≤ limit →
      vt.onWrite (f curBs) bs s' failed → failed = false ∧ s' = f (curBs ++ bs)) :
    FmtBufWriter onExit ctx where
  vtablePtr := vt.vtablePtr
  writeStrFn := vt.writeStrFn
  stackNeed := vt.stackNeed
  state := fun dataPtr curBs => vt.recv dataPtr (f curBs) false
  limit := limit
  hvtable_bound := vt.hvtable_bound
  hvtable_align := vt.hvtable_align
  hvtable_slot := vt.hvtable_slot
  hwrite_str := fun dataPtr strPtr dq curBs bs hlim => by
    refine AbiCallOk.conseq
      (spec := fmtWriteStrSpec vt.stackNeed vt.recv vt.onWrite dataPtr strPtr dq bs (f curBs))
      (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
      (vt.hwrite_str dataPtr strPtr dq bs (f curBs))
    · dsimp only [fmtBufWriteStrSpec, fmtWriteStrSpec]
      exact Entails.rfl
    · dsimp only [fmtBufWriteStrSpec, fmtWriteStrSpec]
      rw [sepConj_comm, sepExists_sepConj_left]
      refine sepExists_elim fun failed => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun s' => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hw, hr⟩ => ?_
      rcases honWrite curBs bs s' failed hlim hw with ⟨rfl, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      refine pure_sepConj_intro_left hr ?_
      sep_perm

/-- Spatial ownership of a 24-byte unpadded `core::fmt::Formatter`
    (`flags = 0x60000020#32`, `width = 0#16`, `prec = 0#16`). -/
@[expose] def UnpaddedFmtOwn (fmtPtr bufPtr vtPtr : BitVec 64) : SepProp :=
  ⌜fmtPtr ≠ 0#64 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  ptsTo fmtPtr .full (formatterBytes bufPtr vtPtr 0x60000020#32 0#16 0#16)

/-- A `core::num::imp::flt2dec::Part<'a>` restricted to the two variants produced by
    `digits_to_dec_str` and `float_to_decimal_common_shortest` (`Part::Zero` and `Part::Copy`). -/
inductive FmtPart where
  | zero (n : Nat)
  | copy (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))

/-- Byte sequence emitted by a single `FmtPart`. -/
@[expose] def FmtPart.bytes : FmtPart → List (BitVec 8)
  | .zero n => List.replicate n 0x30#8
  | .copy _ _ bs => bs

/-- Concatenated byte sequence emitted by a list of `FmtPart`s. -/
@[expose] def fmtPartsBytes : List FmtPart → List (BitVec 8)
  | [] => []
  | p :: rest => p.bytes ++ fmtPartsBytes rest

/-- Spatial ownership of a single 24-byte `Part<'a>` slot at `p` (including any non-empty
    `Part::Copy` backing slice with fractional permission `dq`). -/
@[expose] def FmtPartSlotOwn (p : BitVec 64) : FmtPart → SepProp
  | .zero n =>
    ⌜n < 2 ^ 64⌝ ∗
    ptsTo p .full (Arm64.leBytes16 0#16) ∗
    ptsToUninit (p + 2#64) 6 ∗
    ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 n) ∗
    ptsToUninit (p + 16#64) 8
  | .copy ptr dq bs =>
    ⌜bs.length < 2 ^ 64 ∧ (0 < bs.length → ptr.toNat + bs.length ≤ 2 ^ 64)⌝ ∗
    ptsTo p .full (Arm64.leBytes16 2#16) ∗
    ptsToUninit (p + 2#64) 6 ∗
    ptsToU64 (p + 8#64) .full ptr ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if 0 < bs.length then ptsTo ptr dq bs else emp)

/-- Spatial ownership of a contiguous array of 24-byte `Part<'a>` slots starting at `p`. -/
@[expose] def FmtPartsOwn (p : BitVec 64) : List FmtPart → SepProp
  | [] => emp
  | part :: rest => FmtPartSlotOwn p part ∗ FmtPartsOwn (p + 24#64) rest

/-- Spatial ownership of a 32-byte `Formatted<'a>` struct at `fPtr`:
    `[sign.ptr@+0, sign.len@+8, parts.ptr@+16, parts.len@+24]`. -/
@[expose] def FormattedOwn (fPtr : BitVec 64) (signPtr : BitVec 64) (sdq : Dfrac)
    (signBs : List (BitVec 8)) (partsPtr : BitVec 64) (parts : List FmtPart) : SepProp :=
  ⌜signBs.length < 2 ^ 64 ∧ (0 < signBs.length → signPtr.toNat + signBs.length ≤ 2 ^ 64) ∧
    24 * parts.length < 2 ^ 64 ∧ partsPtr.toNat + 24 * parts.length ≤ 2 ^ 64 ∧
    fPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 fPtr .full signPtr ∗
  ptsToU64 (fPtr + 8#64) .full (BitVec.ofNat 64 signBs.length) ∗
  ptsToU64 (fPtr + 16#64) .full partsPtr ∗
  ptsToU64 (fPtr + 24#64) .full (BitVec.ofNat 64 parts.length) ∗
  (if 0 < signBs.length then ptsTo signPtr sdq signBs else emp) ∗
  FmtPartsOwn partsPtr parts

/-- Abstract `AbiSpec` for `flt2dec::strategy::dragon::format_shortest` matching
    `dragonShortest`. -/
@[expose] def flt2decDragonSpec (stackNeed : Nat)
    (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (d : Decoded) (bufLen : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0 = decPtr ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bufLen ∧
      sretPtr.toNat + 18 ≤ 2 ^ 64 ∧
      bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧
      17 ≤ bufLen ∧ bufLen < 2 ^ 64⌝ ∗
    FltDecodedOwn decPtr ddq d ∗
    ptsToUninit sretPtr 18 ∗
    ptsToUninit bufPtr bufLen
  post := fun _ _ =>
    let res := dragonShortest d
    let ds := res.1.map (fun c => BitVec.ofNat 8 (0x30 + c))
    let kFinal := BitVec.ofInt 16 res.2
    FltDecodedOwn decPtr ddq d ∗
    ptsToU64 sretPtr .full bufPtr ∗
    ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 ds.length) ∗
    ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 kFinal) ∗
    ptsTo bufPtr .full ds ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 ds.length) (bufLen - ds.length)

#derive_abi_frames flt2decDragonSpec

/-! ## 2. `digits_to_dec_str` (`Flt2DecDigitsToDecStrV4`) -/

/-- Exact `FmtPart` list emitted by `digits_to_dec_str(digits, exp, frac_digits = 0, partsBuf)`
    into `partsBuf` (at most 3 parts, using `.rodata` addresses `dotAddr` for `"."` and
    `zeroDotAddr` for `"0."`). -/
@[expose] def digitsToDecStrParts (dotAddr zeroDotAddr digitsPtr : BitVec 64)
    (ds : List Nat) (exp : Int) : List FmtPart :=
  let asciiDigits := digitsToAscii ds
  if exp ≤ 0 then
    [.copy zeroDotAddr .discarded [0x30#8, 0x2E#8],
     .zero (-exp).toNat,
     .copy digitsPtr .full asciiDigits]
  else if exp.toNat < ds.length then
    [.copy digitsPtr .full (asciiDigits.take exp.toNat),
     .copy dotAddr .discarded [0x2E#8],
     .copy (digitsPtr + BitVec.ofNat 64 exp.toNat) .full (asciiDigits.drop exp.toNat)]
  else
    [.copy digitsPtr .full asciiDigits,
     .zero (exp.toNat - ds.length)]

theorem digitsToDecStrParts_bytes (dotAddr zeroDotAddr digitsPtr : BitVec 64)
    (ds : List Nat) (exp : Int) :
    fmtPartsBytes (digitsToDecStrParts dotAddr zeroDotAddr digitsPtr ds exp) =
      pureDigitsToDecStr false ds exp := by
  unfold digitsToDecStrParts pureDigitsToDecStr
  dsimp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
  split
  · simp [fmtPartsBytes, FmtPart.bytes]
  · split
    · simp [fmtPartsBytes, FmtPart.bytes, List.append_assoc]
    · simp [fmtPartsBytes, FmtPart.bytes]

theorem digitsToDecStrParts_length_le3 (dotAddr zeroDotAddr digitsPtr : BitVec 64)
    (ds : List Nat) (exp : Int) :
    (digitsToDecStrParts dotAddr zeroDotAddr digitsPtr ds exp).length ≤ 3 := by
  unfold digitsToDecStrParts
  split
  · simp
  · split <;> simp

/-- `AbiSpec` for `core::num::imp::flt2dec::digits_to_dec_str` with `frac_digits = 0`
    and `partsBuf` of 4 slots (`96` bytes). -/
@[expose] def digitsToDecStrSpec (pl : LinkPlacement)
    (digitsPtr partsPtr : BitVec 64) (ds : List Nat) (exp : Int) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = digitsPtr ∧
      rb.x1 = BitVec.ofNat 64 ds.length ∧
      rb.x2 = (BitVec.ofInt 16 exp).zeroExtend 64 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = partsPtr ∧
      rb.x5 = 4#64 ∧
      ds ≠ [] ∧
      1 ≤ ds.head! ∧
      ds.head! < 10 ∧
      ds.length ≤ 17 ∧
      -1000 ≤ exp ∧ exp ≤ 1000 ∧
      digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧
      partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
    ptsTo digitsPtr .full (digitsToAscii ds) ∗
    ptsToUninit partsPtr 96
  post := fun _ rb' =>
    let parts := digitsToDecStrParts
      (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) digitsPtr ds exp
    ⌜rb'.x0 = partsPtr ∧ rb'.x1 = BitVec.ofNat 64 parts.length⌝ ∗
    FmtPartsOwn partsPtr parts ∗
    ptsToUninit (partsPtr + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length)

#derive_abi_frames digitsToDecStrSpec

/-! ## 3. `Formatter::write_formatted_parts` & `Formatter::pad_formatted_parts` Specs -/

/-- Stack requirement of `Formatter::write_formatted_parts` over a `FmtBufWriter`. -/
@[expose] def writeFormattedPartsStackNeed (writeStrStackNeed : Nat) : Nat :=
  112 + writeStrStackNeed

/-- `AbiSpec` for `Formatter::write_formatted_parts(bufPtr, vtPtr, formattedPtr)` over
    a bounded `FmtBufWriter` (`curBs.length + signBs.length + partsBytes.length ≤ w.limit`). -/
@[expose] def writeFormattedPartsSpec {onExit : ProcessOutcome → Prop} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx)
    (bufPtr fPtr signPtr : BitVec 64) (sdq : Dfrac) (signBs : List (BitVec 8))
    (partsPtr : BitVec 64) (parts : List FmtPart) (curBs : List (BitVec 8)) : AbiSpec where
  stackNeed := writeFormattedPartsStackNeed w.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧
      rb.x1 = w.vtablePtr ∧
      rb.x2 = fPtr ∧
      curBs.length + signBs.length + (fmtPartsBytes parts).length ≤ w.limit⌝ ∗
    w.state bufPtr curBs ∗
    FormattedOwn fPtr signPtr sdq signBs partsPtr parts
  post := fun _ rb' =>
    ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
    w.state bufPtr (curBs ++ signBs ++ fmtPartsBytes parts) ∗
    FormattedOwn fPtr signPtr sdq signBs partsPtr parts

#derive_abi_frames writeFormattedPartsSpec

/-- `AbiSpec` for `Formatter::pad_formatted_parts(fmtPtr, formattedPtr)` on an unpadded
    `UnpaddedFmtOwn` (`flags = 0x60000020#32`, `width = 0#16`). -/
@[expose] def padFormattedPartsSpec {onExit : ProcessOutcome → Prop} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx)
    (fmtPtr bufPtr fPtr signPtr : BitVec 64) (sdq : Dfrac) (signBs : List (BitVec 8))
    (partsPtr : BitVec 64) (parts : List FmtPart) (curBs : List (BitVec 8)) : AbiSpec where
  stackNeed := writeFormattedPartsStackNeed w.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1 = fPtr ∧
      curBs.length + signBs.length + (fmtPartsBytes parts).length ≤ w.limit⌝ ∗
    UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
    w.state bufPtr curBs ∗
    FormattedOwn fPtr signPtr sdq signBs partsPtr parts
  post := fun _ rb' =>
    ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
    UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
    w.state bufPtr (curBs ++ signBs ++ fmtPartsBytes parts) ∗
    FormattedOwn fPtr signPtr sdq signBs partsPtr parts

#derive_abi_frames padFormattedPartsSpec

/-! ## 4. `float_to_decimal_common_shortest::<f64>` & `<f64 as Display>::fmt` Specs -/

/-- Stack requirement of `float_to_decimal_common_shortest::<f64>` (and `<f64 as Display>::fmt`). -/
@[expose] def floatToDecShortestStackNeed (writeStrStackNeed dragonStackNeed : Nat) : Nat :=
  256 + max 112 (max dragonStackNeed (writeFormattedPartsStackNeed writeStrStackNeed))

/-- `AbiSpec` for `core::fmt::float::float_to_decimal_common_shortest::<f64>` with
    `sign_plus = false` (`x1 = 0`), `frac_digits = 0` (`x2 = 0`), and `UnpaddedFmtOwn`. -/
@[expose] def floatToDecShortestSpec {onExit : ProcessOutcome → Prop} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) (dragonStackNeed : Nat)
    (fmtPtr bufPtr : BitVec 64) (bits : BitVec 64) (curBs : List (BitVec 8)) : AbiSpec where
  stackNeed := floatToDecShortestStackNeed w.stackNeed dragonStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1 = 0#64 ∧
      rb.x2 = 0#64 ∧
      rb.simd.v0.truncate 64 = bits ∧
      curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
    UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
    w.state bufPtr curBs
  post := fun _ rb' =>
    ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
    UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
    w.state bufPtr (curBs ++ pureF64Display bits)

#derive_abi_frames floatToDecShortestSpec

/-- `AbiSpec` for `<f64 as core::fmt::Display>::fmt(valPtr, fmtPtr)` on `UnpaddedFmtOwn`. -/
@[expose] def f64DisplayFmtSpec {onExit : ProcessOutcome → Prop} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) (dragonStackNeed : Nat)
    (valPtr fmtPtr bufPtr : BitVec 64) (dq : Dfrac) (bits : BitVec 64)
    (curBs : List (BitVec 8)) : AbiSpec where
  stackNeed := floatToDecShortestStackNeed w.stackNeed dragonStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat + 8 ≤ 2 ^ 64 ∧
      curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
    ptsTo valPtr dq (Arm64.leBytes64 bits) ∗
    UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
    w.state bufPtr curBs
  post := fun _ rb' =>
    ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
    ptsTo valPtr dq (Arm64.leBytes64 bits) ∗
    UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
    w.state bufPtr (curBs ++ pureF64Display bits)

#derive_abi_frames f64DisplayFmtSpec

end VerifiedLibraries.RustStd

end

/-! ## Private Proofs: `.rodata` Verification, `digits_to_dec_str`, `write_formatted_parts`, `pad_formatted_parts` -/

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.FloatV4

/-! ### `.rodata` Byte Certificates -/

private theorem flt_ptsTo_pair_to_u64 (p v0 v1 : BitVec 64) (_hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (Arm64.leBytes64 v0 ++ Arm64.leBytes64 v1) ⊢
      ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1 := by
  unfold ptsToU64
  sep_rw [ptsTo_append (addr := p) (dq := .full) (bs1 := Arm64.leBytes64 v0) (bs2 := Arm64.leBytes64 v1)
    (by simp only [length_leBytes64]; decide)]
  exact Entails.rfl

private theorem flt_merge_ptsTo_u64 (p p8 v0 v1 : BitVec 64) (hp8 : p + 8#64 = p8) :
    ptsTo p .full (Arm64.leBytes64 v0) ∗ ptsTo p8 .full (Arm64.leBytes64 v1) ⊢
      ptsTo p .full (Arm64.leBytes64 v0 ++ Arm64.leBytes64 v1) := by
  subst hp8
  have h8 : p + BitVec.ofNat 64 (Arm64.leBytes64 v0).length = p + 8#64 := rfl
  rw [← h8, ← ptsTo_append (addr := p) (dq := .full)
    (bs1 := Arm64.leBytes64 v0) (bs2 := Arm64.leBytes64 v1)
    (by simp only [length_leBytes64]; decide)]
  exact Entails.rfl

private theorem unpaddedFmtOwn_eq_split (fmtPtr bufPtr vtPtr : BitVec 64) :
    UnpaddedFmtOwn fmtPtr bufPtr vtPtr =
      (⌜fmtPtr ≠ 0#64 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
       ptsTo fmtPtr .full (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 vtPtr) ∗
       ptsTo (fmtPtr + 16#64) .full (Arm64.leBytes64 0x60000020#64)) := by
  unfold UnpaddedFmtOwn formatterBytes
  have htail : Arm64.leBytes32 0x60000020#32 ++ (Arm64.leBytes16 0#16 ++ Arm64.leBytes16 0#16) =
      Arm64.leBytes64 0x60000020#64 := by decide
  rw [htail, ← List.append_assoc]
  have happ := AtomSep.ptsTo_append (addr := fmtPtr) (dq := .full)
    (bs1 := Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 vtPtr)
    (bs2 := Arm64.leBytes64 0x60000020#64) (by simp)
  have h16 : fmtPtr + BitVec.ofNat 64 (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 vtPtr).length =
      fmtPtr + 16#64 := by
    simp [Arm64.leBytes64]
  rw [h16] at happ
  rw [happ]

private theorem fltMinusAtom_bytes :
    fltMinusAtom.bytes = [0x2D#8] ∧ fltMinusAtom.relocs = [] ∧ fltMinusAtom.size = 1 := by
  decide +kernel

private theorem fltPlusAtom_bytes :
    fltPlusAtom.bytes = [0x2B#8] ∧ fltPlusAtom.relocs = [] ∧ fltPlusAtom.size = 1 := by
  decide +kernel

private theorem fltNanAtom_bytes :
    fltNanAtom.bytes = [0x4E#8, 0x61#8, 0x4E#8] ∧ fltNanAtom.relocs = [] ∧ fltNanAtom.size = 3 := by
  decide +kernel

private theorem fltInfAtom_bytes :
    fltInfAtom.bytes = [0x69#8, 0x6E#8, 0x66#8] ∧ fltInfAtom.relocs = [] ∧ fltInfAtom.size = 3 := by
  decide +kernel

private theorem fltZeroAtom_bytes :
    fltZeroAtom.bytes = [0x30#8] ∧ fltZeroAtom.relocs = [] ∧ fltZeroAtom.size = 1 := by
  decide +kernel

private theorem fltZeroDotAtom_bytes :
    fltZeroDotAtom.bytes = [0x30#8, 0x2E#8] ∧ fltZeroDotAtom.relocs = [] ∧ fltZeroDotAtom.size = 2 := by
  decide +kernel

private theorem fltDotAtom_bytes :
    fltDotAtom.bytes = [0x2E#8] ∧ fltDotAtom.relocs = [] ∧ fltDotAtom.size = 1 := by
  decide +kernel

private theorem fltZero64Atom_bytes :
    fltZero64Atom.bytes = List.replicate 64 0x30#8 ∧ fltZero64Atom.relocs = [] ∧ fltZero64Atom.size = 64 := by
  decide +kernel

private theorem fltRo_pts_bnd {atom : ObjDataAtom} {bs : List (BitVec 8)} (pl : LinkPlacement)
    (hbytes : atom.bytes = bs ∧ atom.relocs = [] ∧ atom.size = bs.length) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded bs := by
  have hbnd0 := AtomSep.roDataAtomLoaded_bounds atom pl
  have hbnd : RODataAtomLoaded atom pl ⊢ ⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝ :=
    Entails.trans hbnd0 (pure_elim fun ⟨_, h⟩ => pure_intro (by rw [hbytes.2.2] at h; omega))
  have hpts : RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    AtomSep.roDataAtomLoaded_noRelocs hbytes.2.1 (by rw [hbytes.1, hbytes.2.2])
  rw [hbytes.1] at hpts
  rw [pers_dup (RODataAtomLoaded atom pl)]
  exact sepConj_mono hbnd hpts

/-! ### `digits_to_dec_str` ProofLib V4 Proof -/

private theorem ptsTo_split_prefix_entails {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) :
    ptsTo base dq bs ⊢
      ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n) := by
  refine Entails.trans (assert_pure_left (ptsTo_length_le base dq bs)) (pure_sepConj_elim_left fun h64 => ?_)
  have happ : bs.take n ++ bs.drop n = bs := List.take_append_drop n bs
  have hlen : (bs.take n).length = n := List.length_take_of_le hn
  have h := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take n) (bs2 := bs.drop n)
    (by rw [← List.length_append, happ]; exact h64)
  rw [happ, hlen] at h
  exact Entails.of_eq h

private theorem bv32_sxth_of_zext64 (x : BitVec 16) :
    ((x.zeroExtend 64).truncate 32 <<< 16).sshiftRight 16 = x.signExtend 32 := by
  ext i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_signExtend,
    BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth]
  by_cases h16 : i < 16
  · simp [show 16 + i < 32 by omega, h16, show ¬(16 + i < 16) by omega]; omega
  · simp [show ¬(16 + i < 32) by omega, h16, BitVec.msb, BitVec.getMsbD]

private theorem bv64_sxth_of_zext64 (x : BitVec 16) :
    (x.zeroExtend 64 <<< 48).sshiftRight 48 = x.signExtend 64 := by
  ext i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_signExtend,
    BitVec.zeroExtend_eq_setWidth, BitVec.getElem_setWidth]
  by_cases h16 : i < 16
  · simp [show 48 + i < 64 by omega, h16, show ¬(48 + i < 48) by omega]
  · simp [show ¬(48 + i < 64) by omega, h16, BitVec.msb, BitVec.getMsbD]

private theorem bv16_signExtend32_ofInt (exp : Int) (hlo : -1000 ≤ exp) (hhi : exp ≤ 1000) :
    (BitVec.ofInt 16 exp).signExtend 32 = BitVec.ofInt 32 exp := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv16_signExtend64_ofInt (exp : Int) (hlo : -1000 ≤ exp) (hhi : exp ≤ 1000) :
    (BitVec.ofInt 16 exp).signExtend 64 = BitVec.ofInt 64 exp := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_neg_ofInt_eq_ofNat (exp : Int) (hlo : -1000 ≤ exp) (hexp0 : exp ≤ 0) :
    0#64 - BitVec.ofInt 64 exp = BitVec.ofNat 64 (-exp).toNat := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, show (0#64 : BitVec 64).toInt = 0 by decide,
      BitVec.toInt_ofInt, show exp.bmod (2 ^ 64) = exp from Int.bmod_eq_of_le (by omega) (by omega),
      Int.zero_sub, show (-exp).bmod (2 ^ 64) = -exp from Int.bmod_eq_of_le (by omega) (by omega),
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (-exp).toNat < 2 ^ 64)]
  simp only [show 2 * (-exp).toNat < 2 ^ 64 by omega, ↓reduceIte]; omega

private theorem bv64_zext16_and_ffff (exp : Int) (hpos : 0 < exp) (hhi : exp ≤ 1000) :
    (BitVec.ofInt 16 exp).zeroExtend 64 &&& 0xffff#64 = BitVec.ofNat 64 exp.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  rw [show (65535 % 2 ^ 64 : Nat) = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem bv64_ofNat_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have h1 : (2 ^ 64 - b + a) = 2 ^ 64 + (a - b) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem digitsToDecStr_v4_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {dotAddr zeroDotAddr digitsPtr partsPtr : BitVec 64}
    {ds : List Nat} {exp : Int}
    (hsym0 : envCtx.symAddr 0 = dotAddr) (hsym1 : envCtx.symAddr 1 = zeroDotAddr)
    (hdot_bnd : dotAddr.toNat + 1 ≤ 2 ^ 64) (hzd_bnd : zeroDotAddr.toNat + 2 ≤ 2 ^ 64)
    (hne : ds ≠ []) (hhead : 1 ≤ ds.head!) (hhead10 : ds.head! < 10) (hlen : ds.length ≤ 17)
    (hexp_lo : -1000 ≤ exp) (hexp_hi : exp ≤ 1000)
    (hdig_bnd : digitsPtr.toNat + ds.length ≤ 2 ^ 64)
    (_hparts_bnd : partsPtr.toNat + 96 ≤ 2 ^ 64) :
    let parts := digitsToDecStrParts dotAddr zeroDotAddr digitsPtr ds exp
    let wpPost : List Val → SepProp := fun rets =>
      |==> (emp ∗ (⌜rets = [.int .w64 partsPtr, .int .w64 (BitVec.ofNat 64 parts.length)]⌝ ∗
        FmtPartsOwn partsPtr parts ∗
        ptsToUninit (partsPtr + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length)))
    (ptsTo dotAddr .discarded ([0x2E#8]) ∗
     ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]) ∗
     ptsTo digitsPtr .full (digitsToAscii ds) ∗
     ptsToUninit partsPtr 96) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg digitsToDecStr_l2 ab wpPost wpPost onExit 0
        [.int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 ds.length),
         .int .w64 ((BitVec.ofInt 16 exp).zeroExtend 64), .int .w64 0#64,
         .int .w64 partsPtr, .int .w64 4#64] := by
  intro parts wpPost
  have hpos : 0 < ds.length := List.length_pos_iff.mpr hne
  have had_len : (digitsToAscii ds).length = ds.length := by simp [digitsToAscii]
  -- blk 0: check ds.length == 0 (false) -> blk 1
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  have hlen_ne0 : (BitVec.ofNat 64 ds.length == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hlen_ne0 rfl ?_; v4_norm_args
  -- blk 1: load digits[0], check <= '0' (false) -> blk 2
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
  have hread0 : AtomSep.Pure.readSlice (digitsToAscii ds) 0 1 = [BitVec.ofNat 8 (48 + ds.head!)] := by
    cases ds with
    | nil => contradiction
    | cons d0 rest => simp [digitsToAscii, AtomSep.Pure.readSlice, List.head!]
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ digitsPtr .full (digitsToAscii ds) 0
      [BitVec.ofNat 8 (48 + ds.head!)] (by simp)
      (by simp only [MemW.bytes, had_len]; omega) hread0 ?_)
  rw [decodeLE_w8_singleton]
  v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  have hb0_le : ((BitVec.ofNat 8 (48 + ds.head!)).zeroExtend 32).ule 0x30#32 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hb0_le rfl ?_; v4_norm_args
  -- blk 2: check 4 <= 3 (false) -> blk 3
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (show ((4#64 : BitVec 64).ule 3#64) = false by decide) rfl ?_; v4_norm_args
  -- blk 3: split partsPtr[0..2) + [2..96), store 2#16 at partsPtr, branch on exp < 1
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
  v4_skip_pure
  have hs0 : ptsToUninit partsPtr 96 ⊢ ptsToUninit partsPtr 2 ∗ ptsToUninit (partsPtr + 2#64) 94 :=
    Entails.of_eq (AtomSep.ptsToUninit_add (addr := partsPtr) (m := 2) (n := 94) (by decide))
  refine wpOps_conseq
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hs0))) (by sep_perm))
    (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ partsPtr rfl ?_)
  v4_eval_simp
  rw [encodeLE_w16_int16]
  v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  have hsx32 : (((BitVec.ofInt 16 exp).zeroExtend 64).truncate 32 <<< ((0x10#32 : BitVec 32).toNat % 32)).sshiftRight
      ((0x10#32 : BitVec 32).toNat % 32) = BitVec.ofInt 32 exp := by
    change (((BitVec.ofInt 16 exp).zeroExtend 64).truncate 32 <<< 16).sshiftRight 16 = _
    rw [bv32_sxth_of_zext64, bv16_signExtend32_ofInt exp hexp_lo hexp_hi]
  rw [hsx32]
  by_cases hexp0 : exp ≤ 0
  · -- Branch 1: exp <= 0 -> blk 7 -> blk 10 -> blk 11
    have hslt : (BitVec.ofInt 32 exp).slt 1#32 = true := by
      have h1 : (BitVec.ofInt 32 exp).toInt = exp := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      simp only [BitVec.slt, h1, show (1#32 : BitVec 32).toInt = 1 by decide, decide_eq_true_eq]
      omega
    refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hslt rfl ?_; v4_norm_args
    -- blk 7: split partsPtr+2..96 into 6 + 8 + 8 + 2 + 6 + 8 + 8 + 2 + 6 + 8 + 8 + 24
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
    v4_skip_pure
    have hs7 : ptsToUninit (partsPtr + 2#64) 94 ⊢
        ptsToUninit (partsPtr + 2#64) 6 ∗
        ptsToUninit (partsPtr + 8#64) 8 ∗ ptsToUninit (partsPtr + 16#64) 8 ∗
        ptsToUninit (partsPtr + 24#64) 2 ∗ ptsToUninit (partsPtr + 26#64) 6 ∗
        ptsToUninit (partsPtr + 32#64) 8 ∗ ptsToUninit (partsPtr + 40#64) 8 ∗
        ptsToUninit (partsPtr + 48#64) 2 ∗ ptsToUninit (partsPtr + 50#64) 6 ∗
        ptsToUninit (partsPtr + 56#64) 8 ∗ ptsToUninit (partsPtr + 64#64) 8 ∗
        ptsToUninit (partsPtr + 72#64) 24 := by
      have h1 := AtomSep.ptsToUninit_add (addr := partsPtr + 2#64) (m := 6) (n := 88) (by decide)
      have h2 := AtomSep.ptsToUninit_add (addr := partsPtr + 8#64) (m := 8) (n := 80) (by decide)
      have h3 := AtomSep.ptsToUninit_add (addr := partsPtr + 16#64) (m := 8) (n := 72) (by decide)
      have h4 := AtomSep.ptsToUninit_add (addr := partsPtr + 24#64) (m := 2) (n := 70) (by decide)
      have h5 := AtomSep.ptsToUninit_add (addr := partsPtr + 26#64) (m := 6) (n := 64) (by decide)
      have h6 := AtomSep.ptsToUninit_add (addr := partsPtr + 32#64) (m := 8) (n := 56) (by decide)
      have h7 := AtomSep.ptsToUninit_add (addr := partsPtr + 40#64) (m := 8) (n := 48) (by decide)
      have h8 := AtomSep.ptsToUninit_add (addr := partsPtr + 48#64) (m := 2) (n := 46) (by decide)
      have h9 := AtomSep.ptsToUninit_add (addr := partsPtr + 50#64) (m := 6) (n := 40) (by decide)
      have h10 := AtomSep.ptsToUninit_add (addr := partsPtr + 56#64) (m := 8) (n := 32) (by decide)
      have h11 := AtomSep.ptsToUninit_add (addr := partsPtr + 64#64) (m := 8) (n := 24) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; sep_perm
    have hzd_a : envCtx.symAddr 1 + 0#64 = zeroDotAddr := by
      rw [hsym1, BitVec.add_zero]
    refine wpOps_conseq
      (Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit (partsPtr + 2#64) 94 ∗
            (ptsTo dotAddr .discarded ([0x2E#8]) ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]) ∗
             ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsTo partsPtr .full (Arm64.leBytes16 2#16)))
        (Entails.trans (sepConj_mono hs7 Entails.rfl) (by sep_perm)))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (partsPtr + 48#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 8#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w64_int64, hzd_a]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 16#64)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
    v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (partsPtr + 24#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 56#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 64#64)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
    v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 32#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w64_int64]
    have hneg_exp : 0#64 - (((BitVec.ofInt 16 exp).zeroExtend 64 <<< ((0x30#64 : BitVec 64).toNat % 64)).sshiftRight
        ((0x30#64 : BitVec 64).toNat % 64)) = BitVec.ofNat 64 (-exp).toNat := by
      change 0#64 - ((BitVec.ofInt 16 exp).zeroExtend 64 <<< 48).sshiftRight 48 = _
      rw [bv64_sxth_of_zext64, bv16_signExtend64_ofInt exp hexp_lo hexp_hi,
          bv64_neg_ofInt_eq_ofNat exp hexp_lo hexp0]
    rw [hneg_exp]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    have h0le : (0#64 : BitVec 64).ule (BitVec.ofNat 64 ds.length) = true := by
      simp [BitVec.ule]
    refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ h0le rfl ?_; v4_norm_args
    -- blk 10 -> blk 11 -> ret [partsPtr, 3#64]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_; v4_norm_args
    rw [BitVec.zero_or]
    have hparts_eq : parts =
        [.copy zeroDotAddr .discarded ([0x30#8, 0x2E#8]),
         .zero (-exp).toNat,
         .copy digitsPtr .full (digitsToAscii ds)] := by
      dsimp only [parts, digitsToDecStrParts]; simp [hexp0]
    dsimp only [wpPost]
    rw [hparts_eq]
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [FmtPartsOwn, FmtPartSlotOwn, ptsToU64]
    simp only [List.length_cons, List.length_nil, had_len, BitVec.add_assoc, BitVec.reduceAdd,
      show (0 : Nat) < 2 by decide, show (0 : Nat) < ds.length by omega, ↓reduceIte]
    have htr2 : BitVec.truncate 16 (2#64 : BitVec 64) = 2#16 := by decide
    rw [htr2]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo dotAddr .discarded ([0x2E#8]) ∗
          (emp ∗ (emp ∗
            ((ptsTo partsPtr .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 2#64) 6 ∗
              ptsTo (partsPtr + 8#64) .full (Arm64.leBytes64 zeroDotAddr) ∗
              ptsTo (partsPtr + 16#64) .full (Arm64.leBytes64 2#64) ∗
              ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8])) ∗
             ((ptsTo (partsPtr + 24#64) .full (Arm64.leBytes16 0#16) ∗ ptsToUninit (partsPtr + 26#64) 6 ∗
               ptsTo (partsPtr + 32#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 (-exp).toNat)) ∗
               ptsToUninit (partsPtr + 40#64) 8) ∗
              ((ptsTo (partsPtr + 48#64) .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 50#64) 6 ∗
                ptsTo (partsPtr + 56#64) .full (Arm64.leBytes64 digitsPtr) ∗
                ptsTo (partsPtr + 64#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 ds.length)) ∗
                ptsTo digitsPtr .full (digitsToAscii ds)) ∗ emp))) ∗
            ptsToUninit (partsPtr + 72#64) 24))) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono (pure_intro trivial) (sepConj_mono ?_ Entails.rfl))
    refine sepConj_mono
      (pure_sepConj_intro_left ⟨by decide, fun _ => hzd_bnd⟩ Entails.rfl)
      (sepConj_mono (pure_sepConj_intro_left (by omega) Entails.rfl)
        (sepConj_mono (pure_sepConj_intro_left ⟨by omega, fun _ => hdig_bnd⟩ Entails.rfl) Entails.rfl))
  · -- Branch exp > 0 -> blk 4
    have hslt : (BitVec.ofInt 32 exp).slt 1#32 = false := by
      have h1 : (BitVec.ofInt 32 exp).toInt = exp := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      simp only [BitVec.slt, h1, show (1#32 : BitVec 32).toInt = 1 by decide, decide_eq_false_iff_not]
      omega
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hslt rfl ?_; v4_norm_args
    -- blk 4: store digitsPtr at partsPtr + 8, branch on ds.length <= exp.toNat
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
    v4_skip_pure
    rw [bv64_zext16_and_ffff exp (by omega) hexp_hi]
    have hs4 : ptsToUninit (partsPtr + 2#64) 94 ⊢
        ptsToUninit (partsPtr + 2#64) 6 ∗ ptsToUninit (partsPtr + 8#64) 8 ∗
        ptsToUninit (partsPtr + 16#64) 80 := by
      have h1 := AtomSep.ptsToUninit_add (addr := partsPtr + 2#64) (m := 6) (n := 88) (by decide)
      have h2 := AtomSep.ptsToUninit_add (addr := partsPtr + 8#64) (m := 8) (n := 80) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
      rw [h1, h2]; sep_perm
    refine wpOps_conseq
      (Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit (partsPtr + 2#64) 94 ∗
            (ptsTo dotAddr .discarded ([0x2E#8]) ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]) ∗
             ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsTo partsPtr .full (Arm64.leBytes16 2#16)))
        (Entails.trans (sepConj_mono hs4 Entails.rfl) (by sep_perm)))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 8#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    by_cases hlt_len : exp.toNat < ds.length
    · -- Branch 2: 0 < exp < ds.length -> blk 5 -> blk 10 -> blk 11
      have hle_f : (BitVec.ofNat 64 ds.length).ule (BitVec.ofNat 64 exp.toNat) = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ds.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : exp.toNat < 2 ^ 64)]
        omega
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hle_f rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
      v4_skip_pure
      have hs5 : ptsToUninit (partsPtr + 16#64) 80 ⊢
          ptsToUninit (partsPtr + 16#64) 8 ∗
          ptsToUninit (partsPtr + 24#64) 2 ∗ ptsToUninit (partsPtr + 26#64) 6 ∗
          ptsToUninit (partsPtr + 32#64) 8 ∗ ptsToUninit (partsPtr + 40#64) 8 ∗
          ptsToUninit (partsPtr + 48#64) 2 ∗ ptsToUninit (partsPtr + 50#64) 6 ∗
          ptsToUninit (partsPtr + 56#64) 8 ∗ ptsToUninit (partsPtr + 64#64) 8 ∗
          ptsToUninit (partsPtr + 72#64) 24 := by
        have h1 := AtomSep.ptsToUninit_add (addr := partsPtr + 16#64) (m := 8) (n := 72) (by decide)
        have h2 := AtomSep.ptsToUninit_add (addr := partsPtr + 24#64) (m := 2) (n := 70) (by decide)
        have h3 := AtomSep.ptsToUninit_add (addr := partsPtr + 26#64) (m := 6) (n := 64) (by decide)
        have h4 := AtomSep.ptsToUninit_add (addr := partsPtr + 32#64) (m := 8) (n := 56) (by decide)
        have h5 := AtomSep.ptsToUninit_add (addr := partsPtr + 40#64) (m := 8) (n := 48) (by decide)
        have h6 := AtomSep.ptsToUninit_add (addr := partsPtr + 48#64) (m := 2) (n := 46) (by decide)
        have h7 := AtomSep.ptsToUninit_add (addr := partsPtr + 50#64) (m := 6) (n := 40) (by decide)
        have h8 := AtomSep.ptsToUninit_add (addr := partsPtr + 56#64) (m := 8) (n := 32) (by decide)
        have h9 := AtomSep.ptsToUninit_add (addr := partsPtr + 64#64) (m := 8) (n := 24) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; sep_perm
      have hdot_a : envCtx.symAddr 0 + 0#64 = dotAddr := by
        rw [hsym0, BitVec.add_zero]
      refine wpOps_conseq
        (Entails.trans (by sep_perm :
            _ ⊢ ptsToUninit (partsPtr + 16#64) 80 ∗
              (ptsToUninit (partsPtr + 2#64) 6 ∗ ptsTo dotAddr .discarded ([0x2E#8]) ∗
               ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]) ∗ ptsTo digitsPtr .full (digitsToAscii ds) ∗
               ptsTo partsPtr .full (Arm64.leBytes16 2#16) ∗
               ptsTo (partsPtr + 8#64) .full (Arm64.leBytes64 digitsPtr)))
          (Entails.trans (sepConj_mono hs5 Entails.rfl) (by sep_perm)))
        (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 16#64) rfl ?_)
      v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (partsPtr + 24#64) rfl ?_)
      v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 32#64) rfl ?_)
      v4_eval_simp; rw [encodeLE_w64_int64, hdot_a]; v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 40#64)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
      v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (partsPtr + 48#64) rfl ?_)
      v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 56#64) rfl ?_)
      v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 64#64)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
      v4_eval_simp; rw [encodeLE_w64_int64, bv64_ofNat_sub_ofNat (by omega) (by omega)]
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      have h0le : (0#64 : BitVec 64).ule (BitVec.ofNat 64 (ds.length - exp.toNat)) = true := by
        simp [BitVec.ule]
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ h0le rfl ?_; v4_norm_args
      -- blk 10 -> blk 11 -> ret [partsPtr, 3#64]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_; v4_norm_args
      rw [BitVec.zero_or]
      have hparts_eq : parts =
          [.copy digitsPtr .full ((digitsToAscii ds).take exp.toNat),
           .copy dotAddr .discarded ([0x2E#8]),
           .copy (digitsPtr + BitVec.ofNat 64 exp.toNat) .full ((digitsToAscii ds).drop exp.toNat)] := by
        dsimp only [parts, digitsToDecStrParts]; simp [hexp0, hlt_len]
      dsimp only [wpPost]
      rw [hparts_eq]
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [FmtPartsOwn, FmtPartSlotOwn, ptsToU64]
      have ht_len : ((digitsToAscii ds).take exp.toNat).length = exp.toNat := by
        rw [List.length_take, had_len]; omega
      have hd_len : ((digitsToAscii ds).drop exp.toNat).length = ds.length - exp.toNat := by
        rw [List.length_drop, had_len]
      have hdig2_bnd : (digitsPtr + BitVec.ofNat 64 exp.toNat).toNat + (ds.length - exp.toNat) ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : exp.toNat < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : digitsPtr.toNat + exp.toNat < 2 ^ 64)]
        omega
      have hsplit_dig : ptsTo digitsPtr .full (digitsToAscii ds) ⊢
          ptsTo digitsPtr .full ((digitsToAscii ds).take exp.toNat) ∗
          ptsTo (digitsPtr + BitVec.ofNat 64 exp.toNat) .full ((digitsToAscii ds).drop exp.toNat) :=
        ptsTo_split_prefix_entails (by omega)
      simp only [List.length_cons, List.length_nil, ht_len, hd_len, BitVec.add_assoc, BitVec.reduceAdd,
        show (0 : Nat) < exp.toNat by omega, show (0 : Nat) < ds.length - exp.toNat by omega,
        show (0 : Nat) < 1 by decide, ↓reduceIte]
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]) ∗
            (ptsTo digitsPtr .full (digitsToAscii ds) ∗
             (ptsTo partsPtr .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 2#64) 6 ∗
              ptsTo (partsPtr + 8#64) .full (Arm64.leBytes64 digitsPtr) ∗
              ptsTo (partsPtr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 exp.toNat)) ∗
              ptsTo (partsPtr + 24#64) .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 26#64) 6 ∗
              ptsTo (partsPtr + 32#64) .full (Arm64.leBytes64 dotAddr) ∗
              ptsTo (partsPtr + 40#64) .full (Arm64.leBytes64 1#64) ∗
              ptsTo dotAddr .discarded ([0x2E#8]) ∗
              ptsTo (partsPtr + 48#64) .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 50#64) 6 ∗
              ptsTo (partsPtr + 56#64) .full (Arm64.leBytes64 (digitsPtr + BitVec.ofNat 64 exp.toNat)) ∗
              ptsTo (partsPtr + 64#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 (ds.length - exp.toNat))) ∗
              ptsToUninit (partsPtr + 72#64) 24))) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans (sepConj_mono hsplit_dig Entails.rfl) ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ emp ∗ (emp ∗
            ((ptsTo partsPtr .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 2#64) 6 ∗
              ptsTo (partsPtr + 8#64) .full (Arm64.leBytes64 digitsPtr) ∗
              ptsTo (partsPtr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 exp.toNat)) ∗
              ptsTo digitsPtr .full ((digitsToAscii ds).take exp.toNat)) ∗
             ((ptsTo (partsPtr + 24#64) .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 26#64) 6 ∗
               ptsTo (partsPtr + 32#64) .full (Arm64.leBytes64 dotAddr) ∗
               ptsTo (partsPtr + 40#64) .full (Arm64.leBytes64 1#64) ∗
               ptsTo dotAddr .discarded ([0x2E#8])) ∗
              ((ptsTo (partsPtr + 48#64) .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 50#64) 6 ∗
                ptsTo (partsPtr + 56#64) .full (Arm64.leBytes64 (digitsPtr + BitVec.ofNat 64 exp.toNat)) ∗
                ptsTo (partsPtr + 64#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 (ds.length - exp.toNat))) ∗
                ptsTo (digitsPtr + BitVec.ofNat 64 exp.toNat) .full ((digitsToAscii ds).drop exp.toNat)) ∗ emp))) ∗
            ptsToUninit (partsPtr + 72#64) 24)) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono (pure_intro trivial) (sepConj_mono ?_ Entails.rfl))
      refine sepConj_mono
        (pure_sepConj_intro_left ⟨by omega, fun _ => by omega⟩ Entails.rfl)
        (sepConj_mono (pure_sepConj_intro_left ⟨by decide, fun _ => hdot_bnd⟩ Entails.rfl)
          (sepConj_mono (pure_sepConj_intro_left ⟨by omega, fun _ => hdig2_bnd⟩ Entails.rfl) Entails.rfl))
    · -- Branch 3: ds.length <= exp.toNat -> blk 12 -> blk 11
      have hle_t : (BitVec.ofNat 64 ds.length).ule (BitVec.ofNat 64 exp.toNat) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ds.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : exp.toNat < 2 ^ 64)]
        omega
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hle_t rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
      v4_skip_pure
      have hs12 : ptsToUninit (partsPtr + 16#64) 80 ⊢
          ptsToUninit (partsPtr + 16#64) 8 ∗
          ptsToUninit (partsPtr + 24#64) 2 ∗ ptsToUninit (partsPtr + 26#64) 6 ∗
          ptsToUninit (partsPtr + 32#64) 8 ∗ ptsToUninit (partsPtr + 40#64) 8 ∗
          ptsToUninit (partsPtr + 48#64) 48 := by
        have h1 := AtomSep.ptsToUninit_add (addr := partsPtr + 16#64) (m := 8) (n := 72) (by decide)
        have h2 := AtomSep.ptsToUninit_add (addr := partsPtr + 24#64) (m := 2) (n := 70) (by decide)
        have h3 := AtomSep.ptsToUninit_add (addr := partsPtr + 26#64) (m := 6) (n := 64) (by decide)
        have h4 := AtomSep.ptsToUninit_add (addr := partsPtr + 32#64) (m := 8) (n := 56) (by decide)
        have h5 := AtomSep.ptsToUninit_add (addr := partsPtr + 40#64) (m := 8) (n := 48) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4, h5]; sep_perm
      refine wpOps_conseq
        (Entails.trans (by sep_perm :
            _ ⊢ ptsToUninit (partsPtr + 16#64) 80 ∗
              (ptsToUninit (partsPtr + 2#64) 6 ∗ ptsTo dotAddr .discarded ([0x2E#8]) ∗
               ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]) ∗ ptsTo digitsPtr .full (digitsToAscii ds) ∗
               ptsTo partsPtr .full (Arm64.leBytes16 2#16) ∗
               ptsTo (partsPtr + 8#64) .full (Arm64.leBytes64 digitsPtr)))
          (Entails.trans (sepConj_mono hs12 Entails.rfl) (by sep_perm)))
        (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 16#64) rfl ?_)
      v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (partsPtr + 24#64) rfl ?_)
      v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (partsPtr + 32#64) rfl ?_)
      v4_eval_simp; rw [encodeLE_w64_int64, bv64_ofNat_sub_ofNat (by omega) (by omega)]
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (show ((0#64 : BitVec 64) == 0#64) = true by decide) rfl ?_; v4_norm_args
      -- blk 11 -> ret [partsPtr, 2#64]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_; v4_norm_args
      rw [BitVec.zero_or]
      have hparts_eq : parts =
          [.copy digitsPtr .full (digitsToAscii ds), .zero (exp.toNat - ds.length)] := by
        dsimp only [parts, digitsToDecStrParts]; simp [hexp0, hlt_len]
      dsimp only [wpPost]
      rw [hparts_eq]
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [FmtPartsOwn, FmtPartSlotOwn, ptsToU64]
      simp only [List.length_cons, List.length_nil, had_len, BitVec.add_assoc, BitVec.reduceAdd,
        show (0 : Nat) < ds.length by omega, ↓reduceIte]
      refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo dotAddr .discarded ([0x2E#8]) ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8])) ∗
            (emp ∗ (emp ∗
              ((ptsTo partsPtr .full (Arm64.leBytes16 2#16) ∗ ptsToUninit (partsPtr + 2#64) 6 ∗
                ptsTo (partsPtr + 8#64) .full (Arm64.leBytes64 digitsPtr) ∗
                ptsTo (partsPtr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 ds.length)) ∗
                ptsTo digitsPtr .full (digitsToAscii ds)) ∗
               ((ptsTo (partsPtr + 24#64) .full (Arm64.leBytes16 0#16) ∗ ptsToUninit (partsPtr + 26#64) 6 ∗
                 ptsTo (partsPtr + 32#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 (exp.toNat - ds.length))) ∗
                 ptsToUninit (partsPtr + 40#64) 8) ∗ emp)) ∗
              ptsToUninit (partsPtr + 48#64) 48))) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono (pure_intro trivial) (sepConj_mono ?_ Entails.rfl))
      refine sepConj_mono
        (pure_sepConj_intro_left ⟨by omega, fun _ => hdig_bnd⟩ Entails.rfl)
        (sepConj_mono (pure_sepConj_intro_left (by omega) Entails.rfl) Entails.rfl)

end VerifiedLibraries.RustStd

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.FloatV4

/-- Verified `AbiCallOk` contract for `flt2dec::digits_to_dec_str` at its atom address. -/
public theorem digits_to_dec_str_atom_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (digitsPtr partsPtr : BitVec 64) (ds : List Nat) (exp : Int) :
    AbiCallOk onExit (pl.atomAddr digitsToDecStrAtom.id)
      (CodeAtomLoaded digitsToDecStrAtom pl ∗
       RODataAtomLoaded fltDotAtom pl ∗
       RODataAtomLoaded fltZeroDotAtom pl)
      (digitsToDecStrSpec pl digitsPtr partsPtr ds exp) := by
  let Ctx := CodeAtomLoaded digitsToDecStrAtom pl ∗
      RODataAtomLoaded fltDotAtom pl ∗ RODataAtomLoaded fltZeroDotAtom pl
  let baseSpec := digitsToDecStrSpec pl digitsPtr partsPtr ds exp
  let dotAddr := pl.atomAddr fltDotAtom.id
  let zeroDotAddr := pl.atomAddr fltZeroDotAtom.id
  let parts := digitsToDecStrParts dotAddr zeroDotAddr digitsPtr ds exp
  have hdot_ro := fltRo_pts_bnd pl fltDotAtom_bytes
  have hzd_ro := fltRo_pts_bnd pl fltZeroDotAtom_bytes
  have hdot_l : ([0x2E#8]).length = 1 := rfl
  have hzd_l : ([0x30#8, 0x2E#8]).length = 2 := rfl
  rw [hdot_l] at hdot_ro; rw [hzd_l] at hzd_ro
  have hctx_ro : Ctx ⊢ Ctx ∗
      ⌜dotAddr.toNat + 1 ≤ 2 ^ 64 ∧ zeroDotAddr.toNat + 2 ≤ 2 ^ 64⌝ ∗
      (ptsTo dotAddr .discarded ([0x2E#8]) ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8])) := by
    conv => lhs; rw [pers_dup Ctx]
    refine sepConj_mono Entails.rfl ?_
    have h1 : Ctx ⊢ RODataAtomLoaded fltDotAtom pl ∗ RODataAtomLoaded fltZeroDotAtom pl :=
      sepConj_elim_right _ _
    refine Entails.trans h1 (Entails.trans (sepConj_mono hdot_ro hzd_ro) ?_)
    refine Entails.trans (by sep_perm :
      (⌜dotAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗ ptsTo dotAddr .discarded ([0x2E#8])) ∗
      (⌜zeroDotAddr.toNat + 2 ≤ 2 ^ 64⌝ ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8])) ⊢
      ⌜dotAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗ ⌜zeroDotAddr.toNat + 2 ≤ 2 ^ 64⌝ ∗
      (ptsTo dotAddr .discarded ([0x2E#8]) ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]))) ?_
    refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 => ?_
    exact pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl
  intro rb cap hsp hcap
  let roOwn : SepProp := ptsTo dotAddr .discarded ([0x2E#8]) ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8])
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hctx_ro Entails.rfl) (by sep_perm :
      (Ctx ∗ ⌜dotAddr.toNat + 1 ≤ 2 ^ 64 ∧ zeroDotAddr.toNat + 2 ≤ 2 ^ 64⌝ ∗ roOwn) ∗
      (regsOwn rb ∗ StackBelow rb.sp cap ∗ baseSpec.pre rb) ⊢
      ⌜dotAddr.toNat + 1 ≤ 2 ^ 64 ∧ zeroDotAddr.toNat + 2 ≤ 2 ^ 64⌝ ∗
      (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (baseSpec.pre rb ∗ roOwn)))) ?_
  refine Reaches.pure_left fun ⟨hdot_b, hzd_b⟩ => ?_
  let augSpec : AbiSpec := {
    stackNeed := 16
    pre := fun rb' => baseSpec.pre rb' ∗ roOwn
    post := baseSpec.post
  }
  let augV4Spec : V4CallSpec SepProp := {
    cc := 32
    pre := fun args =>
      (⌜args = [.int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 ds.length),
          .int .w64 ((BitVec.ofInt 16 exp).zeroExtend 64), .int .w64 0#64,
          .int .w64 partsPtr, .int .w64 4#64] ∧
        ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
        -1000 ≤ exp ∧ exp ≤ 1000 ∧
        digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧ partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
       ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsToUninit partsPtr 96) ∗ roOwn
    post := fun _ rets =>
      ⌜rets = [.int .w64 partsPtr, .int .w64 (BitVec.ofNat 64 parts.length)]⌝ ∗
      FmtPartsOwn partsPtr parts ∗
      ptsToUninit (partsPtr + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length)
  }
  have hNoTpidrPre : ∀ args, SepNoTpidr (augV4Spec.pre args) := fun _ => by
    dsimp only [augV4Spec, roOwn]; infer_instance
  have hNoTpidrPost : ∀ args rets, SepNoTpidr (augV4Spec.post args rets) := fun _ _ => by
    dsimp only [augV4Spec, FmtPartsOwn]
    haveI : ∀ p ps, SepNoTpidr (FmtPartsOwn p ps) := by
      intro p ps; induction ps generalizing p with
      | nil => dsimp only [FmtPartsOwn]; infer_instance
      | cons hd tl ih =>
        dsimp only [FmtPartsOwn, FmtPartSlotOwn]
        cases hd <;> dsimp only [FmtPartSlotOwn]
        · infer_instance
        · split <;> infer_instance
    infer_instance
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s => if s == 0 then dotAddr else zeroDotAddr
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hatom_eq : digitsToDecStrAtom = rNvNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec17digits_to_dec_strAtom := by
    decide +kernel
  have hCodeLive : Ctx ⊢ CodeAtomLoaded digitsToDecStr_liveAtom pl := by
    have hcode : Ctx ⊢ CodeAtomLoaded digitsToDecStrAtom pl := sepConj_elim_left _ _
    rw [hatom_eq] at hcode
    exact Entails.trans hcode
      (codeAtomLoaded_prefix (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hVenLive : Ctx ⊢ AtomVeneersLoaded digitsToDecStr_liveAtom pl :=
    Entails.trans (Entails.trans (by sep_perm : Ctx ⊢ emp ∗ Ctx) (sepConj_elim_left _ _))
      (atomVeneersLoaded_of_noCallRelocs (by decide +kernel))
  have hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ digitsToDecStr_dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
    intro desc hmem
    simp only [digitsToDecStr_dataRefs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have hid : fltDotAtom.id = { unit := "core", idx := 119 } := by decide +kernel
      simp only [envCtx, dotAddr, hid, LinkPlacement.resolveTarget, LinkPlacement.targetBase_atom_zero]; rfl
    · have hid : fltZeroDotAtom.id = { unit := "core", idx := 85 } := by decide +kernel
      simp only [envCtx, zeroDotAddr, hid, LinkPlacement.resolveTarget, LinkPlacement.targetBase_atom_zero]; rfl
  have hLower := digitsToDecStr_lower_l2 onExit pl Ctx envCtx hCodeLive hVenLive
    (fun _ _ _ _ h => by cases h) hDataRefs
  have haddr_eq : pl.atomAddr digitsToDecStrAtom.id = pl.atomAddr digitsToDecStr_liveAtom.id := by
    rw [hatom_eq]; rfl
  rw [haddr_eq]
  have hAugOk : AbiCallOk onExit (pl.atomAddr digitsToDecStr_liveAtom.id) Ctx augSpec := by
    refine @abiCallOk_of_v4_tpidr onExit _ Ctx _ envCtx cc6_2 16 .sysv digitsToDecStr_l2 augSpec augV4Spec
      hNoTpidrPre hNoTpidrPost (Nat.le_refl 16) ?_ ?_ hLower ?_
    · intro rb'
      dsimp only [augSpec, augV4Spec, baseSpec, digitsToDecStrSpec]
      refine Entails.trans (by sep_perm :
        (⌜rb'.x0 = digitsPtr ∧ rb'.x1 = BitVec.ofNat 64 ds.length ∧
          rb'.x2 = (BitVec.ofInt 16 exp).zeroExtend 64 ∧ rb'.x3 = 0#64 ∧
          rb'.x4 = partsPtr ∧ rb'.x5 = 4#64 ∧
          ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
          -1000 ≤ exp ∧ exp ≤ 1000 ∧
          digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧ partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
          ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsToUninit partsPtr 96) ∗ roOwn ⊢
        ⌜rb'.x0 = digitsPtr ∧ rb'.x1 = BitVec.ofNat 64 ds.length ∧
          rb'.x2 = (BitVec.ofInt 16 exp).zeroExtend 64 ∧ rb'.x3 = 0#64 ∧
          rb'.x4 = partsPtr ∧ rb'.x5 = 4#64 ∧
          ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
          -1000 ≤ exp ∧ exp ≤ 1000 ∧
          digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧ partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
          ((ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsToUninit partsPtr 96) ∗ roOwn)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hne, hh1, hh10, hlen, helo, hehi, hdb, hpb⟩ => ?_
      have hargs : readCallConvArgs cc6_2 rb' =
          [.int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 ds.length),
           .int .w64 ((BitVec.ofInt 16 exp).zeroExtend 64), .int .w64 0#64,
           .int .w64 partsPtr, .int .w64 4#64] := by
        change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1, Val.int .w64 rb'.x2,
          Val.int .w64 rb'.x3, Val.int .w64 rb'.x4, Val.int .w64 rb'.x5] = _
        rw [hx0, hx1, hx2, hx3, hx4, hx5]
      refine Entails.trans (by sep_perm :
        (ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsToUninit partsPtr 96) ∗ roOwn ⊢
        (emp ∗ ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsToUninit partsPtr 96) ∗ roOwn) ?_
      exact sepConj_mono (sepConj_mono (pure_intro ⟨hargs, hne, hh1, hh10, hlen, helo, hehi, hdb, hpb⟩) Entails.rfl) Entails.rfl
    · intro rb' rb''
      dsimp only [augSpec, augV4Spec, baseSpec, digitsToDecStrSpec]
      refine pure_sepConj_elim_left fun hret => ?_
      have hx01 : rb''.x0 = partsPtr ∧ rb''.x1 = BitVec.ofNat 64 parts.length := by
        change [Val.int .w64 rb''.x0, Val.int .w64 rb''.x1] =
          [Val.int .w64 partsPtr, Val.int .w64 (BitVec.ofNat 64 parts.length)] at hret
        injection hret with h0 hrest
        injection h0 with _ hx0
        injection hrest with h1 _
        injection h1 with _ hx1
        exact ⟨hx0, hx1⟩
      refine Entails.trans (by sep_perm :
        FmtPartsOwn partsPtr parts ∗ ptsToUninit (partsPtr + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length) ⊢
        emp ∗ FmtPartsOwn partsPtr parts ∗ ptsToUninit (partsPtr + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length)) ?_
      exact sepConj_mono (pure_intro hx01) Entails.rfl
    · intro tp args ab
      dsimp only [augV4Spec, roOwn]
      have halloc_nil : allocaRes digitsToDecStr_l2.allocas ab = emp := allocaRes_nil ab
      rw [halloc_nil]
      refine Entails.trans (by sep_perm :
        ((⌜args = [.int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 ds.length),
            .int .w64 ((BitVec.ofInt 16 exp).zeroExtend 64), .int .w64 0#64,
            .int .w64 partsPtr, .int .w64 4#64] ∧
          ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
          -1000 ≤ exp ∧ exp ≤ 1000 ∧
          digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧ partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
          ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsToUninit partsPtr 96) ∗
         (ptsTo dotAddr .discarded ([0x2E#8]) ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]))) ∗ emp ⊢
        ⌜args = [.int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 ds.length),
          .int .w64 ((BitVec.ofInt 16 exp).zeroExtend 64), .int .w64 0#64,
          .int .w64 partsPtr, .int .w64 4#64] ∧
          ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
          -1000 ≤ exp ∧ exp ≤ 1000 ∧
          digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧ partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
        (ptsTo dotAddr .discarded ([0x2E#8]) ∗ ptsTo zeroDotAddr .discarded ([0x30#8, 0x2E#8]) ∗
         ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsToUninit partsPtr 96)) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, hne, hh1, hh10, hlen, helo, hehi, hdb, hpb⟩ => ?_
      subst hargs
      exact digitsToDecStr_v4_wp (envCtx := envCtx) (cfg := { tlsBase := tp }) (ab := ab)
        (onExit := fun out _ => onExit out) rfl rfl hdot_b hzd_b hne hh1 hh10 hlen helo hehi hdb hpb
  refine Reaches.mono_pre (by dsimp only [augSpec, roOwn]; sep_perm) (hAugOk rb cap hsp hcap)

/-- Verified `AbiCallOk` contract for `flt2dec::digits_to_dec_str` at its symbol address. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec17digits_to_dec_str"]
public theorem digits_to_dec_str_sym_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement)
    (hsym : pl.symAddr digitsToDecStrSym = pl.atomAddr digitsToDecStrAtom.id)
    (digitsPtr partsPtr : BitVec 64) (ds : List Nat) (exp : Int) :
    AbiCallOk onExit (pl.symAddr digitsToDecStrSym)
      (CodeAtomLoaded digitsToDecStrAtom pl ∗
       RODataAtomLoaded fltDotAtom pl ∗
       RODataAtomLoaded fltZeroDotAtom pl)
      (digitsToDecStrSpec pl digitsPtr partsPtr ds exp) := by
  rw [hsym]
  exact digits_to_dec_str_atom_ok pl digitsPtr partsPtr ds exp

end VerifiedLibraries.RustStd

end

/-! ## Private Proofs: `write_formatted_parts` & `pad_formatted_parts` -/

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib
open VerifiedLibraries.RustStd.Pure.Float

private def WfpSimdSaved (rb rb0 : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem wfpSimdSaved_refl (rb : MachineRegs) : WfpSimdSaved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem wfpSimdSaved_trans {r1 r2 r3 : MachineRegs}
    (h12 : WfpSimdSaved r1 r2) (h23 : WfpSimdSaved r2 r3) : WfpSimdSaved r1 r3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.1.trans h23.2.2.1,
   h12.2.2.2.1.trans h23.2.2.2.1, h12.2.2.2.2.1.trans h23.2.2.2.2.1,
   h12.2.2.2.2.2.1.trans h23.2.2.2.2.2.1, h12.2.2.2.2.2.2.1.trans h23.2.2.2.2.2.2.1,
   h12.2.2.2.2.2.2.2.trans h23.2.2.2.2.2.2.2⟩

private theorem wfpSimdSaved_of_cs {r1 r2 : MachineRegs}
    (hcs : CalleeSavedPreserved r2 r1) : WfpSimdSaved r1 r2 :=
  ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩

private def WfpSavedFrame (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit sp 16 ∗
  ptsTo (sp + 16#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo (sp + 32#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
  ptsTo (sp + 48#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (sp + 64#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (sp + 80#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (sp + 96#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

private theorem wfp_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem wfp_bit0_false {v : BitVec 64} (h : BitVec.truncate 32 v = 0#32) :
    v.getLsbD 0 = false := by
  have h0 := congrArg (fun x => x.getLsbD 0) h
  simpa using h0

private theorem wfp_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx Frame : SepProp} [SepPersistent Ctx]
    (hctx_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl)
    (rb0 rb : MachineRegs) (remStack : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_cap : 112 + remStack ≤ rb0.sp.toNat)
    (hsp_rb : rb.sp = rb0.sp - 112#64)
    (hsimd : WfpSimdSaved rb rb0) :
    Reaches onExit (pl.atomAddr fmtWritePartsAtom.id + 0x250#64)
      (Ctx ∗ regsOwn rb ∗
        WfpSavedFrame rb.sp rb0 ∗
        StackBelow rb.sp remStack ∗
        Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗
        StackBelow rb0.sp (112 + remStack) ∗
        (⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ Frame)) := by
  unfold WfpSavedFrame
  have hsp_sub : rb.sp + 112#64 = rb0.sp := by rw [hsp_rb]; bv_solve
  have hsp_al : rb.sp.toNat % 16 = 0 := by rw [hsp_rb]; bv_omega
  sym_steps
  sym_bupd (ptsTo_uninit_of_full (rb.sp + 16#64) (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30))
  sym_bupd (ptsTo_uninit_of_full (rb.sp + 32#64) (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27))
  sym_bupd (ptsTo_uninit_of_full (rb.sp + 48#64) (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25))
  sym_bupd (ptsTo_uninit_of_full (rb.sp + 64#64) (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23))
  sym_bupd (ptsTo_uninit_of_full (rb.sp + 80#64) (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21))
  sym_bupd (ptsTo_uninit_of_full (rb.sp + 96#64) (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19))
  simp only [List.length_append, show ∀ v, (Arm64.leBytes64 v).length = 8 from fun _ => by simp [Arm64.leBytes64]]
  stack_frame join rb.sp
  have hmerge_sb : StackBelow rb.sp remStack ∗ ptsToUninit rb.sp 112 ⊢
      StackBelow rb0.sp (112 + remStack) := by
    unfold StackBelow
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => pure_sepConj_intro_left hsp_cap ?_
    have h := ptsToUninit_add (addr := rb.sp - BitVec.ofNat 64 remStack)
      (m := remStack) (n := 112) (by omega)
    have haddr1 : rb.sp - BitVec.ofNat 64 remStack + BitVec.ofNat 64 remStack = rb.sp := by bv_solve
    have haddr2 : rb.sp - BitVec.ofNat 64 remStack = rb0.sp - BitVec.ofNat 64 (112 + remStack) := by
      rw [hsp_rb]; bv_solve
    rw [haddr1, Nat.add_comm remStack 112] at h
    rw [← haddr2]
    exact Entails.of_eq h.symm
  refine Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono hmerge_sb Entails.rfl)) ?_
  rcases hsimd with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  sym_ret

private theorem wfp_zero64_bytes_at {pl : LinkPlacement} :
    RODataAtomLoaded fltZero64Atom pl ⊢
      ⌜(pl.atomAddr fltZero64Atom.id).toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr fltZero64Atom.id) .discarded (List.replicate 64 0x30#8) := by
  have hb := fltZero64Atom_bytes
  have hro : RODataAtomLoaded fltZero64Atom pl ⊢
      ptsTo (pl.atomAddr fltZero64Atom.id) .discarded fltZero64Atom.bytes :=
    roDataAtomLoaded_noRelocs hb.2.1 (by rw [hb.1, hb.2.2]; decide)
  have hbd := roDataAtomLoaded_bounds fltZero64Atom pl
  rw [hb.2.2] at hbd
  conv => lhs; rw [pers_dup (RODataAtomLoaded fltZero64Atom pl)]
  refine Entails.trans (sepConj_mono hbd hro) ?_
  rw [hb.1]
  refine pure_sepConj_elim_left fun hp => pure_sepConj_intro_left (by omega) Entails.rfl

private theorem wfp_dup_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Ctx P R : SepProp} [SepPersistent Ctx] {post : BitVec 64 → SepProp}
    (h : Ctx ⊢ P) (hreach : Reaches onExit pc (Ctx ∗ P ∗ R) post) :
    Reaches onExit pc (Ctx ∗ R) post := by
  refine Reaches.mono_pre ?_ hreach
  conv => lhs; rw [pers_dup Ctx]
  refine Entails.trans (sepConj_mono (sepConj_mono Entails.rfl h) Entails.rfl) ?_
  sep_perm

private theorem wfp_dup_ctx_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Ctx P R : SepProp} {φ : Prop} [SepPersistent Ctx] {post : BitVec 64 → SepProp}
    (h : Ctx ⊢ ⌜φ⌝ ∗ P) (hreach : φ → Reaches onExit pc (Ctx ∗ P ∗ R) post) :
    Reaches onExit pc (Ctx ∗ R) post := by
  apply wfp_dup_ctx h
  refine Reaches.mono_pre (by sep_perm : Ctx ∗ (⌜φ⌝ ∗ P) ∗ R ⊢ ⌜φ⌝ ∗ (Ctx ∗ P ∗ R)) ?_
  exact Reaches.pure_left hreach

private theorem wfp_zero_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx Frame : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx)
    (hctx_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl)
    (hctx_z64 : Ctx ⊢ RODataAtomLoaded fltZero64Atom pl)
    (bufPtr : BitVec 64)
    (curBs : List (BitVec 8)) (n : Nat) (nextPtr endPtr : BitVec 64)
    (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_rb : rb.sp = rb0.sp - 112#64)
    (hx19 : rb.x19 = w.vtablePtr) (hx20 : rb.x20 = bufPtr)
    (hx21 : rb.x21 = pl.atomAddr fltZero64Atom.id)
    (hx22 : rb.x22 = BitVec.ofNat 64 n)
    (hx23 : rb.x23 = endPtr) (hx27 : rb.x27 = nextPtr)
    (hn1 : 1 ≤ n) (hn64 : n ≤ 64)
    (hlim : curBs.length + n ≤ w.limit)
    (hsimd : WfpSimdSaved rb rb0)
    (post : BitVec 64 → SepProp)
    (hcont : ∀ rb',
      rb'.sp = rb0.sp - 112#64 →
      rb'.x19 = w.vtablePtr → rb'.x20 = bufPtr →
      rb'.x21 = pl.atomAddr fltZero64Atom.id →
      rb'.x23 = endPtr → rb'.x27 = nextPtr →
      WfpSimdSaved rb' rb0 →
      Reaches onExit (pl.atomAddr fmtWritePartsAtom.id + 0x94#64)
        (Ctx ∗ regsOwn rb' ∗
          w.state bufPtr (curBs ++ List.replicate n 0x30#8) ∗
          StackBelow rb'.sp (w.stackNeed) ∗
          Frame) post) :
    Reaches onExit (pl.atomAddr fmtWritePartsAtom.id + 0x234#64)
      (Ctx ∗ regsOwn rb ∗
        w.state bufPtr curBs ∗
        StackBelow rb.sp (w.stackNeed) ∗
        Frame) post := by
  have hz64 := Entails.trans hctx_z64 wfp_zero64_bytes_at
  have hsp_al : rb.sp.toNat % 16 = 0 := by rw [hsp_rb]; bv_omega
  apply wfp_dup_ctx hctx_wfp
  apply wfp_dup_ctx w.hvtable_slot
  apply wfp_dup_ctx_pure hz64; intro hz_bnd
  have hsplit : ptsTo (pl.atomAddr fltZero64Atom.id) .discarded (List.replicate 64 0x30#8) ⊢
      ptsTo (pl.atomAddr fltZero64Atom.id) .discarded (List.replicate n 0x30#8) ∗
      ptsTo (pl.atomAddr fltZero64Atom.id + BitVec.ofNat 64 n) .discarded (List.replicate (64 - n) 0x30#8) := by
    have h := ptsTo_split_prefix_entails (base := pl.atomAddr fltZero64Atom.id) (dq := .discarded)
      (bs := List.replicate 64 0x30#8) (n := n) (by simp; omega)
    rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hn64] at h
    exact h
  refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono hsplit Entails.rfl)) ?_
  sym_steps to 0x244
  sym_call (w.hwrite_str bufPtr (pl.atomAddr fltZero64Atom.id) .discarded curBs (List.replicate n 0x30#8) (by simp; omega))
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) ?_
  apply Reaches.pure_left; intro hw0
  have hbit0 : rb_ret.x0.getLsbD 0 = false := wfp_bit0_false hw0
  sym_branch hbr
  have hsimd' : WfpSimdSaved rb_ret rb0 := wfpSimdSaved_trans (wfpSimdSaved_of_cs hcs) hsimd
  sym_bind_regs rbNext
  have hsimd'' : WfpSimdSaved rbNext rb0 := hsimd'
  refine Reaches.mono_pre ?_ (hcont rbNext hsp_rb hx19 hx20 hx21 hx23 hx27 hsimd'')
  sep_frame

private theorem wfp_zero_chunk_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx Frame : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx)
    (hctx_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl)
    (hctx_z64 : Ctx ⊢ RODataAtomLoaded fltZero64Atom pl)
    (bufPtr : BitVec 64)
    (nextPtr endPtr : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (post : BitVec 64 → SepProp) :
    ∀ (n : Nat) (curBs : List (BitVec 8)) (rb : MachineRegs),
      65 ≤ n → n < 2 ^ 64 →
      curBs.length + n ≤ w.limit →
      rb.sp = rb0.sp - 112#64 →
      rb.x19 = w.vtablePtr → rb.x20 = bufPtr →
      rb.x21 = pl.atomAddr fltZero64Atom.id →
      rb.x22 = BitVec.ofNat 64 n →
      rb.x23 = endPtr → rb.x27 = nextPtr →
      rb.x28 = w.writeStrFn →
      WfpSimdSaved rb rb0 →
      (∀ rb',
        rb'.sp = rb0.sp - 112#64 →
        rb'.x19 = w.vtablePtr → rb'.x20 = bufPtr →
        rb'.x21 = pl.atomAddr fltZero64Atom.id →
        rb'.x23 = endPtr → rb'.x27 = nextPtr →
        WfpSimdSaved rb' rb0 →
        Reaches onExit (pl.atomAddr fmtWritePartsAtom.id + 0x94#64)
          (Ctx ∗ regsOwn rb' ∗
            w.state bufPtr (curBs ++ List.replicate n 0x30#8) ∗
            StackBelow rb'.sp (w.stackNeed) ∗
            Frame) post) →
      Reaches onExit (pl.atomAddr fmtWritePartsAtom.id + 0x1f4#64)
        (Ctx ∗ regsOwn rb ∗
          w.state bufPtr curBs ∗
          StackBelow rb.sp (w.stackNeed) ∗
          Frame) post := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curBs rb hn65 hn_lt hlim hsp_rb hx19 hx20 hx21 hx22 hx23 hx27 hx28 hsimd hcont
    have hz64 := Entails.trans hctx_z64 wfp_zero64_bytes_at
    have hsp_al : rb.sp.toNat % 16 = 0 := by rw [hsp_rb]; bv_omega
    apply wfp_dup_ctx hctx_wfp
    apply wfp_dup_ctx_pure hz64; intro hz_bnd
    sym_steps to 0x200
    sym_call (w.hwrite_str bufPtr (pl.atomAddr fltZero64Atom.id) .discarded curBs (List.replicate 64 0x30#8) (by simp; omega))
    refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) ?_
    apply Reaches.pure_left; intro hw0
    have hbit0 : rb_ret.x0.getLsbD 0 = false := wfp_bit0_false hw0
    have hsub_eq : BitVec.ofNat 64 n - 64#64 = BitVec.ofNat 64 (n - 64) := by bv_omega
    have hrep_eq : (curBs ++ List.replicate 64 0x30#8) ++ List.replicate (n - 64) 0x30#8 =
        curBs ++ List.replicate n 0x30#8 := by
      rw [List.append_assoc, wfp_replicate_add]; congr 2; omega
    have hsimd' := wfpSimdSaved_trans (wfpSimdSaved_of_cs hcs) hsimd
    sym_branch hbr0
    sym_steps to 0x210
    sym_branch hbr
    · have hgt64 : 65 ≤ n - 64 := by
        rw [hx22, hsub_eq] at hbr
        have hlt := of_decide_eq_true hbr
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 64 < 2 ^ 64)] at hlt
        omega
      sym_bind_regs rbNext
      have hsimd'' : WfpSimdSaved rbNext rb0 := hsimd'
      refine Reaches.mono_pre ?_ (ih (n - 64) (by omega) (curBs ++ List.replicate 64 0x30#8) rbNext
        hgt64 (by omega) (by simp; omega)
        hsp_rb hx19 hx20 hx21 (by change rb.x22 - 64#64 = _; rw [hx22, hsub_eq]) hx23 hx27 hx28 hsimd''
        (fun rb'' hs h19 h20 h21 h23 h27 hsm => by rw [hrep_eq]; exact hcont rb'' hs h19 h20 h21 h23 h27 hsm))
      sep_frame
    · have hle64 : n - 64 ≤ 64 := by
        rw [hx22, hsub_eq] at hbr
        have hlt := of_decide_eq_false hbr
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 64 < 2 ^ 64)] at hlt
        omega
      sym_steps to 0x234
      sym_bind_regs rbNext
      have hsimd'' : WfpSimdSaved rbNext rb0 := hsimd'
      refine Reaches.mono_pre ?_ (wfp_zero_tail_ok w hctx_wfp hctx_z64
        bufPtr (curBs ++ List.replicate 64 0x30#8) (n - 64) nextPtr endPtr rb0 rbNext
        hsp0 hsp_rb hx19 hx20 hx21 (by change rb.x22 - 64#64 = _; rw [hx22, hsub_eq]) hx23 hx27
        (by omega) hle64 (by simp; omega) hsimd'' post
        (fun rb'' hs h19 h20 h21 h23 h27 hsm => by rw [hrep_eq]; exact hcont rb'' hs h19 h20 h21 h23 h27 hsm))
      sep_frame

private theorem wfp_loop_cons_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx Frame : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx)
    (hctx_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl)
    (hctx_z64 : Ctx ⊢ RODataAtomLoaded fltZero64Atom pl)
    (bufPtr : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_cap : 112 + w.stackNeed ≤ rb0.sp.toNat) :
    ∀ (parts : List FmtPart) (curPtr endPtr : BitVec 64) (curBs : List (BitVec 8))
      (rb : MachineRegs) (Extra : SepProp),
      parts ≠ [] →
      curPtr.toNat + 24 * parts.length ≤ 2 ^ 64 →
      endPtr = curPtr + BitVec.ofNat 64 (24 * parts.length) →
      curBs.length + (fmtPartsBytes parts).length ≤ w.limit →
      rb.sp = rb0.sp - 112#64 →
      rb.x8 = curPtr → rb.x19 = w.vtablePtr → rb.x20 = bufPtr →
      rb.x21 = pl.atomAddr fltZero64Atom.id →
      rb.x23 = endPtr → rb.x27 = curPtr →
      WfpSimdSaved rb rb0 →
      Reaches onExit (pl.atomAddr fmtWritePartsAtom.id + 0xa0#64)
        (Ctx ∗ regsOwn rb ∗
          WfpSavedFrame rb.sp rb0 ∗
          StackBelow rb.sp (w.stackNeed) ∗
          w.state bufPtr curBs ∗
          FmtPartsOwn curPtr parts ∗
          Extra ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp (112 + w.stackNeed) ∗
          (⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
            w.state bufPtr (curBs ++ fmtPartsBytes parts) ∗
            FmtPartsOwn curPtr parts ∗ Extra ∗ Frame)) := by
  intro parts
  induction parts with
  | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
  | cons p rest ih =>
    intro curPtr endPtr curBs rb Extra _ hcur_bnd hend hlim hsp_rb hx8 hx19 hx20 hx21 hx23 hx27 hsimd
    have hsp_al : rb.sp.toNat % 16 = 0 := by rw [hsp_rb]; bv_omega
    have hnext_bnd : (curPtr + 24#64).toNat + 24 * rest.length ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hcur_bnd
      by_cases h0 : rest.length = 0
      · simp [h0]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
      · have h1 : (curPtr + 24#64).toNat = curPtr.toNat + 24 := by
          rw [BitVec.toNat_add]; simp; omega
        omega
    have hend_next : endPtr = (curPtr + 24#64) + BitVec.ofNat 64 (24 * rest.length) := by
      rw [hend, List.length_cons, Nat.mul_succ, Nat.add_comm (24 * rest.length) 24,
          BitVec.ofNat_add, BitVec.add_assoc]
    -- Continuation at +0x94 after finishing `p`
    have hfinish_p : ∀ (rb' : MachineRegs),
        rb'.sp = rb0.sp - 112#64 →
        rb'.x19 = w.vtablePtr → rb'.x20 = bufPtr →
        rb'.x21 = pl.atomAddr fltZero64Atom.id →
        rb'.x23 = endPtr → rb'.x27 = curPtr + 24#64 →
        WfpSimdSaved rb' rb0 →
        Reaches onExit (pl.atomAddr fmtWritePartsAtom.id + 0x94#64)
          (Ctx ∗ regsOwn rb' ∗
            w.state bufPtr (curBs ++ p.bytes) ∗
            StackBelow rb'.sp (w.stackNeed) ∗
            (WfpSavedFrame rb'.sp rb0 ∗ FmtPartSlotOwn curPtr p ∗ FmtPartsOwn (curPtr + 24#64) rest ∗ Extra ∗ Frame))
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb'',
            ⌜CalleeSavedPreserved rb0 rb''⌝ ∗
            regsOwn rb'' ∗
            StackBelow rb0.sp (112 + w.stackNeed) ∗
            (⌜BitVec.truncate 32 rb''.x0 = 0#32⌝ ∗
              w.state bufPtr (curBs ++ fmtPartsBytes (p :: rest)) ∗
              FmtPartsOwn curPtr (p :: rest) ∗ Extra ∗ Frame)) := by
      intro rb' hsp' h19' h20' h21' h23' h27' hsm'
      apply wfp_dup_ctx hctx_wfp
      cases rest with
      | nil =>
        have heq_end : curPtr + 24#64 = endPtr := by rw [hend_next]; simp
        sym_steps to 0x9c
        sym_branch hbr
        · sym_bind_regs rbNext
          have hepi := wfp_epilogue_ok (onExit := onExit) (Frame := w.state bufPtr (curBs ++ p.bytes) ∗
              FmtPartSlotOwn curPtr p ∗ FmtPartsOwn (curPtr + 24#64) [] ∗ Extra ∗ Frame)
            hctx_wfp rb0 rbNext (w.stackNeed) hsp0 hsp_cap hsp' hsm'
          refine Reaches.conseq ?_ ?_ hepi
          · sep_frame
          · intro pc'
            dsimp only [fmtPartsBytes, FmtPartsOwn]
            simp only [List.append_nil]
            refine sepConj_mono Entails.rfl (sepExists_mono fun rb'' =>
              sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (by sep_perm))))
        · exfalso; rw [h27', h23', heq_end] at hbr; simp at hbr
      | cons p' rest' =>
        sym_steps to 0x9c
        sym_branch hbr
        · exfalso
          have hne_end : curPtr + 24#64 ≠ endPtr := by
            rw [hend_next]
            intro heq
            have h24 : BitVec.ofNat 64 (24 * (p' :: rest').length) = 0#64 := by
              have h := congrArg (fun x => x - (curPtr + 24#64)) heq
              rw [BitVec.sub_self, BitVec.add_comm (curPtr + 24#64), BitVec.add_sub_cancel] at h
              exact h.symm
            have hlt : 24 * (p' :: rest').length < 2 ^ 64 := by
              have := hnext_bnd; omega
            have hnz : 24 * (p' :: rest').length ≠ 0 := by simp
            have := congrArg BitVec.toNat h24
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
            exact hnz this
          rw [h27', h23'] at hbr
          exact hne_end (beq_iff_eq.mp hbr)
        · sym_bind_regs rbNext
          have hrec := ih (curPtr + 24#64) endPtr (curBs ++ p.bytes) rbNext
            (FmtPartSlotOwn curPtr p ∗ Extra) (by simp) hnext_bnd hend_next
            (by simp [fmtPartsBytes] at hlim ⊢; omega)
            hsp' h27' h19' h20' h21' h23' h27' hsm'
          refine Reaches.conseq ?_ ?_ hrec
          · sep_frame
          · intro pc'
            dsimp only [fmtPartsBytes, FmtPartsOwn]
            rw [List.append_assoc]
            refine sepConj_mono Entails.rfl (sepExists_mono fun rb'' =>
              sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (by sep_perm))))
    -- Now case split on `p` at +0xa0!
    apply wfp_dup_ctx hctx_wfp
    dsimp only [FmtPartsOwn]
    cases p with
    | zero n =>
      dsimp only [FmtPartSlotOwn, ptsToU64]
      refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜n < 2 ^ 64⌝ ∗ _) ?_
      apply Reaches.pure_left; intro hn_lt
      sym_steps to 0x1ec
      sym_branch hbr_lo
      · -- n < 65 -> +0x230: cbz x22, 0x94
        have hn64 : n ≤ 64 := by
          have hlt := of_decide_eq_true hbr_lo
          simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt] at hlt
          omega
        sym_steps to 0x230
        sym_branch hbr_z
        · -- n = 0 -> +0x94 directly!
          have hn0 : n = 0 := by
            have heq := beq_iff_eq.mp hbr_z
            have := congrArg BitVec.toNat heq
            simp [Nat.mod_eq_of_lt hn_lt] at this
            exact this
          subst hn0
          sym_bind_regs rbNext
          refine Reaches.mono_pre ?_ (hfinish_p rbNext hsp_rb hx19 hx20 hx21 hx23 (by change rb.x27 + 24#64 = _; rw [hx27]) hsimd)
          dsimp only [FmtPart.bytes, List.replicate, FmtPartSlotOwn, ptsToU64]
          simp only [List.append_nil]
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono (pure_sepConj_intro_left hn_lt Entails.rfl) Entails.rfl))))))
          sep_frame
        · -- 1 ≤ n ≤ 64 -> +0x234: wfp_zero_tail_ok!
          have hn1 : 1 ≤ n := by
            have hne := beq_eq_false_iff_ne.mp hbr_z
            have h0 : n ≠ 0 := fun hz => by subst hz; exact hne rfl
            omega
          sym_bind_regs rbNext
          have htail := wfp_zero_tail_ok
            (Frame := WfpSavedFrame rb.sp rb0 ∗ FmtPartSlotOwn curPtr (.zero n) ∗ FmtPartsOwn (curPtr + 24#64) rest ∗ Extra ∗ Frame)
            w hctx_wfp hctx_z64 bufPtr curBs n (curPtr + 24#64) endPtr rb0 rbNext
            hsp0 hsp_rb hx19 hx20 hx21 rfl hx23 (by change rb.x27 + 24#64 = _; rw [hx27]) hn1 hn64
            (by simp [fmtPartsBytes, FmtPart.bytes] at hlim ⊢; omega) hsimd _
            (fun rb' hsp' h19' h20' h21' h23' h27' hsm' => by
              have hsp_eq' : rb'.sp = rb.sp := hsp'.trans hsp_rb.symm
              rw [← hsp_eq']
              exact hfinish_p rb' hsp' h19' h20' h21' h23' h27' hsm')
          refine Reaches.mono_pre ?_ htail
          dsimp only [FmtPartSlotOwn, ptsToU64]
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono (pure_sepConj_intro_left hn_lt Entails.rfl) Entails.rfl))))))
          sep_frame
      · -- 65 ≤ n -> +0x1f0: ldr x28, [x19, #0x18]; +0x1f4: wfp_zero_chunk_loop_ok!
        have hn65 : 65 ≤ n := by
          have hlt := of_decide_eq_false hbr_lo
          simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt] at hlt
          omega
        apply wfp_dup_ctx w.hvtable_slot
        sym_steps to 0x1f4
        sym_bind_regs rbNext
        have hchunk := wfp_zero_chunk_loop_ok
          (Frame := WfpSavedFrame rb.sp rb0 ∗ FmtPartSlotOwn curPtr (.zero n) ∗ FmtPartsOwn (curPtr + 24#64) rest ∗ Extra ∗ Frame)
          w hctx_wfp hctx_z64 bufPtr (curPtr + 24#64) endPtr rb0 hsp0 _
          n curBs rbNext hn65 hn_lt
          (by simp [fmtPartsBytes, FmtPart.bytes] at hlim ⊢; omega)
          hsp_rb hx19 hx20 hx21 rfl hx23 (by change rb.x27 + 24#64 = _; rw [hx27]) rfl hsimd
          (fun rb' hsp' h19' h20' h21' h23' h27' hsm' => by
            have hsp_eq' : rb'.sp = rb.sp := hsp'.trans hsp_rb.symm
            rw [← hsp_eq']
            exact hfinish_p rb' hsp' h19' h20' h21' h23' h27' hsm')
        refine Reaches.mono_pre ?_ hchunk
        dsimp only [FmtPartSlotOwn, ptsToU64]
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono (pure_sepConj_intro_left hn_lt Entails.rfl) Entails.rfl))))))
        sep_frame
    | copy srcPtr dq bs =>
      dsimp only [FmtPartSlotOwn, ptsToU64]
      refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length < 2 ^ 64 ∧ (0 < bs.length → srcPtr.toNat + bs.length ≤ 2 ^ 64)⌝ ∗ _) ?_
      apply Reaches.pure_left; intro ⟨hbs_lt, hbs_bnd⟩
      apply wfp_dup_ctx w.hvtable_slot
      have hlim_bs : curBs.length + bs.length ≤ w.limit := by
        simp [fmtPartsBytes, FmtPart.bytes] at hlim; omega
      have hcur_bnd' : (curPtr + 8#64).toNat + 16 ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hcur_bnd
        rw [BitVec.toNat_add]; simp; omega
      clear hend hend_next hcur_bnd hnext_bnd
      have hmerge_cp : ptsTo (curPtr + 8#64) .full (Arm64.leBytes64 srcPtr) ∗
          ptsTo (curPtr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) ⊢
          ptsTo (curPtr + 8#64) .full (Arm64.leBytes64 srcPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) :=
        flt_merge_ptsTo_u64 (curPtr + 8#64) (curPtr + 16#64) srcPtr (BitVec.ofNat 64 bs.length) (by rw [BitVec.add_assoc]; rfl)
      have hsplit_cp : ptsTo (curPtr + 8#64) .full (Arm64.leBytes64 srcPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) ⊢
          ptsToU64 (curPtr + 8#64) .full srcPtr ∗
          ptsToU64 (curPtr + 16#64) .full (BitVec.ofNat 64 bs.length) := by
        have h := flt_ptsTo_pair_to_u64 (curPtr + 8#64) srcPtr (BitVec.ofNat 64 bs.length) hcur_bnd'
        have h16 : curPtr + 8#64 + 8#64 = curPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [h16] at h; exact h
      sep_apply hmerge_cp
      sym_steps to 0x224
      by_cases hbs_pos : 0 < bs.length
      · have hbs_bnd' : srcPtr.toNat + bs.length ≤ 2 ^ 64 := hbs_bnd hbs_pos
        have hpts_pos : (if 0 < bs.length then ptsTo srcPtr dq bs else emp) ⊢ ptsTo srcPtr dq bs := by
          simp only [hbs_pos, ↓reduceIte]; exact Entails.rfl
        sep_apply hpts_pos
        sym_call (w.hwrite_str bufPtr srcPtr dq curBs bs hlim_bs)
        refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) ?_
        apply Reaches.pure_left; intro hw0
        have hbit0 : rb_ret.x0.getLsbD 0 = false := wfp_bit0_false hw0
        sym_branch hbr
        have hsimd' : WfpSimdSaved rb_ret rb0 := wfpSimdSaved_trans (wfpSimdSaved_of_cs hcs) hsimd
        sym_bind_regs rbNext
        have hsimd'' : WfpSimdSaved rbNext rb0 := hsimd'
        refine Reaches.mono_pre ?_ (hfinish_p rbNext hsp_rb hx19 hx20 hx21 hx23 (by change rb.x27 + 24#64 = _; rw [hx27]) hsimd'')
        have hslot : ptsTo curPtr .full (Arm64.leBytes16 2#16) ∗
            ptsToUninit (curPtr + 2#64) 6 ∗
            ptsTo (curPtr + 8#64) .full (Arm64.leBytes64 srcPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) ∗
            ptsTo srcPtr dq bs ⊢
            FmtPartSlotOwn curPtr (.copy srcPtr dq bs) := by
          dsimp only [FmtPartSlotOwn]
          refine pure_sepConj_intro_left ⟨hbs_lt, hbs_bnd⟩ ?_
          simp only [hbs_pos, ↓reduceIte]
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
          refine Entails.trans (sepConj_mono hsplit_cp Entails.rfl) (by sep_perm)
        sep_apply hslot
        dsimp only [FmtPart.bytes]
        sep_frame
      · have hbs_nil : bs = [] := by cases bs with | nil => rfl | cons _ _ => simp at hbs_pos
        subst hbs_nil
        have hnil_bnd : srcPtr.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := Nat.le_of_lt srcPtr.isLt
        have hnil_pts : (if 0 < ([] : List (BitVec 8)).length then ptsTo srcPtr dq [] else emp) ⊢
            ptsTo srcPtr dq [] := by
          simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
          exact Entails.of_eq (AtomSep.ptsTo_nil srcPtr dq).symm
        sep_apply hnil_pts
        sym_call (w.hwrite_str bufPtr srcPtr dq curBs [] (by simp; omega))
        refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) ?_
        apply Reaches.pure_left; intro hw0
        have hbit0 : rb_ret.x0.getLsbD 0 = false := wfp_bit0_false hw0
        sym_branch hbr
        have hsimd' : WfpSimdSaved rb_ret rb0 := wfpSimdSaved_trans (wfpSimdSaved_of_cs hcs) hsimd
        sym_bind_regs rbNext
        have hsimd'' : WfpSimdSaved rbNext rb0 := hsimd'
        refine Reaches.mono_pre ?_ (hfinish_p rbNext hsp_rb hx19 hx20 hx21 hx23 (by change rb.x27 + 24#64 = _; rw [hx27]) hsimd'')
        have hslot : ptsTo curPtr .full (Arm64.leBytes16 2#16) ∗
            ptsToUninit (curPtr + 2#64) 6 ∗
            ptsTo (curPtr + 8#64) .full (Arm64.leBytes64 srcPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 ([] : List (BitVec 8)).length)) ∗
            ptsTo srcPtr dq [] ⊢
            FmtPartSlotOwn curPtr (.copy srcPtr dq []) := by
          dsimp only [FmtPartSlotOwn]
          rw [AtomSep.ptsTo_nil srcPtr dq]
          refine pure_sepConj_intro_left ⟨hbs_lt, hbs_bnd⟩ ?_
          simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
          refine Entails.trans (sepConj_mono hsplit_cp Entails.rfl) (by sep_perm)
        sep_apply hslot
        dsimp only [FmtPart.bytes]
        simp only [List.append_nil]
        sep_frame

end VerifiedLibraries.RustStd

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib
open VerifiedLibraries.RustStd.Pure.Float

/-- Verified `AbiCallOk` contract for `core::fmt::Formatter::write_formatted_parts` over a bounded
    `FmtBufWriter` (`Part::Zero` and `Part::Copy`). -/
public theorem write_formatted_parts_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx)
    (hctx_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl)
    (hctx_z64 : Ctx ⊢ RODataAtomLoaded fltZero64Atom pl)
    (bufPtr fPtr signPtr : BitVec 64) (sdq : Dfrac) (signBs : List (BitVec 8))
    (partsPtr : BitVec 64) (parts : List FmtPart) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr fmtWritePartsAtom.id) Ctx
      (writeFormattedPartsSpec w bufPtr fPtr signPtr sdq signBs partsPtr parts curBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [writeFormattedPartsSpec, writeFormattedPartsStackNeed, FormattedOwn]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb0.x0 = bufPtr ∧ rb0.x1 = w.vtablePtr ∧ rb0.x2 = fPtr ∧ curBs.length + signBs.length + (fmtPartsBytes parts).length ≤ w.limit⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hx0, hx1, hx2, hlim⟩
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜signBs.length < 2 ^ 64 ∧ (0 < signBs.length → signPtr.toNat + signBs.length ≤ 2 ^ 64) ∧ 24 * parts.length < 2 ^ 64 ∧ partsPtr.toNat + 24 * parts.length ≤ 2 ^ 64 ∧ fPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hsign_lt, hsign_bnd, hparts_lt, hparts_bnd, hf_bnd⟩
  have hsp_al0 : rb0.sp.toNat % 16 = 0 := by simpa [MachineRegs.spAligned] using hsp0
  have hsb_extract : StackBelow rb0.sp (112 + w.stackNeed) ⊢
      ⌜112 + w.stackNeed ≤ rb0.sp.toNat⌝ ∗ StackBelow rb0.sp (112 + w.stackNeed) := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  refine Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono hsb_extract Entails.rfl)) ?_
  rw [sepConj_assoc]
  apply Reaches.pure_left; intro hsp_cap0
  sym_stack_alloc 112
  stack_frame split (rb0.sp - 112#64) [16, 16, 16, 16, 16, 16, 16]
  -- Continuation at +0x50 after writing optional `signBs`
  have hafter_sign : ∀ (rb1 : MachineRegs),
      rb1.sp = rb0.sp - 112#64 →
      rb1.x19 = w.vtablePtr → rb1.x20 = bufPtr → rb1.x21 = fPtr →
      WfpSimdSaved rb1 rb0 →
      Reaches onExit (pl.atomAddr fmtWritePartsAtom.id + 0x50#64)
        (Ctx ∗ regsOwn rb1 ∗
          WfpSavedFrame rb1.sp rb0 ∗
          StackBelow rb1.sp (w.stackNeed) ∗
          w.state bufPtr (curBs ++ signBs) ∗
          ptsToU64 fPtr .full signPtr ∗
          ptsToU64 (fPtr + 8#64) .full (BitVec.ofNat 64 signBs.length) ∗
          ptsToU64 (fPtr + 16#64) .full partsPtr ∗
          ptsToU64 (fPtr + 24#64) .full (BitVec.ofNat 64 parts.length) ∗
          (if 0 < signBs.length then ptsTo signPtr sdq signBs else emp) ∗
          FmtPartsOwn partsPtr parts)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp (112 + w.stackNeed) ∗
          (⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
            w.state bufPtr (curBs ++ signBs ++ fmtPartsBytes parts) ∗
            FormattedOwn fPtr signPtr sdq signBs partsPtr parts)) := by
    intro rb1 hsp1 h19 h20 h21 hsm1
    apply wfp_dup_ctx hctx_wfp
    cases parts with
    | nil =>
      sym_steps to 0x54
      sym_branch hbr
      sym_bind_regs rbNext
      have hepi := wfp_epilogue_ok (onExit := onExit)
        (Frame := w.state bufPtr (curBs ++ signBs) ∗
          FormattedOwn fPtr signPtr sdq signBs partsPtr [])
        hctx_wfp rb0 rbNext (w.stackNeed) hsp_al0 hsp_cap0 hsp1 hsm1
      refine Reaches.conseq ?_ ?_ hepi
      · unfold FormattedOwn
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hsign_lt, hsign_bnd, hparts_lt, hparts_bnd, hf_bnd⟩ Entails.rfl))))))
        sep_frame
      · intro pc'
        dsimp only [fmtPartsBytes]
        simp only [List.append_nil]
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
          sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (by sep_perm))))
    | cons p rest =>
      sym_steps to 0x54
      sym_branch hbr
      · exfalso
        have hlt : rest.length + 1 < 2 ^ 64 := by simp only [List.length_cons] at hparts_lt; omega
        have := congrArg BitVec.toNat (beq_iff_eq.mp hbr)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
        simp at this
      · sym_steps to 0xa0
        sym_bind_regs rbNext
        have hend_eq : rbNext.x23 = partsPtr + BitVec.ofNat 64 (24 * (p :: rest).length) := by
          dsimp only [rbNext]
          rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) : BitVec 64) = 24#64 by decide]
          rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
          rw [← BitVec.ofNat_mul, Nat.mul_comm _ 24]
          rfl
        have hloop := wfp_loop_cons_ok
          (Frame := ptsToU64 fPtr .full signPtr ∗
            ptsToU64 (fPtr + 8#64) .full (BitVec.ofNat 64 signBs.length) ∗
            ptsToU64 (fPtr + 16#64) .full partsPtr ∗
            ptsToU64 (fPtr + 24#64) .full (BitVec.ofNat 64 (p :: rest).length) ∗
            (if 0 < signBs.length then ptsTo signPtr sdq signBs else emp))
          w hctx_wfp hctx_z64 bufPtr rb0 hsp_al0 hsp_cap0
          (p :: rest) partsPtr (partsPtr + BitVec.ofNat 64 (24 * (p :: rest).length))
          (curBs ++ signBs) rbNext emp (by simp) hparts_bnd rfl
          (by simp; omega) hsp1 rfl h19 h20 rfl hend_eq rfl hsm1
        refine Reaches.conseq ?_ ?_ hloop
        · sep_frame
        · intro pc'
          unfold FormattedOwn
          refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
            sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl ?_))))
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hsign_lt, hsign_bnd, hparts_lt, hparts_bnd, hf_bnd⟩ Entails.rfl))
          sep_frame
  -- Entry +0x00..+0x30
  refine Reaches.mono_pre (by sep_perm : _ ⊢ Ctx ∗ _) ?_
  apply wfp_dup_ctx hctx_wfp
  sym_steps to 0x30
  cases signBs with
  | nil =>
    sym_branch hbr
    sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (hafter_sign rbNext rfl hx1 hx0 hx2 (wfpSimdSaved_refl rb0))
    simp only [List.append_nil]
    unfold WfpSavedFrame
    sep_frame
  | cons sb srest =>
    apply wfp_dup_ctx w.hvtable_slot
    sym_branch hbr
    · exfalso
      have hlt : srest.length + 1 < 2 ^ 64 := by simpa [List.length_cons] using hsign_lt
      have := congrArg BitVec.toNat (beq_iff_eq.mp hbr)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      simp at this
    · have hlim_s : curBs.length + (sb :: srest).length ≤ w.limit := by omega
      have hsign_bnd' : signPtr.toNat + (sb :: srest).length ≤ 2 ^ 64 := hsign_bnd (by simp)
      have hsign_pts : (if 0 < (sb :: srest).length then ptsTo signPtr sdq (sb :: srest) else emp) ⊢
          ptsTo signPtr sdq (sb :: srest) := by
        simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte]; exact Entails.rfl
      sep_apply hsign_pts
      sym_steps to 0x40
      sym_call (w.hwrite_str bufPtr signPtr sdq curBs (sb :: srest) hlim_s)
      refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) ?_
      apply Reaches.pure_left; intro hw0
      have hbit0 : rb_ret.x0.getLsbD 0 = false := wfp_bit0_false hw0
      sym_branch hbr2
      have hsimd' : WfpSimdSaved rb_ret rb0 :=
        ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
      sym_bind_regs rbNext
      have hsimd'' : WfpSimdSaved rbNext rb0 := hsimd'
      refine Reaches.mono_pre ?_ (hafter_sign rbNext rfl hx1 hx0 hx2 hsimd'')
      have hsign_pts' : ptsTo signPtr sdq (sb :: srest) ⊢
          (if 0 < (sb :: srest).length then ptsTo signPtr sdq (sb :: srest) else emp) := by
        simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte]; exact Entails.rfl
      sep_apply hsign_pts'
      unfold WfpSavedFrame
      sep_frame

/-- Symbol-addressed `@[fn_spec]` contract for `core::fmt::Formatter::write_formatted_parts`. -/
@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter21write_formatted_parts"]
public theorem write_formatted_parts_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx)
    (hsym : pl.symAddr fmtWritePartsSym = pl.atomAddr fmtWritePartsAtom.id)
    (hctx_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl)
    (hctx_z64 : Ctx ⊢ RODataAtomLoaded fltZero64Atom pl)
    (bufPtr fPtr signPtr : BitVec 64) (sdq : Dfrac) (signBs : List (BitVec 8))
    (partsPtr : BitVec 64) (parts : List FmtPart) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr fmtWritePartsSym) Ctx
      (writeFormattedPartsSpec w bufPtr fPtr signPtr sdq signBs partsPtr parts curBs) := by
  rw [hsym]
  exact write_formatted_parts_atom_ok w hctx_wfp hctx_z64 bufPtr fPtr signPtr sdq signBs partsPtr parts curBs

/-- Verified `AbiCallOk` contract for `core::fmt::Formatter::pad_formatted_parts` on
    `UnpaddedFmtOwn` (`flags = 0x60000020#32`, `width = 0#16`). -/
public theorem pad_formatted_parts_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx)
    (hctx_pad : Ctx ⊢ CodeAtomLoaded fmtPadPartsAtom pl)
    (hctx_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl)
    (hctx_z64 : Ctx ⊢ RODataAtomLoaded fltZero64Atom pl)
    (hnov_pad : pl.veneerAt fmtPadPartsAtom.id 0x6c = none)
    (fmtPtr bufPtr fPtr signPtr : BitVec 64) (sdq : Dfrac) (signBs : List (BitVec 8))
    (partsPtr : BitVec 64) (parts : List FmtPart) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr fmtPadPartsAtom.id) Ctx
      (padFormattedPartsSpec w fmtPtr bufPtr fPtr signPtr sdq signBs partsPtr parts curBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [padFormattedPartsSpec, writeFormattedPartsStackNeed]
  rw [unpaddedFmtOwn_eq_split]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb0.x0 = fmtPtr ∧ rb0.x1 = fPtr ∧ curBs.length + signBs.length + (fmtPartsBytes parts).length ≤ w.limit⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hx0, hx1, hlim⟩
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜fmtPtr ≠ 0#64 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hfmt_nn, hfmt_al, hfmt_bnd⟩
  -- Split [fmtPtr+16..+24) (`leBytes64 0x60000020#64`) to read 2 bytes at +20 (`0#16`)
  have hflags_eq : ptsTo (fmtPtr + 16#64) .full (Arm64.leBytes64 0x60000020#64) =
      (ptsTo (fmtPtr + 16#64) .full [0x20#8, 0x00#8, 0x00#8, 0x60#8] ∗
       ptsTo (fmtPtr + 20#64) .full (Arm64.leBytes16 0#16) ∗
       ptsTo (fmtPtr + 22#64) .full [0x00#8, 0x00#8]) := by
    have heq : Arm64.leBytes64 0x60000020#64 =
        [0x20#8, 0x00#8, 0x00#8, 0x60#8] ++ (Arm64.leBytes16 0#16 ++ [0x00#8, 0x00#8]) := by decide
    rw [heq]
    have h1 := ptsTo_append (addr := fmtPtr + 16#64) (dq := .full)
      (bs1 := [0x20#8, 0x00#8, 0x00#8, 0x60#8]) (bs2 := Arm64.leBytes16 0#16 ++ [0x00#8, 0x00#8]) (by decide)
    have h2 := ptsTo_append (addr := fmtPtr + 20#64) (dq := .full)
      (bs1 := Arm64.leBytes16 0#16) (bs2 := [0x00#8, 0x00#8]) (by decide)
    have ha1 : fmtPtr + 16#64 + BitVec.ofNat 64 [0x20#8, 0x00#8, 0x00#8, 0x60#8].length = fmtPtr + 20#64 := by
      rw [show [0x20#8, 0x00#8, 0x00#8, 0x60#8].length = 4 by decide]; bv_solve
    have ha2 : fmtPtr + 20#64 + BitVec.ofNat 64 (Arm64.leBytes16 0#16).length = fmtPtr + 22#64 := by
      rw [show (Arm64.leBytes16 0#16).length = 2 by decide]; bv_solve
    rw [ha1] at h1; rw [ha2] at h2
    rw [h1, h2]
  have hflags_split : ptsTo (fmtPtr + 16#64) .full (Arm64.leBytes64 0x60000020#64) ⊢
      ptsTo (fmtPtr + 16#64) .full [0x20#8, 0x00#8, 0x00#8, 0x60#8] ∗
      ptsTo (fmtPtr + 20#64) .full (Arm64.leBytes16 0#16) ∗
      ptsTo (fmtPtr + 22#64) .full [0x00#8, 0x00#8] := Entails.of_eq hflags_eq
  have hflags_join :
      ptsTo (fmtPtr + 16#64) .full [0x20#8, 0x00#8, 0x00#8, 0x60#8] ∗
      ptsTo (fmtPtr + 20#64) .full (Arm64.leBytes16 0#16) ∗
      ptsTo (fmtPtr + 22#64) .full [0x00#8, 0x00#8] ⊢
      ptsTo (fmtPtr + 16#64) .full (Arm64.leBytes64 0x60000020#64) := Entails.of_eq hflags_eq.symm
  refine Reaches.mono_pre (by sep_perm : _ ⊢ Ctx ∗ _) ?_
  apply wfp_dup_ctx hctx_pad
  refine Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono hflags_split Entails.rfl)) ?_
  sym_stack_alloc 112
  stack_frame split (rb0.sp - 112#64) [32, 16, 16, 16, 16, 16]
  sym_steps to 0x6c
  sym_bupd (ptsTo_uninit_of_full (rb0.sp - 112#64 + 32#64) (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30))
  sym_bupd (ptsTo_uninit_of_full (rb0.sp - 112#64 + 48#64) (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25))
  sym_bupd (ptsTo_uninit_of_full (rb0.sp - 112#64 + 64#64) (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23))
  sym_bupd (ptsTo_uninit_of_full (rb0.sp - 112#64 + 80#64) (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21))
  sym_bupd (ptsTo_uninit_of_full (rb0.sp - 112#64 + 96#64) (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19))
  simp only [List.length_append, show ∀ v, (Arm64.leBytes64 v).length = 8 from fun _ => by simp [Arm64.leBytes64]]
  stack_frame join (rb0.sp - 112#64)
  sym_stack_free
  sym_jump
  sym_bind_regs rbNext
  have hsp_eq : rbNext.sp = rb0.sp := rfl
  have hfmt_repack :
      ptsTo fmtPtr .full (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 w.vtablePtr) ∗
      ptsTo (fmtPtr + 16#64) .full [0x20#8, 0x00#8, 0x00#8, 0x60#8] ∗
      ptsTo (fmtPtr + 20#64) .full (Arm64.leBytes16 0#16) ∗
      ptsTo (fmtPtr + 22#64) .full [0x00#8, 0x00#8] ⊢
      UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr := by
    rw [unpaddedFmtOwn_eq_split]
    exact pure_sepConj_intro_left ⟨hfmt_nn, hfmt_al, hfmt_bnd⟩ (sepConj_mono Entails.rfl hflags_join)
  have hwfp := write_formatted_parts_atom_ok w hctx_wfp hctx_z64
    bufPtr fPtr signPtr sdq signBs partsPtr parts curBs
  have hcall := hwfp rbNext (112 + w.stackNeed) hsp0 (Nat.le_refl _)
  refine Reaches.conseq ?_ ?_ (Reaches.frame
    (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr) hcall)
  · dsimp only [writeFormattedPartsSpec]
    rw [hsp_eq]
    have hpre_p :
        w.state bufPtr curBs ∗
        FormattedOwn fPtr signPtr sdq signBs partsPtr parts ⊢
        ⌜rbNext.x0 = bufPtr ∧ rbNext.x1 = w.vtablePtr ∧ rbNext.x2 = fPtr ∧
          curBs.length + signBs.length + (fmtPartsBytes parts).length ≤ w.limit⌝ ∗
        w.state bufPtr curBs ∗
        FormattedOwn fPtr signPtr sdq signBs partsPtr parts :=
      pure_sepConj_intro_left ⟨rfl, rfl, hx1, hlim⟩ Entails.rfl
    sep_apply hfmt_repack
    sep_apply hpre_p
    sep_frame
  · intro pc'
    dsimp only [writeFormattedPartsSpec]
    rw [hsp_eq]
    rw [sepConj_assoc]
    refine sepConj_mono Entails.rfl ?_
    rw [sepConj_comm _ (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr), sepExists_sepConj_right]
    refine sepExists_mono fun rb' => ?_
    rw [sepConj_left_comm]
    refine pure_sepConj_elim_left fun hcs' =>
      pure_sepConj_intro_left ⟨hcs'.x19_eq, hcs'.x20_eq, hcs'.x21_eq, hcs'.x22_eq, hcs'.x23_eq,
        hcs'.x24_eq, hcs'.x25_eq, hcs'.x26_eq, hcs'.x27_eq, hcs'.x28_eq, hcs'.x29_eq,
        hcs'.sp_eq.trans hsp_eq, hcs'.d8_eq, hcs'.d9_eq, hcs'.d10_eq, hcs'.d11_eq,
        hcs'.d12_eq, hcs'.d13_eq, hcs'.d14_eq, hcs'.d15_eq⟩ (by rw [unpaddedFmtOwn_eq_split]; sep_perm)

/-- Symbol-addressed `@[fn_spec]` contract for `core::fmt::Formatter::pad_formatted_parts`. -/
@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter19pad_formatted_parts"]
public theorem pad_formatted_parts_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx)
    (hsym : pl.symAddr fmtPadPartsSym = pl.atomAddr fmtPadPartsAtom.id)
    (hctx_pad : Ctx ⊢ CodeAtomLoaded fmtPadPartsAtom pl)
    (hctx_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl)
    (hctx_z64 : Ctx ⊢ RODataAtomLoaded fltZero64Atom pl)
    (hnov_pad : pl.veneerAt fmtPadPartsAtom.id 0x6c = none)
    (fmtPtr bufPtr fPtr signPtr : BitVec 64) (sdq : Dfrac) (signBs : List (BitVec 8))
    (partsPtr : BitVec 64) (parts : List FmtPart) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr fmtPadPartsSym) Ctx
      (padFormattedPartsSpec w fmtPtr bufPtr fPtr signPtr sdq signBs partsPtr parts curBs) := by
  rw [hsym]
  exact pad_formatted_parts_atom_ok w hctx_pad hctx_wfp hctx_z64 hnov_pad
    fmtPtr bufPtr fPtr signPtr sdq signBs partsPtr parts curBs


end VerifiedLibraries.RustStd
