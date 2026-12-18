/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Error::fmt` & Internal `Display::fmt` Helpers (`LibsignalBinary.Proofs.Spqr.ErrorFmt`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for `spqr`'s `Display::fmt` hierarchy in
`LibsignalBinary`:
`<PolynomialError/EncodingError/serialize::Error/&str/&u32/&u64 as Display>::fmt` and exported
`<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) across all 16 `Error` variants.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ErrorFmt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches affine_elim emp_sepConj sepConj_emp
  sepConj_assoc sepExists_sepConj_left sepExists_sepConj_right sepExists_mono sepExists_intro
  sepConj_elim_left sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup ptsTo_append length_leBytes64
  length_leBytes32 bupd_intro)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (FmtWriteVtable formatterBytes defaultFmtFlags displayU64Spec)
open CryptoVerification.LibsignalSpqrV1 (Error)
open LibsignalBinary.Proofs.Spqr.Defs (spqrErrorFmtSym extFmtWriteSym extFormatterWriteStrSym
  extDisplayStrSym extDisplayU32Sym extDisplayU64Sym spqrErrorTag SpqrErrorBytesMatch SpqrErrorOwn
  reaches_pull_pure_4)
open LibsignalBinary.Generated.Spqr (
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial15PolynomialErrorNtB6_7Display3fmtBBAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCs9vWyNfiRYgx_4spqr8encoding13EncodingErrorNtB6_7Display3fmtBzAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCs9vWyNfiRYgx_4spqr9serialize5ErrorNtB6_7Display3fmtBzAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCs9vWyNfiRYgx_4spqrAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRmNtB6_7Display3fmtCs9vWyNfiRYgx_4spqrAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRyNtB6_7Display3fmtCs9vWyNfiRYgx_4spqrAtom
  rNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  spqr_rNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom str1_1_offa31Atom str1_1_offafdAtom
  str1_1_offb1aAtom str1_1_offb2dAtom str1_1_offb3fAtom str1_1_offb51Atom
  str1_1_offb61Atom str1_1_offb7bAtom str1_1_offba0Atom)

/-! ## 1. Atom Abbreviations, Placement, & Persistent Code/ROData Context -/
abbrev polyErrRefFmtAtom := rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial15PolynomialErrorNtB6_7Display3fmtBBAtom
abbrev encErrRefFmtAtom := rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCs9vWyNfiRYgx_4spqr8encoding13EncodingErrorNtB6_7Display3fmtBzAtom
abbrev serErrRefFmtAtom := rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCs9vWyNfiRYgx_4spqr9serialize5ErrorNtB6_7Display3fmtBzAtom
abbrev displayRefStrAtom := rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCs9vWyNfiRYgx_4spqrAtom
abbrev displayRefU32Atom := rNvXs1i_NtCs2kXltWtc1W_4core3fmtRmNtB6_7Display3fmtCs9vWyNfiRYgx_4spqrAtom
abbrev displayRefU64Atom := rNvXs1i_NtCs2kXltWtc1W_4core3fmtRyNtB6_7Display3fmtCs9vWyNfiRYgx_4spqrAtom
abbrev spqrErrorFmtAtom := rNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
#derive_code_word_tree spqrErrorFmtAtom
abbrev spqrErrorFmtJtAtom := spqr_rNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom

structure SpqrErrorFmtPlacement (pl : LinkPlacement) : Prop where
  sym_err_fmt : pl.symAddr spqrErrorFmtSym = pl.atomAddr spqrErrorFmtAtom.id := by decide
  ven_poly_24 : pl.veneerAt polyErrRefFmtAtom.id 0x24 = none := by decide
  ven_poly_34 : pl.veneerAt polyErrRefFmtAtom.id 0x34 = none := by decide
  ven_poly_44 : pl.veneerAt polyErrRefFmtAtom.id 0x44 = none := by decide
  ven_enc_34 : pl.veneerAt encErrRefFmtAtom.id 0x34 = none := by decide
  ven_enc_68 : pl.veneerAt encErrRefFmtAtom.id 0x68 = none := by decide
  ven_enc_8c : pl.veneerAt encErrRefFmtAtom.id 0x8c = none := by decide
  ven_ser_20 : pl.veneerAt serErrRefFmtAtom.id 0x20 = none := by decide
  ven_ser_30 : pl.veneerAt serErrRefFmtAtom.id 0x30 = none := by decide
  ven_ref_str : pl.veneerAt displayRefStrAtom.id 0x10 = none := by decide
  ven_ref_u32 : pl.veneerAt displayRefU32Atom.id 0x04 = none := by decide
  ven_ref_u64 : pl.veneerAt displayRefU64Atom.id 0x04 = none := by decide
  ven_err_44 : pl.veneerAt spqrErrorFmtAtom.id 0x44 = none := by decide
  ven_err_70 : pl.veneerAt spqrErrorFmtAtom.id 0x70 = none := by decide
  ven_err_a8 : pl.veneerAt spqrErrorFmtAtom.id 0xa8 = none := by decide
  ven_err_e0 : pl.veneerAt spqrErrorFmtAtom.id 0xe0 = none := by decide
  ven_err_10c : pl.veneerAt spqrErrorFmtAtom.id 0x10c = none := by decide
  ven_err_148 : pl.veneerAt spqrErrorFmtAtom.id 0x148 = none := by decide
  ven_err_174 : pl.veneerAt spqrErrorFmtAtom.id 0x174 = none := by decide
  ven_err_194 : pl.veneerAt spqrErrorFmtAtom.id 0x194 = none := by decide
  ven_err_1b4 : pl.veneerAt spqrErrorFmtAtom.id 0x1b4 = none := by decide
  ven_err_1d4 : pl.veneerAt spqrErrorFmtAtom.id 0x1d4 = none := by decide
  ven_err_1f4 : pl.veneerAt spqrErrorFmtAtom.id 0x1f4 = none := by decide
  ven_err_220 : pl.veneerAt spqrErrorFmtAtom.id 0x220 = none := by decide
  ven_err_268 : pl.veneerAt spqrErrorFmtAtom.id 0x268 = none := by decide
  ven_err_2a0 : pl.veneerAt spqrErrorFmtAtom.id 0x2a0 = none := by decide
  ven_err_2d8 : pl.veneerAt spqrErrorFmtAtom.id 0x2d8 = none := by decide
  ven_err_304 : pl.veneerAt spqrErrorFmtAtom.id 0x304 = none := by decide

@[expose] def SpqrErrorFmtCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded polyErrRefFmtAtom pl ∗ CodeAtomLoaded encErrRefFmtAtom pl ∗ CodeAtomLoaded serErrRefFmtAtom pl ∗
  CodeAtomLoaded displayRefStrAtom pl ∗ CodeAtomLoaded displayRefU32Atom pl ∗ CodeAtomLoaded displayRefU64Atom pl ∗
  CodeAtomLoaded spqrErrorFmtAtom pl ∗ RODataAtomLoaded spqrErrorFmtJtAtom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom pl ∗ RODataAtomLoaded str1_1_offa31Atom pl ∗
  RODataAtomLoaded str1_1_offafdAtom pl ∗ RODataAtomLoaded str1_1_offb1aAtom pl ∗ RODataAtomLoaded str1_1_offb2dAtom pl ∗
  RODataAtomLoaded str1_1_offb3fAtom pl ∗ RODataAtomLoaded str1_1_offb51Atom pl ∗ RODataAtomLoaded str1_1_offb61Atom pl ∗
  RODataAtomLoaded str1_1_offb7bAtom pl ∗ RODataAtomLoaded str1_1_offba0Atom pl

instance instSepPersistentSpqrErrorFmtCodeCtx (pl : LinkPlacement) : SepPersistent (SpqrErrorFmtCodeCtx pl) := by unfold SpqrErrorFmtCodeCtx; infer_instance

/-! ## 2. Pure Multi-Chunk Formatting Models & `core::fmt` Contracts -/

@[expose] def FmtWriteChunksRel {σ : Type} (onWrite : σ → List (BitVec 8) → σ → Bool → Prop) :
    List (List (BitVec 8)) → σ → σ → Bool → Prop
  | [], s, s', failed => s' = s ∧ failed = false
  | c :: cs, s, s', failed => (failed = true ∧ onWrite s c s' true) ∨
      ∃ s_mid : σ, onWrite s c s_mid false ∧ FmtWriteChunksRel onWrite cs s_mid s' failed

theorem fmtWriteChunksRel_of_single {σ : Type} {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {bs : List (BitVec 8)} {s s' : σ} {failed : Bool} (h : onWrite s bs s' failed) :
    FmtWriteChunksRel onWrite [bs] s s' failed := by
  cases failed with | true => exact Or.inl ⟨rfl, h⟩ | false => exact Or.inr ⟨s', h, rfl, rfl⟩

abbrev litPolyErrPrefix : List (BitVec 8) := [0x50#8, 0x6f#8, 0x6c#8, 0x79#8, 0x6e#8, 0x6f#8, 0x6d#8, 0x69#8, 0x61#8, 0x6c#8, 0x20#8, 0x65#8, 0x72#8, 0x72#8, 0x6f#8, 0x72#8, 0x3a#8, 0x20#8]
abbrev litEpochRange : List (BitVec 8) := [0x65#8, 0x70#8, 0x6f#8, 0x63#8, 0x68#8, 0x20#8, 0x6e#8, 0x6f#8, 0x74#8, 0x20#8, 0x69#8, 0x6e#8, 0x20#8, 0x76#8, 0x61#8, 0x6c#8, 0x69#8, 0x64#8, 0x20#8, 0x72#8, 0x61#8, 0x6e#8, 0x67#8, 0x65#8, 0x3a#8, 0x20#8]
abbrev litEncErr : List (BitVec 8) := [0x45#8, 0x6e#8, 0x63#8, 0x6f#8, 0x64#8, 0x69#8, 0x6e#8, 0x67#8, 0x20#8, 0x65#8, 0x72#8, 0x72#8, 0x6f#8, 0x72#8, 0x3a#8, 0x20#8]
abbrev litSerErr : List (BitVec 8) := [0x53#8, 0x65#8, 0x72#8, 0x69#8, 0x61#8, 0x6c#8, 0x69#8, 0x7a#8, 0x61#8, 0x74#8, 0x69#8, 0x6f#8, 0x6e#8, 0x3a#8, 0x20#8]
abbrev litKeyJump0 : List (BitVec 8) := [0x4b#8, 0x65#8, 0x79#8, 0x20#8, 0x6a#8, 0x75#8, 0x6d#8, 0x70#8, 0x3a#8, 0x20#8]
abbrev litKeyJump1 : List (BitVec 8) := [0x20#8, 0x2d#8, 0x20#8]
abbrev litKeyTrimmed : List (BitVec 8) := [0x4b#8, 0x65#8, 0x79#8, 0x20#8, 0x74#8, 0x72#8, 0x69#8, 0x6d#8, 0x6d#8, 0x65#8, 0x64#8, 0x3a#8, 0x20#8]
abbrev litKeyReq : List (BitVec 8) := [0x4b#8, 0x65#8, 0x79#8, 0x20#8, 0x61#8, 0x6c#8, 0x72#8, 0x65#8, 0x61#8, 0x64#8, 0x79#8, 0x20#8, 0x72#8, 0x65#8, 0x71#8, 0x75#8, 0x65#8, 0x73#8, 0x74#8, 0x65#8, 0x64#8, 0x3a#8, 0x20#8]
abbrev litSendDec0 : List (BitVec 8) := [0x53#8, 0x65#8, 0x6e#8, 0x64#8, 0x20#8, 0x6b#8, 0x65#8, 0x79#8, 0x20#8, 0x65#8, 0x70#8, 0x6f#8, 0x63#8, 0x68#8, 0x20#8, 0x64#8, 0x65#8, 0x63#8, 0x72#8, 0x65#8, 0x61#8, 0x73#8, 0x65#8, 0x64#8, 0x20#8, 0x28#8]
abbrev litSendDec1 : List (BitVec 8) := [0x20#8, 0x2d#8, 0x3e#8, 0x20#8]
abbrev litInvalidParams : List (BitVec 8) := [0x49#8, 0x6e#8, 0x76#8, 0x61#8, 0x6c#8, 0x69#8, 0x64#8, 0x20#8, 0x70#8, 0x61#8, 0x72#8, 0x61#8, 0x6d#8, 0x73#8, 0x3a#8, 0x20#8]
@[expose] def polyErrFmtBytes (sub : BitVec 8) : List (BitVec 8) :=
  if sub = 0#8 then lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom.bytes
  else if sub = 1#8 then lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom.bytes else lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom.bytes
@[expose] def serializeErrFmtBytes (sub : BitVec 8) : List (BitVec 8) :=
  if sub = 1#8 then lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom.bytes else lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom.bytes
@[expose] def encodingErrFmtChunks (sub : BitVec 8) : List (List (BitVec 8)) :=
  if sub.toNat ≤ 2 then [litPolyErrPrefix, polyErrFmtBytes sub]
  else if sub = 3#8 then [lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes] else [lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes]
@[expose] def fmtTemplate1Bytes (lit0 : List (BitVec 8)) : List (BitVec 8) := BitVec.ofNat 8 lit0.length :: (lit0 ++ [0xc0#8, 0x00#8])
@[expose] def fmtTemplateSuffix (lit2 : List (BitVec 8)) : List (BitVec 8) :=
  if lit2 = [] then [0x00#8] else BitVec.ofNat 8 lit2.length :: (lit2 ++ [0x00#8])
@[expose] def fmtTemplate2Bytes (lit0 lit1 lit2 : List (BitVec 8)) : List (BitVec 8) :=
  BitVec.ofNat 8 lit0.length :: (lit0 ++ [0xc0#8, BitVec.ofNat 8 lit1.length] ++ lit1 ++ [0xc0#8] ++ fmtTemplateSuffix lit2)

@[expose] def SpqrErrorFmtChunks (err : Error) (cs : List (List (BitVec 8))) : Prop :=
  match err with
  | .stateDecode => cs = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom.bytes]
  | .notImplemented => cs = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom.bytes]
  | .msgDecode => cs = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom.bytes]
  | .macVerifyFailed => cs = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom.bytes]
  | .epochOutOfRange ep => cs = [litEpochRange, formatDecimalNat ep.toNat]
  | .encodingDecoding => ∃ sub : BitVec 8, sub.toNat ≤ 3 ∧ cs = litEncErr :: encodingErrFmtChunks sub
  | .serialization => ∃ sub : BitVec 8, sub.toNat ≤ 1 ∧ cs = [litSerErr, serializeErrFmtBytes sub]
  | .versionMismatch => cs = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom.bytes]
  | .minimumVersion => cs = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom.bytes]
  | .keyJump ctr atIdx => cs = [litKeyJump0, formatDecimalNat ctr.toNat, litKeyJump1, formatDecimalNat atIdx.toNat]
  | .keyTrimmed atIdx => cs = [litKeyTrimmed, formatDecimalNat atIdx.toNat]
  | .keyAlreadyRequested atIdx => cs = [litKeyReq, formatDecimalNat atIdx.toNat]
  | .erroneousDataReceived => cs = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom.bytes]
  | .sendKeyEpochDecreased sendEp ep => cs = [litSendDec0, formatDecimalNat sendEp.toNat, litSendDec1, formatDecimalNat ep.toNat, [0x29#8]]
  | .invalidParams msg => cs = [litInvalidParams, msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat]
  | .chainNotAvailable => cs = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom.bytes]

@[expose] def formatterWriteStrUnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (wsStackNeed : Nat) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16) (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := wsStackNeed
  pre := fun rb => ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
  post := fun _ rb' => ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜vt.onWrite s bs s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed
@[expose] def displayStrUnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (strStackNeed : Nat) (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := strStackNeed
  pre := fun rb => ⌜rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = fmtPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr sdq bs ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ vt.recv dataPtr s false
  post := fun _ rb' => ptsTo strPtr sdq bs ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜vt.onWrite s bs s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed
@[expose] def displayU32UnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (u32StackNeed : Nat) (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := u32StackNeed
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat % 4 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ vt.recv dataPtr s false
  post := fun _ rb' => ptsToU32 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed
@[expose] def spqrDisplaySpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (extraPure : Prop) (argRes : SepProp)
    (argChunks : List (List (BitVec 8))) (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ extraPure⌝ ∗
    argRes ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ vt.recv dataPtr s false
  post := fun _ rb' => argRes ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜FmtWriteChunksRel vt.onWrite argChunks s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed
abbrev fmtChunksArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp) (argChunks : List (List (BitVec 8))) (valPtr fmtPtr dataPtr : BitVec 64) (s : σ) : AbiSpec :=
  spqrDisplaySpec vt argStackNeed True argRes argChunks valPtr fmtPtr dataPtr .full defaultFmtFlags 0#16 s
@[expose] def fmtWrite1Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp) (lit0 : List (BitVec 8)) (argChunks : List (List (BitVec 8)))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb => let tpl := fmtTemplate1Bytes lit0
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧ 1 ≤ lit0.length ∧ lit0.length < 128 ∧ templatePtr.toNat + tpl.length ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo templatePtr tdq tpl ∗ ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ vt.recv dataPtr s false
  post := fun _ rb' => let tpl := fmtTemplate1Bytes lit0
    ptsTo templatePtr tdq tpl ∗ ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜FmtWriteChunksRel vt.onWrite (lit0 :: argChunks) s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed
@[expose] def fmtWrite2Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStack0 argStack1 : Nat) (argRes0 argRes1 : SepProp) (lit0 lit1 lit2 : List (BitVec 8)) (chunks0 chunks1 : List (List (BitVec 8)))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max (Nat.max argStack0 argStack1) vt.stackNeed
  pre := fun rb => let tpl := fmtTemplate2Bytes lit0 lit1 lit2
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧ 1 ≤ lit0.length ∧ lit0.length < 128 ∧ 1 ≤ lit1.length ∧ lit1.length < 128 ∧ lit2.length < 128 ∧ templatePtr.toNat + tpl.length ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo templatePtr tdq tpl ∗ ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗ argRes0 ∗ argRes1 ∗ vt.recv dataPtr s false
  post := fun _ rb' => let tpl := fmtTemplate2Bytes lit0 lit1 lit2
    let out := lit0 :: (chunks0 ++ (lit1 :: (chunks1 ++ (if lit2 = [] then [] else [lit2]))))
    ptsTo templatePtr tdq tpl ∗ ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗ argRes0 ∗ argRes1 ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜FmtWriteChunksRel vt.onWrite out s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

structure SpqrFmtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) {σ : Type} (vt : FmtWriteVtable onExit ctx σ) where
  wsStackNeed : Nat
  strStackNeed : Nat
  u32StackNeed : Nat
  write_str_ok : ∀ fmtPtr dataPtr fdq flags prec strPtr sdq bs s,
    AbiCallOk onExit (pl.symAddr extFormatterWriteStrSym) ctx (formatterWriteStrUnpaddedSpec vt wsStackNeed fmtPtr dataPtr fdq flags prec strPtr sdq bs s)
  display_str_ok : ∀ strPtr sdq bs fmtPtr dataPtr fdq flags prec s,
    AbiCallOk onExit (pl.symAddr extDisplayStrSym) ctx (displayStrUnpaddedSpec vt strStackNeed strPtr sdq bs fmtPtr dataPtr fdq flags prec s)
  display_u32_ok : ∀ valPtr vdq v fmtPtr dataPtr fdq flags prec s,
    AbiCallOk onExit (pl.symAddr extDisplayU32Sym) ctx (displayU32UnpaddedSpec vt u32StackNeed valPtr vdq v fmtPtr dataPtr fdq flags prec s)
  display_u64_ok : ∀ valPtr vdq v fmtPtr dataPtr fdq flags prec s,
    AbiCallOk onExit (pl.symAddr extDisplayU64Sym) ctx (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s)
  fmt_write1_ok : ∀ {ctx1 : SepProp} [SepPersistent ctx1], (ctx1 ⊢ ctx) →
    ∀ argStackNeed argRes lit0 argChunks dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s,
      (∀ fmtPtr s0, AbiCallOk onExit fmtFn ctx1 (fmtChunksArgSpec vt argStackNeed argRes argChunks valPtr fmtPtr dataPtr s0)) →
      AbiCallOk onExit (pl.symAddr extFmtWriteSym) ctx1 (fmtWrite1Spec vt argStackNeed argRes lit0 argChunks dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s)
  fmt_write2_ok : ∀ {ctx1 : SepProp} [SepPersistent ctx1], (ctx1 ⊢ ctx) →
    ∀ argStack0 argStack1 argRes0 argRes1 lit0 lit1 lit2 chunks0 chunks1 dataPtr templatePtr tdq argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 adq s,
      (∀ fmtPtr s0, AbiCallOk onExit fmtFn0 ctx1 (fmtChunksArgSpec vt argStack0 argRes0 chunks0 valPtr0 fmtPtr dataPtr s0)) →
      (∀ fmtPtr s1, AbiCallOk onExit fmtFn1 ctx1 (fmtChunksArgSpec vt argStack1 argRes1 chunks1 valPtr1 fmtPtr dataPtr s1)) →
      AbiCallOk onExit (pl.symAddr extFmtWriteSym) ctx1
        (fmtWrite2Spec vt argStack0 argStack1 argRes0 argRes1 lit0 lit1 lit2 chunks0 chunks1 dataPtr templatePtr tdq argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 adq s)

@[expose] def spqrErrorStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {vt : FmtWriteVtable onExit ctx σ} (deps : SpqrFmtDeps onExit pl ctx vt) : Nat :=
  440 + deps.wsStackNeed + deps.strStackNeed + deps.u32StackNeed + vt.stackNeed
@[expose] def spqrErrorFmtSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) (selfPtr : BitVec 64)
    (dq : Dfrac) (err : Error) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := spqrErrorStackNeed deps
  pre := fun rb => ⌜rb.x0 = selfPtr ∧ rb.x1 = fmtPtr ∧ selfPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    SpqrErrorOwn selfPtr dq err ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ vt.recv dataPtr s false
  post := fun _ rb' => SpqrErrorOwn selfPtr dq err ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ cs : List (List (BitVec 8)),
      ⌜SpqrErrorFmtChunks err cs ∧ FmtWriteChunksRel vt.onWrite cs s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

/-! ## 3. Shared `.rodata`, Stack/Slice, & Internal `Display::fmt` Proofs -/

private theorem formatterBytes_read0 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 0 = d := by change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 0 = d; simp
private theorem formatterBytes_read8 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 8 = v := by change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 8 = v; simp
attribute [local simp] formatterBytes_read0 formatterBytes_read8

private theorem reaches_congr_pc {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64} {state : SepProp} {post : BitVec 64 → SepProp}
    (hpc : pc = pc') (hk : Reaches onExit pc' state post) : Reaches onExit pc state post := hpc ▸ hk
private theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size) (by omega) hrel hlen
private theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {callerAtom : AtomSep.ObjLink.CodeAtom}
    {atom : ObjDataAtom} {pl : LinkPlacement} {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ state ∗ ctx) (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) → (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) : Reaches onExit pc state post := by
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧ (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl)) (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧ (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx := sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by omega)
private theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) : Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; exact Reaches.exists_left hk
private theorem reaches_hoist_ip {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {S U ctx R X0 Sstr X1 V : SepProp} {Q : Prop} {post : BitVec 64 → SepProp}
    (hk : Q → Reaches onExit pc (S ∗ U ∗ (ctx ∗ Sstr) ∗ R ∗ X0 ∗ X1 ∗ V) post) :
    Reaches onExit pc (S ∗ U ∗ ctx ∗ R ∗ X0 ∗ (⌜Q⌝ ∗ Sstr) ∗ X1 ∗ V) post := Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)
private theorem stack_off_toNat {sp : BitVec 64} {frame off : Nat} (hsp : frame ≤ sp.toNat) (hoff : off ≤ frame) (hf : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
  have hlt := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le]; · simp only [BitVec.toNat_ofNat]; omega
    · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sp.toNat - frame + off < 2 ^ 64)]
private theorem stack_off_bound {sp : BitVec 64} {frame off sz : Nat} (hsp : frame ≤ sp.toNat) (hoff : off + sz ≤ frame := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by have h := stack_off_toNat hsp (off := off) (by omega) hf; have := sp.isLt; omega
private theorem stack_off_align8 {sp : BitVec 64} {frame off : Nat} (hal : sp.toNat % 16 = 0) (hsp : frame ≤ sp.toNat) (hf8 : frame % 8 = 0 := by decide)
    (ho8 : off % 8 = 0 := by decide) (hoff : off ≤ frame := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat % 8 = 0 := by rw [stack_off_toNat hsp hoff hf]; omega
private theorem self_off_toNat {ptr : BitVec 64} {off : Nat} (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hoff : off < 24 := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ptr.toNat + off < 2 ^ 64)]
private theorem self_off_align4 {ptr : BitVec 64} {off : Nat} (hal8 : ptr.toNat % 8 = 0) (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hd : off % 4 = 0 := by decide) (ho : off < 24 := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat % 4 = 0 := by rw [self_off_toNat h24 ho]; omega
private theorem self_off_align8 {ptr : BitVec 64} {off : Nat} (hal8 : ptr.toNat % 8 = 0) (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hd : off % 8 = 0 := by decide) (ho : off < 24 := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat % 8 = 0 := by rw [self_off_toNat h24 ho]; omega
private theorem self_off_bound {ptr : BitVec 64} {off sz : Nat} (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hoff : off + sz ≤ 24 := by decide) (ho : off < 24 := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by rw [self_off_toNat h24 ho]; omega
private theorem x29_sub16_eq (base : BitVec 64) : base + 64#64 - 16#64 = base + 48#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem lift_single_fmt_post {σ : Type} {onWrite : σ → List (BitVec 8) → σ → Bool → Prop} {recv : BitVec 64 → σ → Bool → SepProp}
    {bs : List (BitVec 8)} {dataPtr : BitVec 64} {s : σ} {w0 : BitVec 32} :
    (∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜onWrite s bs s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ recv dataPtr s' failed) ⊢
    (∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜FmtWriteChunksRel onWrite [bs] s s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ recv dataPtr s' failed) :=
  sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hw, hr⟩ => pure_sepConj_intro_left ⟨fmtWriteChunksRel_of_single hw, hr⟩ Entails.rfl
private theorem drop_discarded_and_lift {σ : Type} {onWrite : σ → List (BitVec 8) → σ → Bool → Prop} {recv : BitVec 64 → σ → Bool → SepProp}
    {roAddr : BitVec 64} {roBytes bs : List (BitVec 8)} {dataPtr : BitVec 64} {s : σ} {w0 : BitVec 32} (hbs : roBytes = bs) :
    (ptsTo roAddr .discarded roBytes ∗ (∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜onWrite s roBytes s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ recv dataPtr s' failed)) ⊢
    (∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜FmtWriteChunksRel onWrite [bs] s s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ recv dataPtr s' failed) := by
  subst hbs; exact Entails.trans (sepConj_elim_right _ _) lift_single_fmt_post
private theorem spqrDisplaySpec_weaken_pure {onExit : ProcessOutcome → Prop} {vtCtx ctx : SepProp} [SepPersistent ctx] {σ : Type} {vt : FmtWriteVtable onExit vtCtx σ}
    {entry : BitVec 64} {stackNeed : Nat} {P : Prop} {argRes : SepProp} {chunks : List (List (BitVec 8))} {valPtr fmtPtr dataPtr : BitVec 64} {s : σ} (hP : P)
    (hok : AbiCallOk onExit entry ctx (spqrDisplaySpec vt stackNeed P argRes chunks valPtr fmtPtr dataPtr .full defaultFmtFlags 0#16 s)) :
    AbiCallOk onExit entry ctx (fmtChunksArgSpec vt stackNeed argRes chunks valPtr fmtPtr dataPtr s) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtChunksArgSpec, spqrDisplaySpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfmtAl, hfmt24, _⟩ => ?_
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hx0, hx1, hfmtAl, hfmt24, hP⟩ Entails.rfl))))
    (hok rb stackNeed hsp (Nat.le_refl _))

theorem display_ref_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) (refPtr strPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded displayRefStrAtom pl) (hven : pl.veneerAt displayRefStrAtom.id 0x10 = none) :
    AbiCallOk onExit (pl.atomAddr displayRefStrAtom.id) ctx
      (spqrDisplaySpec vt deps.strStackNeed (refPtr.toNat + 16 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs) [bs] refPtr fmtPtr dataPtr fdq flags prec s) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrDisplaySpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfmtAl, hfmt24, href16, hstrBd⟩ => ?_; subst hx0 hx1; sym_steps
  have hcall := deps.display_str_ok strPtr sdq bs rb.x1 dataPtr fdq flags prec s; sym_call hcall; exact lift_single_fmt_post

private theorem display_ref_str_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) {ctx1 : SepProp} [SepPersistent ctx1] (hsub : ctx1 ⊢ ctx)
    (refPtr strPtr : BitVec 64) (bs : List (BitVec 8)) (fmtPtr dataPtr : BitVec 64) (s : σ)
    (hcode : ctx1 ⊢ CodeAtomLoaded displayRefStrAtom pl) (hstr : ctx1 ⊢ ptsTo strPtr .discarded bs)
    (hven : pl.veneerAt displayRefStrAtom.id 0x10 = none) (href16 : refPtr.toNat + 16 ≤ 2 ^ 64) (hstrBd : strPtr.toNat + bs.length ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr displayRefStrAtom.id) ctx1
      (fmtChunksArgSpec vt deps.strStackNeed (ptsTo refPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length))) [bs] refPtr fmtPtr dataPtr s) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtChunksArgSpec, spqrDisplaySpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfmtAl, hfmt24, _⟩ => ?_; subst hx0 hx1
  have hdup : ctx1 ⊢ ctx1 ∗ ptsTo strPtr .discarded bs := Entails.trans (Entails.of_eq (pers_dup ctx1)) (sepConj_mono_right _ hstr)
  have hpre : (ctx1 ∗ regsOwn rb ∗ StackBelow rb.sp deps.strStackNeed ∗
      (ptsTo rb.x0 .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo rb.x1 .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗ vt.recv dataPtr s false)) ⊢
      (ctx1 ∗ regsOwn rb ∗ StackBelow rb.sp deps.strStackNeed ∗ (ptsTo strPtr .discarded bs ∗
        ptsTo rb.x0 .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo rb.x1 .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗ vt.recv dataPtr s false)) :=
    Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)
  refine Reaches.mono_pre hpre ?_; sym_steps
  have hsub2 : (ctx1 ∗ ptsTo strPtr .discarded bs) ⊢ ctx := Entails.trans (sepConj_elim_left _ _) hsub
  have hcode' : (ctx1 ∗ ptsTo strPtr .discarded bs) ⊢ CodeAtomLoaded displayRefStrAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  have hcall := AbiCallOk.mono_ctx hsub2 (deps.display_str_ok strPtr .discarded bs rb.x1 dataPtr .full defaultFmtFlags 0#16 s)
  sym_call hcall; exact drop_discarded_and_lift rfl

theorem display_ref_u32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl) (hven : pl.veneerAt displayRefU32Atom.id 0x04 = none) :
    AbiCallOk onExit (pl.atomAddr displayRefU32Atom.id) ctx
      (spqrDisplaySpec vt deps.u32StackNeed (refPtr.toNat + 8 ≤ 2 ^ 64 ∧ valPtr.toNat % 4 = 0 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32)
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU32 valPtr vdq v) [formatDecimalNat v.toNat] refPtr fmtPtr dataPtr fdq flags prec s) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrDisplaySpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfmtAl, hfmt24, href8, hvalAl, hf1, hf2⟩ => ?_; subst hx0 hx1; sym_steps
  have hcall := deps.display_u32_ok valPtr vdq v rb.x1 dataPtr fdq flags prec s; sym_call hcall; exact lift_single_fmt_post

theorem display_ref_u64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl) (hven : pl.veneerAt displayRefU64Atom.id 0x04 = none) :
    AbiCallOk onExit (pl.atomAddr displayRefU64Atom.id) ctx
      (spqrDisplaySpec vt (80 + Nat.max 160 vt.stackNeed) (refPtr.toNat + 8 ≤ 2 ^ 64 ∧ valPtr.toNat % 8 = 0 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32)
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU64 valPtr vdq v) [formatDecimalNat v.toNat] refPtr fmtPtr dataPtr fdq flags prec s) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrDisplaySpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfmtAl, hfmt24, href8, hvalAl, hf1, hf2⟩ => ?_; subst hx0 hx1; sym_steps
  have hcall := deps.display_u64_ok valPtr vdq v rb.x1 dataPtr fdq flags prec s; sym_call hcall; exact lift_single_fmt_post

set_option hygiene false in
local macro "with_ro" ctxTerm:term:max hcode:ident hro:ident hsub:ident hcodeP:ident hroBd:ident : tactic =>
  `(tactic| refine reaches_with_roData (by sep_rw [Entails.of_eq (pers_dup $ctxTerm)]; sep_perm) $hcode $hro fun $hsub $hcodeP $hroBd => ?_)
set_option hygiene false in
local macro "ref_ws_tail" roAtom:ident hro:ident hbs:term:max : tactic =>
  `(tactic| {
    sym_steps; with_ro ctx hcode $hro hsub hcode' hroBd
    have hws := AbiCallOk.mono_ctx hsub (deps.write_str_ok rb.x1 dataPtr fdq flags prec
      (pl.atomAddr (ObjDataAtom.id $roAtom)) .discarded (ObjDataAtom.bytes $roAtom) s)
    sym_call hws; exact drop_discarded_and_lift $hbs })

theorem serialize_error_ref_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : SpqrErrorFmtPlacement pl) (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr serErrRefFmtAtom.id) ctx
      (spqrDisplaySpec vt deps.wsStackNeed (refPtr.toNat + 8 ≤ 2 ^ 64 ∧ valPtr.toNat + 1 ≤ 2 ^ 64)
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) [serializeErrFmtBytes sub] refPtr fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded serErrRefFmtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro257 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro258 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hven20 := hpl.ven_ser_20; have hven30 := hpl.ven_ser_30
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrDisplaySpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfmtAl, hfmt24, href8, hval1⟩ => ?_; subst hx0 hx1; sym_steps; sym_branch hne
  · have hsub_ne : sub ≠ 1#8 := by intro heq; subst heq; simp at hne
    ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom hro257 (by simp [serializeErrFmtBytes, hsub_ne])
  · have hsub_eq : sub = 1#8 := by
      have ht := congrArg BitVec.toNat (show BitVec.setWidth 32 sub = 1#32 by simpa using hne)
      have := sub.isLt; apply BitVec.eq_of_toNat_eq; simp at ht ⊢; omega
    ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom hro258 (by simp [serializeErrFmtBytes, hsub_eq])

theorem poly_error_ref_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : SpqrErrorFmtPlacement pl) (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr polyErrRefFmtAtom.id) ctx
      (spqrDisplaySpec vt deps.wsStackNeed (refPtr.toNat + 8 ≤ 2 ^ 64 ∧ valPtr.toNat + 1 ≤ 2 ^ 64)
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) [polyErrFmtBytes sub] refPtr fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded polyErrRefFmtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro280 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro281 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro282 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hven24 := hpl.ven_poly_24; have hven34 := hpl.ven_poly_34; have hven44 := hpl.ven_poly_44
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrDisplaySpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfmtAl, hfmt24, href8, hval1⟩ => ?_; subst hx0 hx1; sym_steps; sym_branch h0
  · have hsub0 : sub = 0#8 := by
      have ht := congrArg BitVec.toNat (show BitVec.setWidth 64 sub = 0#64 by simpa using h0)
      have := sub.isLt; apply BitVec.eq_of_toNat_eq; simp at ht ⊢; omega
    ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom hro280 (by simp [polyErrFmtBytes, hsub0])
  · have hsub_ne0 : sub ≠ 0#8 := by intro heq; subst heq; simp at h0
    sym_steps; sym_branch h1
    · have hsub_ne1 : sub ≠ 1#8 := by intro heq; subst heq; simp at h1
      ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom hro282 (by simp [polyErrFmtBytes, hsub_ne0, hsub_ne1])
    · have hsub1 : sub = 1#8 := by
        have ht := congrArg BitVec.toNat (show BitVec.setWidth 32 sub = 1#32 by simpa using h1)
        have := sub.isLt; apply BitVec.eq_of_toNat_eq; simp at ht ⊢; omega
      ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom hro281 (by simp [polyErrFmtBytes, hsub1])

private theorem enc_br1_true (sub : BitVec 8) :
    ((if decide (BitVec.truncate 32 2#64 < BitVec.zeroExtend 32 sub) = true then BitVec.zeroExtend 64 sub - 2#64 else 0#64) == 0#64) = true → sub.toNat ≤ 2 := by revert sub; decide
private theorem enc_br1_false (sub : BitVec 8) :
    ((if decide (BitVec.truncate 32 2#64 < BitVec.zeroExtend 32 sub) = true then BitVec.zeroExtend 64 sub - 2#64 else 0#64) == 0#64) = false → ¬ sub.toNat ≤ 2 := by revert sub; decide
private theorem enc_br2_true (sub : BitVec 8) :
    ((if decide (BitVec.truncate 32 2#64 < BitVec.zeroExtend 32 sub) = true then BitVec.zeroExtend 64 sub - 2#64 else 0#64) != 1#64) = true → sub ≠ 3#8 := by revert sub; decide
private theorem enc_br2_false (sub : BitVec 8) :
    ((if decide (BitVec.truncate 32 2#64 < BitVec.zeroExtend 32 sub) = true then BitVec.zeroExtend 64 sub - 2#64 else 0#64) != 1#64) = false → sub = 3#8 := by revert sub; decide

theorem encoding_error_ref_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : SpqrErrorFmtPlacement pl) (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encErrRefFmtAtom.id) ctx
      (spqrDisplaySpec vt (160 + Nat.max deps.wsStackNeed vt.stackNeed) (refPtr.toNat + 8 ≤ 2 ^ 64 ∧ valPtr.toNat + 1 ≤ 2 ^ 64)
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) (encodingErrFmtChunks sub) refPtr fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded encErrRefFmtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro255 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro256 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hroa31 : ctx ⊢ RODataAtomLoaded str1_1_offa31Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hven34 := hpl.ven_enc_34; have hven68 := hpl.ven_enc_68; have hven8c := hpl.ven_enc_8c
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrDisplaySpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfmtAl, hfmt24, href8, hval1⟩ => ?_; subst hx0 hx1; sym_steps; sym_branch hle2
  · have hsub_le2 : sub.toNat ≤ 2 := enc_br1_true sub hle2
    sym_stack_alloc 48; have hsp48 : 48 ≤ rb.sp.toNat := by assumption
    with_ro ctx hcode hroa31 hsub hcode' hroBd; sym_steps
    have htpl : str1_1_offa31Atom.bytes = fmtTemplate1Bytes litPolyErrPrefix := by decide
    rw [htpl] at hsub hcode' hroBd ⊢
    have harg_al : (rb.sp - 48#64 + 16#64).toNat % 8 = 0 := stack_off_align8 hsp hsp48
    have harg_bd : (rb.sp - 48#64 + 16#64).toNat + 16 ≤ 2 ^ 64 := stack_off_bound hsp48
    have href_bd : (rb.sp - 48#64 + 8#64).toNat + 8 ≤ 2 ^ 64 := stack_off_bound hsp48
    have ⟨hlit1, hlit2⟩ : 1 ≤ litPolyErrPrefix.length ∧ litPolyErrPrefix.length < 128 := by decide
    have hfw := deps.fmt_write1_ok hsub deps.wsStackNeed
      (ptsToU64 (rb.sp - 48#64 + 8#64) .full valPtr ∗ ptsToU8 valPtr vdq sub)
      litPolyErrPrefix [polyErrFmtBytes sub] dataPtr (pl.atomAddr str1_1_offa31Atom.id) .discarded
      (rb.sp - 48#64 + 16#64) (rb.sp - 48#64 + 8#64) (pl.atomAddr polyErrRefFmtAtom.id) .full s
      (fun fmtPtr0 s0 => AbiCallOk.mono_ctx hsub (spqrDisplaySpec_weaken_pure ⟨href_bd, hval1⟩
        (poly_error_ref_fmt_atom_ok vt deps (rb.sp - 48#64 + 8#64) valPtr .full vdq sub fmtPtr0 dataPtr .full defaultFmtFlags 0#16 s0 hpl hctx)))
    sym_call hfw; sym_steps; sym_stack_free; sym_ret
    rw [show encodingErrFmtChunks sub = [litPolyErrPrefix, polyErrFmtBytes sub] by simp [encodingErrFmtChunks, hsub_le2]]; sep_frame
  · have hnle2 : ¬ sub.toNat ≤ 2 := enc_br1_false sub hle2
    sym_steps; sym_branch hne3
    · have hsub_ne3 : sub ≠ 3#8 := enc_br2_true sub hne3
      rw [show encodingErrFmtChunks sub = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes] by simp [encodingErrFmtChunks, hnle2, hsub_ne3]]
      ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom hro256 rfl
    · have hsub3 : sub = 3#8 := enc_br2_false sub hne3
      rw [show encodingErrFmtChunks sub = [lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes] by simp [encodingErrFmtChunks, hsub3]]
      ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom hro255 rfl

/-! ## 4. Exported `<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) -/

private theorem list_split_extract {bs mid : List (BitVec 8)} {lo len : Nat} (hext : bs.extract lo (lo + len) = mid) :
    bs = bs.take lo ++ (mid ++ bs.drop (lo + len)) := by
  have hd : List.take len (List.drop lo bs) = mid := by rw [← hext, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  conv_lhs => rw [← List.take_append_drop lo bs, ← List.take_append_drop len (bs.drop lo)]
  rw [hd, List.drop_drop]
private theorem ptsTo_split_extract {ptr : BitVec 64} {dq : Dfrac} {bs mid : List (BitVec 8)}
    (lo len : Nat) (hlen : bs.length = 24) (hlo : lo + len ≤ 24) (hext : bs.extract lo (lo + len) = mid) (hmid : mid.length = len) :
    ptsTo ptr dq bs = (ptsTo ptr dq (bs.take lo) ∗ (ptsTo (ptr + BitVec.ofNat 64 lo) dq mid ∗ ptsTo (ptr + BitVec.ofNat 64 (lo + len)) dq (bs.drop (lo + len)))) := by
  have htl : (bs.take lo).length = lo := by simp [hlen]; omega
  have hdl : (bs.drop (lo + len)).length = 24 - (lo + len) := by simp [hlen]
  conv_lhs => rw [list_split_extract hext]
  rw [ptsTo_append (by rw [htl, List.length_append, hmid, hdl]; omega), htl, ptsTo_append (by rw [hmid, hdl]; omega), BitVec.add_assoc, hmid]
  have ha : BitVec.ofNat 64 lo + BitVec.ofNat 64 len = BitVec.ofNat 64 (lo + len) := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha]
private theorem extract1_of_getElem1 {bs : List (BitVec 8)} {sub : BitVec 8} (hlen : bs.length = 24) (h1 : bs[1]? = some sub) : bs.extract 1 2 = [sub] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, tl⟩⟩ <;> simp at hlen h1; subst h1; rfl
private theorem extract2_concat {bs m1 m2 : List (BitVec 8)} (lo l1 l2 : Nat) (he1 : bs.extract lo (lo + l1) = m1) (he2 : bs.extract (lo + l1) (lo + l1 + l2) = m2) :
    bs.extract lo (lo + l1 + l2) = m1 ++ m2 := by
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left] at he1 he2
  rw [List.extract_eq_take_drop, show lo + l1 + l2 - lo = l1 + l2 by omega, List.take_add, he1, List.drop_drop, he2]
private theorem ptsTo_pair32 (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 32) :
    ptsTo (ptr + 4#64) dq (leBytes32 a ++ leBytes32 b) = (ptsToU32 (ptr + 4#64) dq a ∗ ptsToU32 (ptr + 8#64) dq b) := by
  have hp := ptsTo_append (addr := ptr + 4#64) (dq := dq) (bs1 := leBytes32 a) (bs2 := leBytes32 b) (by simp)
  have ha : ptr + 4#64 + BitVec.ofNat 64 4 = ptr + 8#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [ptsToU32]; simpa [ha] using hp
private theorem ptsTo_pair64 (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo (ptr + 8#64) dq (leBytes64 a ++ leBytes64 b) = (ptsToU64 (ptr + 8#64) dq a ∗ ptsToU64 (ptr + 16#64) dq b) := by
  have hp := ptsTo_append (addr := ptr + 8#64) (dq := dq) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  have ha : ptr + 8#64 + BitVec.ofNat 64 8 = ptr + 16#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [ptsToU64]; simpa [ha] using hp
private theorem reassoc_args2_stack (spBase v0 fn : BitVec 64) :
    (ptsTo (spBase + 8#64) .full (leBytes64 v0 ++ leBytes64 (spBase + 8#64)) ∗
      (ptsTo (spBase + 24#64) .full (leBytes64 fn ++ leBytes64 (spBase + 48#64)) ∗ ptsTo (spBase + 40#64) .full (leBytes64 fn))) =
    (ptsToU64 (spBase + 8#64) .full v0 ∗ ptsTo (spBase + 16#64) .full
      (leBytes64 (spBase + 8#64) ++ leBytes64 fn ++ (leBytes64 (spBase + 48#64) ++ leBytes64 fn))) := by
  have h1 := ptsTo_append (addr := spBase + 8#64) (dq := .full) (bs1 := leBytes64 v0) (bs2 := leBytes64 (spBase + 8#64)) (by simp)
  have h2 := ptsTo_append (addr := spBase + 24#64) (dq := .full) (bs1 := leBytes64 fn ++ leBytes64 (spBase + 48#64)) (bs2 := leBytes64 fn) (by simp)
  have h3 := ptsTo_append (addr := spBase + 16#64) (dq := .full) (bs1 := leBytes64 (spBase + 8#64))
    (bs2 := (leBytes64 fn ++ leBytes64 (spBase + 48#64)) ++ leBytes64 fn) (by simp)
  simp only [length_leBytes64, List.length_append] at h1 h2 h3
  have ha1 : spBase + 8#64 + BitVec.ofNat 64 8 = spBase + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : spBase + 24#64 + BitVec.ofNat 64 (8 + 8) = spBase + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : spBase + 16#64 + BitVec.ofNat 64 8 = spBase + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3; rw [h1, ← h2, sepConj_assoc, ← h3, List.append_assoc, List.append_assoc]; rfl
private theorem mk_non_param_err_own {selfPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {err : Error}
    (hself24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hm : SpqrErrorBytesMatch bs err)
    (hnp : match err with | .invalidParams _ => False | _ => True) :
    ptsTo selfPtr dq bs ⊢ SpqrErrorOwn selfPtr dq err := by
  cases err <;> try exact False.elim hnp
  all_goals dsimp only [SpqrErrorOwn]; simp only [sepConj_emp]; refine Entails.trans ?_ (sepExists_intro _ bs); exact pure_sepConj_intro_left (And.intro hself24 hm) (Entails.refl _)
private theorem close_err_ws_post {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr : BitVec 64) (s : σ)
    {selfPtr : BitVec 64} {dq : Dfrac} {err : Error} {bs roBytes : List (BitVec 8)} {w0 : BitVec 32}
    (herr : ptsTo selfPtr dq bs ⊢ SpqrErrorOwn selfPtr dq err) (hcs : SpqrErrorFmtChunks err [roBytes]) :
    (ptsTo selfPtr dq bs ∗
      (∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜vt.onWrite s roBytes s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed)) ⊢
    (SpqrErrorOwn selfPtr dq err ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ cs : List (List (BitVec 8)),
        ⌜SpqrErrorFmtChunks err cs ∧ FmtWriteChunksRel vt.onWrite cs s s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed) := by
  refine sepConj_mono herr (sepExists_mono fun failed => sepExists_mono fun s' => pure_sepConj_elim_left fun ⟨hw, hr⟩ => ?_)
  have hp : SpqrErrorFmtChunks err [roBytes] ∧ FmtWriteChunksRel vt.onWrite [roBytes] s s' failed ∧ w0 = (if failed then 1#32 else 0#32) :=
    ⟨hcs, fmtWriteChunksRel_of_single hw, hr⟩
  exact Entails.trans (pure_sepConj_intro_left hp (Entails.refl _))
    (sepExists_intro (fun cs0 => ⌜SpqrErrorFmtChunks err cs0 ∧ FmtWriteChunksRel vt.onWrite cs0 s s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed) [roBytes])
private theorem close_err_fmt_post {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr : BitVec 64) (s : σ)
    {ownPre : SepProp} {selfPtr : BitVec 64} {dq : Dfrac} {err : Error} {cs : List (List (BitVec 8))} {w0 : BitVec 32}
    (herr : ownPre ⊢ SpqrErrorOwn selfPtr dq err) (hcs : SpqrErrorFmtChunks err cs) :
    (ownPre ∗
      (∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜FmtWriteChunksRel vt.onWrite cs s s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed)) ⊢
    |==> (SpqrErrorOwn selfPtr dq err ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ cs0 : List (List (BitVec 8)),
        ⌜SpqrErrorFmtChunks err cs0 ∧ FmtWriteChunksRel vt.onWrite cs0 s s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed) := by
  refine Entails.trans (sepConj_mono herr ?_) (bupd_intro _)
  refine sepExists_mono fun failed => sepExists_mono fun s' => pure_sepConj_elim_left fun ⟨hw, hr⟩ => ?_
  have hp : SpqrErrorFmtChunks err cs ∧ FmtWriteChunksRel vt.onWrite cs s s' failed ∧ w0 = (if failed then 1#32 else 0#32) := ⟨hcs, hw, hr⟩
  exact Entails.trans (pure_sepConj_intro_left hp (Entails.refl _))
    (sepExists_intro (fun cs0 => ⌜SpqrErrorFmtChunks err cs0 ∧ FmtWriteChunksRel vt.onWrite cs0 s s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed) cs)
private theorem err_stk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    {vt : FmtWriteVtable onExit ctx σ} (deps : SpqrFmtDeps onExit pl ctx vt) (argStack : Nat)
    (h : argStack = deps.u32StackNeed ∨ argStack = deps.wsStackNeed ∨ argStack = 80 + Nat.max 160 vt.stackNeed ∨ argStack = 160 + Nat.max deps.wsStackNeed vt.stackNeed) :
    112 + Nat.max argStack vt.stackNeed ≤ spqrErrorStackNeed deps - 80 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp only [spqrErrorStackNeed, Nat.max_def]
  · split <;> omega
  · split <;> omega
  · by_cases h1 : 160 ≤ vt.stackNeed <;> simp only [h1, ↓reduceIte] <;> split <;> omega
  · by_cases h1 : deps.wsStackNeed ≤ vt.stackNeed <;> simp only [h1, ↓reduceIte] <;> split <;> omega
set_option hygiene false in
local macro "err_ws_arm" armOff:term:max roAtom:ident venProj:ident : tactic =>
  `(tactic| {
    dsimp only [spqrErrorTag] at hbs_cons; (conv => arg 3; dsimp only; rw [emp_sepConj])
    have hro : ctx ⊢ RODataAtomLoaded $roAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hven := hpl.$venProj
    with_ro ctx hcode hjt hsub0 hcode0 hjtBd; rw [hbs_cons]; sym_steps 10; rw [← hbs_cons]
    refine reaches_congr_pc (pc' := pl.atomAddr spqrErrorFmtAtom.id + $armOff) (by try rw [BitVec.add_assoc]; rfl) ?_
    with_ro ctx hcode hro hsub hcode' hroBd; sym_steps; sym_stack_free
    have hsubF : (ctx ∗ ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes ∗ ptsTo (pl.atomAddr (ObjDataAtom.id $roAtom)) .discarded (ObjDataAtom.bytes $roAtom)) ⊢ ctx := sepConj_elim_left _ _
    have hcodeF := Entails.trans hsubF hcode; have hws := AbiCallOk.mono_ctx hsubF (deps.write_str_ok rb.x1 dataPtr fdq flags prec (pl.atomAddr (ObjDataAtom.id $roAtom)) .discarded (ObjDataAtom.bytes $roAtom) s)
    sym_call hws; refine Entails.trans ?_ (close_err_ws_post vt dataPtr s (mk_non_param_err_own hself24 hm trivial) rfl); sep_cancel })
set_option hygiene false in
local macro "err_fmt1_arm" armOff:term:max strAtom:ident lit0:ident venProj:ident
    hspBs:term:max argStack:term:max argResFn:term:max argChunks:term:max cbAtom:ident cbOkFn:term:max hcsTerm:term:max : tactic =>
  `(tactic| {
    dsimp only [spqrErrorTag] at hbs_cons; (conv => arg 3; dsimp only; rw [emp_sepConj])
    have hro : ctx ⊢ RODataAtomLoaded $strAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have hven := hpl.$venProj; have hsp_bs : ptsTo rb.x0 dq bs = _ := $hspBs
    have hstk : 112 + Nat.max $argStack vt.stackNeed ≤ spqrErrorStackNeed deps - 80 := err_stk_ok deps $argStack (by simp)
    have ⟨hlit1, hlit2⟩ : 1 ≤ List.length $lit0 ∧ List.length $lit0 < 128 := by decide
    with_ro ctx hcode hjt hsub0 hcode0 hjtBd; rw [hbs_cons]; sym_steps 10; rw [← hbs_cons]
    refine reaches_congr_pc (pc' := pl.atomAddr spqrErrorFmtAtom.id + $armOff) (by try rw [BitVec.add_assoc]; rfl) ?_
    with_ro ctx hcode hro hsub hcode' hroBd; sym_steps; rw [x29_sub16_eq, hsp_bs]
    have htpl : ObjDataAtom.bytes $strAtom = fmtTemplate1Bytes $lit0 := (by decide); rw [htpl] at hsub hcode' hroBd ⊢
    have hsubF : (ctx ∗ ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes ∗ ptsTo (pl.atomAddr (ObjDataAtom.id $strAtom)) .discarded (fmtTemplate1Bytes $lit0)) ⊢ ctx := sepConj_elim_left _ _
    have hcodeF := Entails.trans hsubF hcode; have hfw := deps.fmt_write1_ok hsubF $argStack $argResFn $lit0 $argChunks dataPtr (pl.atomAddr (ObjDataAtom.id $strAtom)) .discarded
      (rb.sp - 80#64 + 16#64) (rb.sp - 80#64 + 48#64) (pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $cbAtom)) .full s (fun fmtPtr0 s0 => AbiCallOk.mono_ctx hsubF ($cbOkFn fmtPtr0 s0))
    sym_call hfw; sep_rw [Entails.of_eq hsp_bs.symm]; sym_steps; sym_stack_free; sym_ret
    refine Entails.trans ?_ (close_err_fmt_post vt dataPtr s (mk_non_param_err_own hself24 hm trivial) $hcsTerm); sep_cancel })
set_option hygiene false in
local macro "err_fmt2_arm" armOff:term:max strAtom:ident lit0:ident lit1:ident lit2:term:max venProj:ident
    hspBs:term:max hpairTerm:term:max off0:term:max argStack:term:max argRes0:term:max argRes1:term:max
    chunks0:term:max chunks1:term:max cbAtom:ident cbOk0:term:max cbOk1:term:max : tactic =>
  `(tactic| {
    dsimp only [spqrErrorTag] at hbs_cons; (conv => arg 3; dsimp only; rw [emp_sepConj])
    have hro : ctx ⊢ RODataAtomLoaded $strAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have hven := hpl.$venProj; have hsp_bs : ptsTo rb.x0 dq bs = _ := $hspBs; have hpair := $hpairTerm
    have hstk : 112 + Nat.max (Nat.max $argStack $argStack) vt.stackNeed ≤ spqrErrorStackNeed deps - 80 := by
      rw [show Nat.max $argStack $argStack = $argStack by simp [Nat.max_def]]; exact err_stk_ok deps $argStack (by simp)
    have ⟨hlit0a, hlit0b⟩ : 1 ≤ List.length $lit0 ∧ List.length $lit0 < 128 := by decide
    have ⟨hlit1a, hlit1b⟩ : 1 ≤ List.length $lit1 ∧ List.length $lit1 < 128 := (by decide); have hlit2b : List.length $lit2 < 128 := by decide
    with_ro ctx hcode hjt hsub0 hcode0 hjtBd; rw [hbs_cons]; sym_steps 10; rw [← hbs_cons]
    refine reaches_congr_pc (pc' := pl.atomAddr spqrErrorFmtAtom.id + $armOff) (by try rw [BitVec.add_assoc]; rfl) ?_
    with_ro ctx hcode hro hsub hcode' hroBd; sym_steps; rw [x29_sub16_eq, hsp_bs, hpair]
    sep_rw [Entails.of_eq (reassoc_args2_stack (rb.sp - 80#64) (rb.x0 + $off0) (pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $cbAtom)))]
    have htpl : ObjDataAtom.bytes $strAtom = fmtTemplate2Bytes $lit0 $lit1 $lit2 := (by decide); rw [htpl] at hsub hcode' hroBd ⊢
    have hsubF : (ctx ∗ ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes ∗ ptsTo (pl.atomAddr (ObjDataAtom.id $strAtom)) .discarded (fmtTemplate2Bytes $lit0 $lit1 $lit2)) ⊢ ctx := sepConj_elim_left _ _
    have hcodeF := Entails.trans hsubF hcode; have hfw := deps.fmt_write2_ok hsubF $argStack $argStack $argRes0 $argRes1 $lit0 $lit1 $lit2 $chunks0 $chunks1 dataPtr (pl.atomAddr (ObjDataAtom.id $strAtom)) .discarded
      (rb.sp - 80#64 + 16#64) (rb.sp - 80#64 + 8#64) (pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $cbAtom)) (rb.sp - 80#64 + 48#64) (pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $cbAtom)) .full s
      (fun fmtPtr0 s0 => AbiCallOk.mono_ctx hsubF ($cbOk0 fmtPtr0 s0)) (fun fmtPtr1 s1 => AbiCallOk.mono_ctx hsubF ($cbOk1 fmtPtr1 s1))
    sym_call hfw; sym_steps; sym_stack_free; sym_ret
    refine Entails.trans ?_ (close_err_fmt_post vt dataPtr s (mk_non_param_err_own hself24 hm trivial) rfl); simp only [List.cons_append, List.nil_append]; rw [hsp_bs, hpair]; sep_cancel })
private def errorFmtBucket : Error → UInt8
  | .stateDecode | .notImplemented | .msgDecode | .macVerifyFailed | .versionMismatch | .minimumVersion | .erroneousDataReceived | .chainNotAvailable => 0
  | .keyTrimmed _ | .keyAlreadyRequested _ | .epochOutOfRange _ | .encodingDecoding | .serialization => 1
  | .keyJump _ _ | .sendKeyEpochDecreased _ _ | .invalidParams _ => 2

set_option maxHeartbeats 400000 in
private theorem spqr_error_fmt_0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (deps : SpqrFmtDeps onExit pl ctx vt) (selfPtr : BitVec 64) (dq : Dfrac) (err : Error)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : SpqrErrorFmtPlacement pl) (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hb : errorFmtBucket err = 0) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (spqrErrorFmtSpec vt deps selfPtr dq err fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hstk_ws : deps.wsStackNeed ≤ spqrErrorStackNeed deps := (by dsimp only [spqrErrorStackNeed]; omega); have hstk_80 : 80 ≤ spqrErrorStackNeed deps := (by dsimp only [spqrErrorStackNeed]; omega)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrErrorFmtSpec]; conv => arg 3; dsimp only [SpqrErrorOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hselfAl, hfmtAl, hfmt24⟩ => ?_; subst hx0 hx1
  refine reaches_pull_exists_4 fun bs => ?_; rw [sepConj_assoc]; refine reaches_pull_pure_4 fun ⟨hself24, hm⟩ => ?_
  have hlen24 : bs.length = 24 := hm.1; have htag0 : bs[0]? = some (spqrErrorTag err) := hm.2.1
  have hbs_cons : bs = spqrErrorTag err :: bs.drop 1 := by rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
  sym_stack_alloc 80
  cases err with
  | stateDecode => err_ws_arm 0x28#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom ven_err_44
  | notImplemented => err_ws_arm 0x1d8#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom ven_err_1f4
  | msgDecode => err_ws_arm 0x158#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom ven_err_174
  | macVerifyFailed => err_ws_arm 0x198#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom ven_err_1b4
  | versionMismatch => err_ws_arm 0x1b8#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom ven_err_1d4
  | minimumVersion => err_ws_arm 0x2e8#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom ven_err_304
  | erroneousDataReceived => err_ws_arm 0xf0#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom ven_err_10c
  | chainNotAvailable => err_ws_arm 0x178#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom ven_err_194
  | _ => cases hb

set_option maxHeartbeats 400000 in
private theorem spqr_error_fmt_1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (deps : SpqrFmtDeps onExit pl ctx vt) (selfPtr : BitVec 64) (dq : Dfrac) (err : Error)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : SpqrErrorFmtPlacement pl) (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hb : errorFmtBucket err = 1) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (spqrErrorFmtSpec vt deps selfPtr dq err fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u32 : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hcode_u64 : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hstk_80 : 80 ≤ spqrErrorStackNeed deps := (by dsimp only [spqrErrorStackNeed]; omega)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrErrorFmtSpec]; conv => arg 3; dsimp only [SpqrErrorOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hselfAl, hfmtAl, hfmt24⟩ => ?_; subst hx0 hx1
  refine reaches_pull_exists_4 fun bs => ?_; rw [sepConj_assoc]; refine reaches_pull_pure_4 fun ⟨hself24, hm⟩ => ?_
  have hlen24 : bs.length = 24 := hm.1; have htag0 : bs[0]? = some (spqrErrorTag err) := hm.2.1
  have hbs_cons : bs = spqrErrorTag err :: bs.drop 1 := by rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
  sym_stack_alloc 80; have hsp80 : 80 ≤ rb.sp.toNat := by assumption
  have harg_al : (rb.sp - 80#64 + 16#64).toNat % 8 = 0 := stack_off_align8 hsp hsp80; have harg16_bd : (rb.sp - 80#64 + 16#64).toNat + 16 ≤ 2 ^ 64 := stack_off_bound hsp80; have href48_bd : (rb.sp - 80#64 + 48#64).toNat + 8 ≤ 2 ^ 64 := stack_off_bound hsp80
  have hal4_4 : (rb.x0 + 4#64).toNat % 4 = 0 := self_off_align4 hselfAl hself24; have hal8_8 : (rb.x0 + 8#64).toNat % 8 = 0 := self_off_align8 hselfAl hself24; have hbd1 : (rb.x0 + 1#64).toNat + 1 ≤ 2 ^ 64 := self_off_bound hself24
  cases err with
  | keyTrimmed atIdx => err_fmt1_arm 0x2b0#64 str1_1_offb51Atom litKeyTrimmed ven_err_2d8 (ptsTo_split_extract 4 4 hlen24 (by decide) hm.2.2 rfl) deps.u32StackNeed
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 4#64) ∗ ptsToU32 (rb.x0 + 4#64) dq atIdx) [formatDecimalNat atIdx.toNat] displayRefU32Atom
      (fun f0 s0 => spqrDisplaySpec_weaken_pure ⟨href48_bd, hal4_4, by decide, by decide⟩ (display_ref_u32_atom_ok vt deps (rb.sp - 80#64 + 48#64) (rb.x0 + 4#64) .full dq atIdx f0 dataPtr .full defaultFmtFlags 0#16 s0 hcode_u32 hpl.ven_ref_u32)) rfl
  | keyAlreadyRequested atIdx => err_fmt1_arm 0x80#64 str1_1_offb61Atom litKeyReq ven_err_a8 (ptsTo_split_extract 4 4 hlen24 (by decide) hm.2.2 rfl) deps.u32StackNeed
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 4#64) ∗ ptsToU32 (rb.x0 + 4#64) dq atIdx) [formatDecimalNat atIdx.toNat] displayRefU32Atom
      (fun f0 s0 => spqrDisplaySpec_weaken_pure ⟨href48_bd, hal4_4, by decide, by decide⟩ (display_ref_u32_atom_ok vt deps (rb.sp - 80#64 + 48#64) (rb.x0 + 4#64) .full dq atIdx f0 dataPtr .full defaultFmtFlags 0#16 s0 hcode_u32 hpl.ven_ref_u32)) rfl
  | epochOutOfRange ep => err_fmt1_arm 0xb8#64 str1_1_offafdAtom litEpochRange ven_err_e0 (ptsTo_split_extract 8 8 hlen24 (by decide) hm.2.2 rfl) (80 + Nat.max 160 vt.stackNeed)
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 8#64) ∗ ptsToU64 (rb.x0 + 8#64) dq ep) [formatDecimalNat ep.toNat] displayRefU64Atom
      (fun f0 s0 => spqrDisplaySpec_weaken_pure ⟨href48_bd, hal8_8, by decide, by decide⟩ (display_ref_u64_atom_ok vt deps (rb.sp - 80#64 + 48#64) (rb.x0 + 8#64) .full dq ep f0 dataPtr .full defaultFmtFlags 0#16 s0 hcode_u64 hpl.ven_ref_u64)) rfl
  | encodingDecoding => rcases hm.2.2 with ⟨sub, hsub_le, hsub_at1⟩; err_fmt1_arm 0x1f8#64 str1_1_offb1aAtom litEncErr ven_err_220 (ptsTo_split_extract 1 1 hlen24 (by decide) (extract1_of_getElem1 hlen24 hsub_at1) rfl) (160 + Nat.max deps.wsStackNeed vt.stackNeed)
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 1#64) ∗ ptsToU8 (rb.x0 + 1#64) dq sub) (encodingErrFmtChunks sub) encErrRefFmtAtom
      (fun f0 s0 => spqrDisplaySpec_weaken_pure ⟨href48_bd, hbd1⟩ (encoding_error_ref_fmt_atom_ok vt deps (rb.sp - 80#64 + 48#64) (rb.x0 + 1#64) .full dq sub f0 dataPtr .full defaultFmtFlags 0#16 s0 hpl hctx)) (⟨sub, hsub_le, rfl⟩)
  | serialization => rcases hm.2.2 with ⟨sub, hsub_le, hsub_at1⟩; err_fmt1_arm 0x278#64 str1_1_offb2dAtom litSerErr ven_err_2a0 (ptsTo_split_extract 1 1 hlen24 (by decide) (extract1_of_getElem1 hlen24 hsub_at1) rfl) deps.wsStackNeed
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 1#64) ∗ ptsToU8 (rb.x0 + 1#64) dq sub) [serializeErrFmtBytes sub] serErrRefFmtAtom
      (fun f0 s0 => spqrDisplaySpec_weaken_pure ⟨href48_bd, hbd1⟩ (serialize_error_ref_fmt_atom_ok vt deps (rb.sp - 80#64 + 48#64) (rb.x0 + 1#64) .full dq sub f0 dataPtr .full defaultFmtFlags 0#16 s0 hpl hctx)) (⟨sub, hsub_le, rfl⟩)
  | _ => cases hb

set_option maxHeartbeats 400000 in
private theorem spqr_error_fmt_2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (deps : SpqrFmtDeps onExit pl ctx vt) (selfPtr : BitVec 64) (dq : Dfrac) (err : Error)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : SpqrErrorFmtPlacement pl) (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hb : errorFmtBucket err = 2) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (spqrErrorFmtSpec vt deps selfPtr dq err fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u32 : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hcode_u64 : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_str : ctx ⊢ CodeAtomLoaded displayRefStrAtom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hstk_80 : 80 ≤ spqrErrorStackNeed deps := (by dsimp only [spqrErrorStackNeed]; omega)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrErrorFmtSpec]; conv => arg 3; dsimp only [SpqrErrorOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hselfAl, hfmtAl, hfmt24⟩ => ?_; subst hx0 hx1
  refine reaches_pull_exists_4 fun bs => ?_; rw [sepConj_assoc]; refine reaches_pull_pure_4 fun ⟨hself24, hm⟩ => ?_
  have hlen24 : bs.length = 24 := hm.1; have htag0 : bs[0]? = some (spqrErrorTag err) := hm.2.1
  have hbs_cons : bs = spqrErrorTag err :: bs.drop 1 := by rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
  sym_stack_alloc 80; have hsp80 : 80 ≤ rb.sp.toNat := by assumption
  have harg_al : (rb.sp - 80#64 + 16#64).toNat % 8 = 0 := stack_off_align8 hsp hsp80; have harg16_bd : (rb.sp - 80#64 + 16#64).toNat + 16 ≤ 2 ^ 64 := stack_off_bound hsp80; have harg32_bd : (rb.sp - 80#64 + 16#64).toNat + 32 ≤ 2 ^ 64 := stack_off_bound hsp80
  have href48_bd : (rb.sp - 80#64 + 48#64).toNat + 8 ≤ 2 ^ 64 := stack_off_bound hsp80; have href08_bd : (rb.sp - 80#64 + 8#64).toNat + 8 ≤ 2 ^ 64 := stack_off_bound hsp80
  have hal4_4 : (rb.x0 + 4#64).toNat % 4 = 0 := self_off_align4 hselfAl hself24; have hal8_4 : (rb.x0 + 8#64).toNat % 4 = 0 := self_off_align4 hselfAl hself24
  have hal8_8 : (rb.x0 + 8#64).toNat % 8 = 0 := self_off_align8 hselfAl hself24; have hal16_8 : (rb.x0 + 16#64).toNat % 8 = 0 := self_off_align8 hselfAl hself24
  cases err with
  | keyJump ctr atIdx => err_fmt2_arm 0x110#64 str1_1_offb3fAtom litKeyJump0 litKeyJump1 ([] : List (BitVec 8)) ven_err_148
      (ptsTo_split_extract 4 8 hlen24 (by decide) (extract2_concat 4 4 4 hm.2.2.1 hm.2.2.2) rfl) (ptsTo_pair32 rb.x0 dq ctr atIdx) 4#64 deps.u32StackNeed
      (ptsToU64 (rb.sp - 80#64 + 8#64) .full (rb.x0 + 4#64) ∗ ptsToU32 (rb.x0 + 4#64) dq ctr) (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 8#64) ∗ ptsToU32 (rb.x0 + 8#64) dq atIdx)
      [formatDecimalNat ctr.toNat] [formatDecimalNat atIdx.toNat] displayRefU32Atom
      (fun f0 s0 => spqrDisplaySpec_weaken_pure ⟨href08_bd, hal4_4, by decide, by decide⟩ (display_ref_u32_atom_ok vt deps (rb.sp - 80#64 + 8#64) (rb.x0 + 4#64) .full dq ctr f0 dataPtr .full defaultFmtFlags 0#16 s0 hcode_u32 hpl.ven_ref_u32))
      (fun f1 s1 => spqrDisplaySpec_weaken_pure ⟨href48_bd, hal8_4, by decide, by decide⟩ (display_ref_u32_atom_ok vt deps (rb.sp - 80#64 + 48#64) (rb.x0 + 8#64) .full dq atIdx f1 dataPtr .full defaultFmtFlags 0#16 s1 hcode_u32 hpl.ven_ref_u32))
  | sendKeyEpochDecreased sendEp ep => err_fmt2_arm 0x230#64 str1_1_offb7bAtom litSendDec0 litSendDec1 ([0x29#8] : List (BitVec 8)) ven_err_268
      (ptsTo_split_extract 8 16 hlen24 (by decide) (extract2_concat 8 8 8 hm.2.2.1 hm.2.2.2) rfl) (ptsTo_pair64 rb.x0 dq sendEp ep) 8#64 (80 + Nat.max 160 vt.stackNeed)
      (ptsToU64 (rb.sp - 80#64 + 8#64) .full (rb.x0 + 8#64) ∗ ptsToU64 (rb.x0 + 8#64) dq sendEp) (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 16#64) ∗ ptsToU64 (rb.x0 + 16#64) dq ep)
      [formatDecimalNat sendEp.toNat] [formatDecimalNat ep.toNat] displayRefU64Atom
      (fun f0 s0 => spqrDisplaySpec_weaken_pure ⟨href08_bd, hal8_8, by decide, by decide⟩ (display_ref_u64_atom_ok vt deps (rb.sp - 80#64 + 8#64) (rb.x0 + 8#64) .full dq sendEp f0 dataPtr .full defaultFmtFlags 0#16 s0 hcode_u64 hpl.ven_ref_u64))
      (fun f1 s1 => spqrDisplaySpec_weaken_pure ⟨href48_bd, hal16_8, by decide, by decide⟩ (display_ref_u64_atom_ok vt deps (rb.sp - 80#64 + 48#64) (rb.x0 + 16#64) .full dq ep f1 dataPtr .full defaultFmtFlags 0#16 s1 hcode_u64 hpl.ven_ref_u64))
  | invalidParams msg =>
    let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat; dsimp only [spqrErrorTag] at hbs_cons
    have hro : ctx ⊢ RODataAtomLoaded str1_1_offba0Atom pl := Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel); have hven := hpl.ven_err_70
    have hstk : 112 + Nat.max deps.strStackNeed vt.stackNeed ≤ spqrErrorStackNeed deps - 80 := (by simp only [spqrErrorStackNeed, Nat.max_def]; split <;> omega)
    have ⟨hlit1, hlit2⟩ : 1 ≤ litInvalidParams.length ∧ litInvalidParams.length < 128 := (by decide); have href48_16 : (rb.sp - 80#64 + 48#64).toNat + 16 ≤ 2 ^ 64 := stack_off_bound hsp80
    (conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]); refine Reaches.exists_left fun sPtr => reaches_hoist_ip fun ⟨hs8, hs16, hsBd⟩ => ?_
    have hsp_bs := ptsTo_split_extract (ptr := rb.x0) (dq := dq) 8 16 hlen24 (by decide) (extract2_concat 8 8 8 hs8 hs16) rfl
    with_ro ctx hcode hjt hsub0 hcode0 hjtBd; rw [hbs_cons]; sym_steps 10; rw [← hbs_cons]
    refine reaches_congr_pc (pc' := pl.atomAddr spqrErrorFmtAtom.id + 0x48#64) (by try rw [BitVec.add_assoc]; rfl) ?_
    with_ro ctx hcode hro hsub2 hcode' hroBd; rw [hsp_bs]; sym_steps; rw [x29_sub16_eq]
    have htpl : str1_1_offba0Atom.bytes = fmtTemplate1Bytes litInvalidParams := by decide
    rw [htpl] at hsub2 hcode' hroBd ⊢
    have hsubF : (ctx ∗ ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes ∗ ptsTo sPtr .discarded msgBytes ∗ ptsTo (pl.atomAddr str1_1_offba0Atom.id) .discarded (fmtTemplate1Bytes litInvalidParams)) ⊢ ctx := sepConj_elim_left _ _
    have hcodeF := Entails.trans hsubF hcode
    have hstrF : (ctx ∗ ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes ∗ ptsTo sPtr .discarded msgBytes ∗ ptsTo (pl.atomAddr str1_1_offba0Atom.id) .discarded (fmtTemplate1Bytes litInvalidParams)) ⊢ ptsTo sPtr .discarded msgBytes :=
      Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    have hfw := deps.fmt_write1_ok hsubF deps.strStackNeed
      (ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)))
      litInvalidParams [msgBytes] dataPtr (pl.atomAddr str1_1_offba0Atom.id) .discarded
      (rb.sp - 80#64 + 16#64) (rb.sp - 80#64 + 48#64) (pl.atomAddr displayRefStrAtom.id) .full s
      (fun fmtPtr0 s0 => display_ref_str_ctx_ok vt deps hsubF (rb.sp - 80#64 + 48#64) sPtr msgBytes fmtPtr0 dataPtr s0
        (Entails.trans hsubF hcode_str) hstrF hpl.ven_ref_str href48_16 hsBd)
    dsimp only [msgBytes] at hcodeF hfw
    sym_call hfw; sep_rw [Entails.of_eq hsp_bs.symm]; sym_steps; sym_stack_free; sym_ret
    have herr : (ptsTo sPtr .discarded msgBytes ∗ ptsTo rb.x0 dq bs) ⊢ SpqrErrorOwn rb.x0 dq (.invalidParams msg) := by
      dsimp only [SpqrErrorOwn]; refine Entails.trans ?_ (sepExists_intro _ bs); refine pure_sepConj_intro_left (And.intro hself24 hm) ?_
      refine Entails.trans (by sep_perm : (ptsTo sPtr .discarded msgBytes ∗ ptsTo rb.x0 dq bs) ⊢ (ptsTo rb.x0 dq bs ∗ ptsTo sPtr .discarded msgBytes))
        (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ sPtr)))
      exact pure_sepConj_intro_left ⟨hs8, hs16, hsBd⟩ (Entails.refl _)
    refine Entails.trans ?_ (close_err_fmt_post vt dataPtr s herr rfl); sep_cancel
  | _ => cases hb

/-- Verification of exported `<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) across all 16 `Error` variants. -/
theorem spqr_error_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (deps : SpqrFmtDeps onExit pl ctx vt) (selfPtr : BitVec 64) (dq : Dfrac) (err : Error)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : SpqrErrorFmtPlacement pl) (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrErrorFmtSym) ctx (spqrErrorFmtSpec vt deps selfPtr dq err fmtPtr dataPtr fdq flags prec s) := by
  rw [hpl.sym_err_fmt]; by_cases h0 : errorFmtBucket err = 0
  · exact spqr_error_fmt_0_ok vt deps selfPtr dq err fmtPtr dataPtr fdq flags prec s hpl hctx h0
  · by_cases h1 : errorFmtBucket err = 1
    · exact spqr_error_fmt_1_ok vt deps selfPtr dq err fmtPtr dataPtr fdq flags prec s hpl hctx h1
    · exact spqr_error_fmt_2_ok vt deps selfPtr dq err fmtPtr dataPtr fdq flags prec s hpl hctx (by cases err <;> simp [errorFmtBucket] at h0 h1 ⊢)

end LibsignalBinary.Proofs.Spqr.ErrorFmt
