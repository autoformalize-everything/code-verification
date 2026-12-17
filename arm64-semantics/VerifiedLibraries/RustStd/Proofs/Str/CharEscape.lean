/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.CharEscapePure
public import VerifiedLibraries.RustStd.Proofs.Unicode.SkipSearch
public import VerifiedLibraries.RustStd.Proofs.Str.CharIsAssigned
public import VerifiedLibraries.RustStd.Proofs.Fmt.StrDebug
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Str.CharEscapeV4
import VerifiedLibraries.RustStd.Proofs.Unicode.CnLookupSlow
import VerifiedLibraries.RustStd.Proofs.Unicode.GraphemeLookupSlow
import VerifiedLibraries.RustStd.Proofs.Unicode.DefIgnLookupSlow
import VerifiedLibraries.RustStd.Proofs.Unicode.CfLookupSlow

/-!
# `core::char::methods::<impl char>::escape_debug_ext` ProofLib V4 Shallow Proof

Placement-generic ProofLib V4 Shallow verification of
`core::char::methods::<impl char>::escape_debug_ext`
(`rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom`), exporting:
1. Flag-parametric concrete models `escapeDebugNonAsciiPrintable`, `escapeDebugIsPrintable`,
   `escapeDebugStartPos`, and `escapeDebugSpecBytes` instantiated on the compiled Unicode tables.
2. Exact 14-byte spatial postcondition `EscapeDebugAt` and `CallSpec` `charEscapeDebugExtSpec`.
3. `charEscapeDebugExt_atom_ok_of_callees`, concrete `charEscapeDebugExt_atom_ok`, and
   `@[fn_spec]` `charEscapeDebugExt_sym_ok`.
4. `escapeDebugResultOf` and `charEscapeDebugExt_strDebug_abi_ok` bridging `escape_debug_ext` to
   `StrDebug.EscapeBufMatches` on 16-byte initialized buffers (`flags = 0x10001#32`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.StrV4

/-! ## 1. Concrete Pure Models & Compiled `.rodata` Certificates -/

/-- Non-ASCII printability decision of `escape_debug_ext` on compiled Unicode tables. -/
@[expose] def escapeDebugNonAsciiPrintable (escapeGrapheme : Bool) (c : Nat) : Bool :=
  escapeDebugNonAsciiPrintablePure cnLookupModel graphemeLookupModel defIgnLookupModel
    cfLookupModel escapeGrapheme c

/-- Flag-parametric printability predicate of `escape_debug_ext` on compiled Unicode tables. -/
@[expose] def escapeDebugIsPrintable (escapeSingle escapeDouble escapeGrapheme : Bool)
    (cp : Nat) : Bool :=
  escapeDebugIsPrintablePure escapeDebugNonAsciiPrintable escapeSingle escapeDouble
    escapeGrapheme cp

/-- Exact start index in the 10-byte `EscapeDebugExt` buffer when `c` is escaped. -/
@[expose] def escapeDebugStartPos (c : BitVec 32) : Nat :=
  let cp := c.toNat
  if cp == 0x00 || cp == 0x09 || cp == 0x0A || cp == 0x0D ||
     cp == 0x22 || cp == 0x27 || cp == 0x5C then 0
  else ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat - 2

/-- Complete rendered UTF-8 / ASCII byte sequence for `escape_debug_ext(c, flags)`. -/
@[expose] def escapeDebugSpecBytes (escapeSingle escapeDouble escapeGrapheme : Bool)
    (c : Char) : List (BitVec 8) :=
  escapeDebugSpecBytesPure escapeDebugNonAsciiPrintable escapeSingle escapeDouble
    escapeGrapheme c

theorem escapeDebugNonAsciiPrintable_true_eq (c : Nat) :
    escapeDebugNonAsciiPrintable true c = charEscapeDebugPrintableNonAscii c := by
  unfold escapeDebugNonAsciiPrintable escapeDebugNonAsciiPrintablePure
    charEscapeDebugPrintableNonAscii charIsAssignedPure charIsAssignedModel
  simp only [Bool.true_and]

/-- Exact byte certificate for `cst16_off0Atom` (`[0, -0x7f, -0xe000, -0xf0000]`). -/
theorem cst16_off0Atom_bytes : cst16_off0Atom.bytes = escapeDebugCst16Off0Bytes := by
  decide +kernel

/-- Exact byte certificate for `cst16_off10Atom` (`[0x20, 0x21, 0x1900, 0xfffe]`). -/
theorem cst16_off10Atom_bytes : cst16_off10Atom.bytes = escapeDebugCst16Off10Bytes := by
  decide +kernel

/-- Exact byte certificate for `cst16_off80Atom` (`"0123456789abcdef"`). -/
theorem cst16_off80Atom_bytes : cst16_off80Atom.bytes = hexLowerLut := by
  decide +kernel

/-! ## 2. Spatial Postcondition, `CallSpec`, & `StrDebug` Bridge -/

/-- Exact 14-byte output postcondition of `core::char::methods::<impl char>::escape_debug_ext`:
    - Printable (`escapeDebugIsPrintable ... c.toNat = true`): `[outPtr+0..+4) = leBytes32 c`,
      `[outPtr+4..+12)` uninit, `[outPtr+12..+14) = [0x80, 0x81]`.
    - Escaped: `[outPtr+0..+10)` holds a 10-byte buffer `buf`, `[outPtr+10..+12)` uninit,
      `[outPtr+12..+14) = [startPos, endPos]` with `startPos = escapeDebugStartPos c`,
      `endPos = startPos + (escapeDebugAsciiBytes c.toNat).length ≤ 10`, and
      `(buf.drop startPos).take (endPos - startPos) = escapeDebugAsciiBytes c.toNat`. -/
@[expose] def EscapeDebugAt (outPtr : BitVec 64) (c flags : BitVec 32) : SepProp :=
  if escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat then
    ptsTo outPtr .full (Arm64.leBytes32 c) ∗
    ptsToUninit (outPtr + 4#64) 8 ∗
    ptsTo (outPtr + 12#64) .full [0x80#8, 0x81#8]
  else
    let startPos := escapeDebugStartPos c
    let endPos := startPos + (escapeDebugAsciiBytes c.toNat).length
    ∃ₛ (buf : List (BitVec 8)),
      ⌜buf.length = 10 ∧ startPos ≤ endPos ∧ endPos ≤ 10 ∧
       (buf.drop startPos).take (endPos - startPos) = escapeDebugAsciiBytes c.toNat⌝ ∗
      ptsTo outPtr .full buf ∗
      ptsToUninit (outPtr + 10#64) 2 ∗
      ptsTo (outPtr + 12#64) .full [BitVec.ofNat 8 startPos, BitVec.ofNat 8 endPos]

/-- `CallSpec` for `core::char::methods::<impl char>::escape_debug_ext(outPtr, c, flags)`. -/
@[expose] def charEscapeDebugExtSpec (outPtr : BitVec 64) (c flags : BitVec 32) : CallSpec where
  sig := CallSig.c 3 0 80 .sysv
  pre := fun args =>
    ⌜CallSpec.a64 args 0 = outPtr ∧
     (CallSpec.a64 args 1).truncate 32 = c ∧
     (CallSpec.a64 args 2).truncate 32 = flags ∧
     c.toNat ≤ 0x10FFFF ∧
     outPtr.toNat + 14 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 14
  post := fun _ _ => EscapeDebugAt outPtr c flags

/-- Concrete `StrDebug.EscapeDebugResult` produced by `escape_debug_ext(c, 0x10001#32)`. -/
@[expose] def escapeDebugResultOf (c : BitVec 32) (hc : c.toNat ≤ 0x10FFFF) : EscapeDebugResult :=
  if escapeDebugIsPrintable false true true c.toNat then
    .unescaped
  else
    .bytes (escapeDebugStartPos c) (escapeDebugAsciiBytes c.toNat)
      (by
        unfold escapeDebugStartPos escapeDebugAsciiBytes
        by_cases h00 : c.toNat = 0x00
        · simp [h00]
        · by_cases h09 : c.toNat = 0x09
          · simp [h09]
          · by_cases h0a : c.toNat = 0x0A
            · simp [h0a]
            · by_cases h0d : c.toNat = 0x0D
              · simp [h0d]
              · by_cases h22 : c.toNat = 0x22
                · simp [h22]
                · by_cases h27 : c.toNat = 0x27
                  · simp [h27]
                  · by_cases h5c : c.toNat = 0x5C
                    · simp [h5c]
                    · have hspec := escapeDebugHexBuf_slice_eq c hc
                      have hdrop : (((escapeDebugHexBuf c).drop
                          (((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat - 2)).take
                          (10 - (((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat - 2))).length =
                          (escapeDebugHexBytes c.toNat).length :=
                        congrArg List.length hspec.2
                      simp only [List.length_take, List.length_drop, escapeDebugHexBuf_length] at hdrop
                      have hno : (c.toNat == 0 || c.toNat == 9 || c.toNat == 10 || c.toNat == 13 ||
                          c.toNat == 34 || c.toNat == 39 || c.toNat == 92) = false := by
                        simp [h00, h09, h0a, h0d, h22, h27, h5c]
                      simp only [hno, h00, h09, h0a, h0d, h22, h27, h5c, beq_iff_eq,
                        Bool.false_eq_true, ↓reduceIte]
                      omega)
      (by
        have hlen := escapeDebugAsciiBytes_length_bounds hc
        omega)

/-! ## 3. Internal Raw-14 Layout & V4 Shallow Proof -/

private def EscapeDebugRaw14Matches (raw : List (BitVec 8)) (c flags : BitVec 32) : Prop :=
  raw.length = 14 ∧
  if escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat then
    raw.take 4 = Arm64.leBytes32 c ∧
    raw.drop 12 = [0x80#8, 0x81#8]
  else
    let startPos := escapeDebugStartPos c
    let endPos := startPos + (escapeDebugAsciiBytes c.toNat).length
    startPos ≤ endPos ∧ endPos ≤ 10 ∧
    ((raw.take 10).drop startPos).take (endPos - startPos) = escapeDebugAsciiBytes c.toNat ∧
    raw.drop 12 = [BitVec.ofNat 8 startPos, BitVec.ofNat 8 endPos]

private def escapeDebugEnvCtx (pl : LinkPlacement) (c : BitVec 32) : Arm64EnvCtx where
  symAddr := fun s =>
    match s with
    | 0 => pl.atomAddr cst16_off0AtomId
    | 1 => pl.atomAddr cst16_off10AtomId
    | 2 => pl.atomAddr cst16_off80AtomId
    | _ => 0#64
  calls := fun sym cc spec =>
    cc = ccId_gpr 1 1 ∧
    ((sym = 3 ∧ spec =
        { cc := ccId_gpr 1 1
          pre := fun args => match args with
            | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
            | _ => ⌜False⌝
          post := fun _ rets => match rets with
            | [.int .w64 ret] => ⌜ret = if charIsAssignedModel c.toNat then 1#64 else 0#64⌝
            | _ => ⌜False⌝ }) ∨
     (sym = 4 ∧ spec =
        { cc := ccId_gpr 1 1
          pre := fun args => match args with
            | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
            | _ => ⌜False⌝
          post := fun _ rets => match rets with
            | [.int .w64 ret] => ⌜ret = if rustWhiteSpaceNonAscii c.toNat then 1#64 else 0#64⌝
            | _ => ⌜False⌝ }) ∨
     (sym = 5 ∧ spec =
        { cc := ccId_gpr 1 1
          pre := fun args => match args with
            | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
            | _ => ⌜False⌝
          post := fun _ rets => match rets with
            | [.int .w64 ret] => ⌜ret = if graphemeLookupModel c.toNat then 1#64 else 0#64⌝
            | _ => ⌜False⌝ }) ∨
     (sym = 6 ∧ spec =
        { cc := ccId_gpr 1 1
          pre := fun args => match args with
            | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
            | _ => ⌜False⌝
          post := fun _ rets => match rets with
            | [.int .w64 ret] => ⌜ret = if defIgnLookupModel c.toNat then 1#64 else 0#64⌝
            | _ => ⌜False⌝ }) ∨
     (sym = 7 ∧ spec =
        { cc := ccId_gpr 1 1
          pre := fun args => match args with
            | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
            | _ => ⌜False⌝
          post := fun _ rets => match rets with
            | [.int .w64 ret] => ⌜ret = if cfLookupModel c.toNat then 1#64 else 0#64⌝
            | _ => ⌜False⌝ }))
  callsInd := fun _ _ _ => False

private theorem store_single_off
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {bs v : List (BitVec 8)} {off n : Nat} {F : SepProp}
    (hW : w.bytes = n := by rfl)
    (hNw : base.toNat + bs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + n ≤ bs.length)
    (hVal : Val.encodeLE w (envGet env valVar) = v)
    (hCont :
      (ptsTo base .full (spliceBytes bs off n v) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  subst hW
  rw [← memStateSingleMut_interp_eq base bs]
  refine wpOps_cons_store_shallow_off_erased
    (st := memStateSingleMut base bs) (oid := 0) (o := ⟨.mut, ⟨base, bs.length⟩⟩) (off := off)
    rfl rfl hNw (memStateSingleMut_wellSized base bs) hAddr hBnd ?_
  have hInterp :
      Shallow.interp (L := arm64V4Arch.logic)
        ((memStateSingleMut base bs).storeVal w ⟨0, off, w.bytes⟩ (envGet env valVar)) =
      ptsTo base .full (spliceBytes bs off w.bytes v) := by
    rw [← hVal]
    change (ptsTo base .full (spliceBytes bs off w.bytes (Val.encodeLE w (envGet env valVar))) ∗ emp) = _
    exact sepConj_emp _
  rw [hInterp]
  exact hCont

private theorem load_single_off
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {dq : Dfrac} {base : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} {F : SepProp}
    (hNw : base.toNat + bs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hCont :
      (ptsTo base dq bs ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  rw [← memStateSingleImmut_interp_eq dq base bs]
  refine wpOps_cons_load_shallow_off_erased
    (st := memStateSingleImmut dq base bs) (oid := 0) (o := ⟨.immut dq, ⟨base, bs.length⟩⟩)
    (off := off) rfl hNw (memStateSingleImmut_wellSized dq base bs) hAddr hBnd ?_
  rw [memStateSingleImmut_interp_eq dq base bs]
  exact hCont

private theorem spliceBytes_length (bs : List (BitVec 8)) (off len : Nat) (newBs : List (BitVec 8))
    (h1 : off + len ≤ bs.length) (h2 : newBs.length = len) :
    (spliceBytes bs off len newBs).length = bs.length := by
  simp only [spliceBytes, List.length_append, List.length_take, List.length_drop, h2]
  omega

private theorem spliceBytes_getElem (bs : List (BitVec 8)) (off len : Nat) (newBs : List (BitVec 8))
    (h1 : off + len ≤ bs.length) (h2 : newBs.length = len) (i : Nat)
    (hi : i < (spliceBytes bs off len newBs).length) :
    (spliceBytes bs off len newBs)[i] =
      if hlt : i < off then bs[i]'(by rw [spliceBytes_length bs off len newBs h1 h2] at hi; omega)
      else if hmid : i < off + len then newBs[i - off]'(by omega)
      else bs[i]'(by rw [spliceBytes_length bs off len newBs h1 h2] at hi; omega) := by
  have hLen := spliceBytes_length bs off len newBs h1 h2
  have hTake : (bs.take off).length = off := by simp; omega
  simp only [spliceBytes]
  by_cases hlt : i < off
  · simp only [hlt, ↓reduceDIte]
    rw [List.getElem_append_left (by simp [hTake]; omega), List.getElem_append_left (by omega),
      List.getElem_take]
  · simp only [hlt, ↓reduceDIte]
    by_cases hmid : i < off + len
    · simp only [hmid, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [hTake, h2]; omega),
        List.getElem_append_right (by omega)]
      simp [hTake]
    · simp only [hmid, ↓reduceDIte]
      rw [List.getElem_append_right (by simp [hTake, h2]; omega), List.getElem_drop]
      simp only [List.length_append, hTake, h2]
      congr 1; omega

private theorem splice_out14_tail16 (bs : List (BitVec 8)) (hLen : bs.length = 14)
    (b12 b13 : BitVec 8) :
    spliceBytes bs 12 2 [b12, b13] = spliceBytes (spliceBytes bs 12 1 [b12]) 13 1 [b13] := by
  have h1 : (spliceBytes bs 12 1 [b12]).length = 14 :=
    (spliceBytes_length bs 12 1 _ (by omega) rfl).trans hLen
  have hL : (spliceBytes bs 12 2 [b12, b13]).length = 14 :=
    (spliceBytes_length bs 12 2 _ (by omega) rfl).trans hLen
  have hR : (spliceBytes (spliceBytes bs 12 1 [b12]) 13 1 [b13]).length = 14 :=
    (spliceBytes_length _ 13 1 _ (by omega) rfl).trans h1
  apply List.ext_getElem (by omega)
  intro i hi _
  rw [spliceBytes_getElem bs 12 2 _ (by omega) rfl i hi,
      spliceBytes_getElem _ 13 1 _ (by omega) rfl i (by omega)]
  by_cases h12 : i < 12
  · simp only [h12, ↓reduceDIte, show i < 13 by omega]
    rw [spliceBytes_getElem bs 12 1 _ (by omega) rfl i (by omega)]
    simp [h12]
  · by_cases h13 : i < 13
    · have hi12 : i = 12 := by omega
      subst hi12
      simp only [show ¬(12 < 12) by omega, show 12 < 12 + 2 by omega, show 12 < 13 by omega,
        ↓reduceDIte]
      rw [spliceBytes_getElem bs 12 1 _ (by omega) rfl 12 (by omega)]
      simp
    · have hi13 : i = 13 := by omega
      subst hi13
      simp

private theorem escapeDebugRaw14_of_printable {raw0 : List (BitVec 8)} {c flags : BitVec 32}
    (hLen : raw0.length = 14)
    (hPrint : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat = true) :
    EscapeDebugRaw14Matches
      (spliceBytes (spliceBytes (spliceBytes raw0 0 4 (Arm64.leBytes32 c)) 12 1 [0x80#8])
        13 1 [0x81#8]) c flags := by
  have hLen1 : (spliceBytes raw0 0 4 (Arm64.leBytes32 c)).length = 14 :=
    (spliceBytes_length raw0 0 4 _ (by omega) (by simp [Arm64.leBytes32])).trans hLen
  have hLen2 : (spliceBytes (spliceBytes raw0 0 4 (Arm64.leBytes32 c)) 12 1 [0x80#8]).length = 14 :=
    (spliceBytes_length _ 12 1 _ (by omega) rfl).trans hLen1
  have hLen3 : (spliceBytes (spliceBytes (spliceBytes raw0 0 4 (Arm64.leBytes32 c)) 12 1 [0x80#8])
      13 1 [0x81#8]).length = 14 :=
    (spliceBytes_length _ 13 1 _ (by omega) rfl).trans hLen2
  refine ⟨hLen3, ?_⟩
  simp only [hPrint, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by rw [List.length_take, hLen3]; simp [Arm64.leBytes32])
    intro i hi _
    simp only [List.length_take, hLen3] at hi
    rw [List.getElem_take,
      spliceBytes_getElem _ 13 1 _ (by omega) rfl i (by omega),
      dite_eq_left (by omega : i < 13),
      spliceBytes_getElem _ 12 1 _ (by omega) rfl i (by omega),
      dite_eq_left (by omega : i < 12),
      spliceBytes_getElem raw0 0 4 _ (by omega) (by simp [Arm64.leBytes32]) i (by omega),
      dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  · apply List.ext_getElem (by simp [hLen3])
    intro i hi _
    simp only [List.length_drop, hLen3] at hi
    rw [List.getElem_drop,
      spliceBytes_getElem _ 13 1 _ (by omega) rfl (12 + i) (by omega)]
    by_cases h0 : i = 0
    · subst h0
      rw [dite_eq_left (by omega), spliceBytes_getElem _ 12 1 _ (by omega) rfl 12 (by omega)]
      simp
    · have h1 : i = 1 := by omega
      subst h1; simp

private theorem escapeDebugRaw14_of_ascii2 {raw0 : List (BitVec 8)} {c flags : BitVec 32}
    {b1 : BitVec 8} (hLen : raw0.length = 14)
    (hEsc : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat = false)
    (hStart : escapeDebugStartPos c = 0)
    (hBytes : escapeDebugAsciiBytes c.toNat = [0x5c#8, b1]) :
    EscapeDebugRaw14Matches
      (spliceBytes (spliceBytes (spliceBytes (spliceBytes raw0 0 2 [0x5c#8, b1])
        2 8 (Arm64.leBytes64 0#64)) 12 1 [0#8]) 13 1 [2#8]) c flags := by
  have hLen1 : (spliceBytes raw0 0 2 [0x5c#8, b1]).length = 14 :=
    (spliceBytes_length raw0 0 2 _ (by omega) rfl).trans hLen
  have hLen2 : (spliceBytes (spliceBytes raw0 0 2 [0x5c#8, b1]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
    (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hLen1
  have hLen3 : (spliceBytes (spliceBytes (spliceBytes raw0 0 2 [0x5c#8, b1]) 2 8 (Arm64.leBytes64 0#64))
      12 1 [0#8]).length = 14 :=
    (spliceBytes_length _ 12 1 _ (by omega) rfl).trans hLen2
  have hLen4 : (spliceBytes (spliceBytes (spliceBytes (spliceBytes raw0 0 2 [0x5c#8, b1])
      2 8 (Arm64.leBytes64 0#64)) 12 1 [0#8]) 13 1 [2#8]).length = 14 :=
    (spliceBytes_length _ 13 1 _ (by omega) rfl).trans hLen3
  refine ⟨hLen4, ?_⟩
  simp only [hEsc, Bool.false_eq_true, ↓reduceIte, hStart, hBytes, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.sub_zero, List.drop_zero]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · apply List.ext_getElem (by simp [hLen4])
    intro i hi _
    simp only [List.length_take, hLen4] at hi
    rw [List.getElem_take, List.getElem_take,
      spliceBytes_getElem _ 13 1 _ (by omega) rfl i (by omega), dite_eq_left (by omega),
      spliceBytes_getElem _ 12 1 _ (by omega) rfl i (by omega), dite_eq_left (by omega),
      spliceBytes_getElem _ 2 8 _ (by omega) (by simp [Arm64.leBytes64]) i (by omega), dite_eq_left (by omega),
      spliceBytes_getElem raw0 0 2 _ (by omega) rfl i (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  · apply List.ext_getElem (by simp [hLen4])
    intro i hi _
    simp only [List.length_drop, hLen4] at hi
    rw [List.getElem_drop,
      spliceBytes_getElem _ 13 1 _ (by omega) rfl (12 + i) (by omega)]
    by_cases h0 : i = 0
    · subst h0
      rw [dite_eq_left (by omega), spliceBytes_getElem _ 12 1 _ (by omega) rfl 12 (by omega)]
      simp
    · have h1 : i = 1 := by omega
      subst h1; simp

private theorem spliceBytes_hex10_take_drop (raw0 buf : List (BitVec 8))
    (hLen : raw0.length = 14) (hBufLen : buf.length = 10) (b12 b13 : BitVec 8) :
    let out := spliceBytes (spliceBytes (spliceBytes (spliceBytes raw0 0 8 (buf.take 8))
      8 2 (buf.drop 8)) 12 1 [b12]) 13 1 [b13]
    out.length = 14 ∧ out.take 10 = buf ∧ out.drop 12 = [b12, b13] := by
  have hTake8 : (buf.take 8).length = 8 := by simp [hBufLen]
  have hDrop8 : (buf.drop 8).length = 2 := by simp [hBufLen]
  have hLen1 : (spliceBytes raw0 0 8 (buf.take 8)).length = 14 :=
    (spliceBytes_length raw0 0 8 _ (by omega) hTake8).trans hLen
  have hLen2 : (spliceBytes (spliceBytes raw0 0 8 (buf.take 8)) 8 2 (buf.drop 8)).length = 14 :=
    (spliceBytes_length _ 8 2 _ (by omega) hDrop8).trans hLen1
  have hLen3 : (spliceBytes (spliceBytes (spliceBytes raw0 0 8 (buf.take 8)) 8 2 (buf.drop 8))
      12 1 [b12]).length = 14 :=
    (spliceBytes_length _ 12 1 _ (by omega) rfl).trans hLen2
  have hLen4 : (spliceBytes (spliceBytes (spliceBytes (spliceBytes raw0 0 8 (buf.take 8))
      8 2 (buf.drop 8)) 12 1 [b12]) 13 1 [b13]).length = 14 :=
    (spliceBytes_length _ 13 1 _ (by omega) rfl).trans hLen3
  refine ⟨hLen4, ?_, ?_⟩
  · apply List.ext_getElem (by simp [hLen4, hBufLen])
    intro i hi _
    simp only [List.length_take, hLen4] at hi
    rw [List.getElem_take,
      spliceBytes_getElem _ 13 1 _ (by omega) rfl i (by omega), dite_eq_left (by omega),
      spliceBytes_getElem _ 12 1 _ (by omega) rfl i (by omega), dite_eq_left (by omega),
      spliceBytes_getElem _ 8 2 _ (by omega) hDrop8 i (by omega)]
    by_cases h8 : i < 8
    · rw [dite_eq_left h8, spliceBytes_getElem raw0 0 8 _ (by omega) hTake8 i (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega), List.getElem_take]
      simp
    · rw [dite_eq_right h8, dite_eq_left (by omega), List.getElem_drop]
      congr 1; omega
  · apply List.ext_getElem (by simp [hLen4])
    intro i hi _
    simp only [List.length_drop, hLen4] at hi
    rw [List.getElem_drop,
      spliceBytes_getElem _ 13 1 _ (by omega) rfl (12 + i) (by omega)]
    by_cases h0 : i = 0
    · subst h0
      rw [dite_eq_left (by omega), spliceBytes_getElem _ 12 1 _ (by omega) rfl 12 (by omega)]
      simp
    · have h1 : i = 1 := by omega
      subst h1; simp

private theorem escapeDebugRaw14_of_hex {raw0 : List (BitVec 8)} {c flags : BitVec 32}
    (hc : c.toNat ≤ 0x10FFFF)
    (hLen : raw0.length = 14)
    (hEsc : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat = false)
    (hNotAscii2 : (c.toNat == 0x00 || c.toNat == 0x09 || c.toNat == 0x0A || c.toNat == 0x0D ||
      c.toNat == 0x22 || c.toNat == 0x27 || c.toNat == 0x5C) = false) :
    let buf := escapeDebugHexBuf c
    let startPos := ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat - 2
    EscapeDebugRaw14Matches
      (spliceBytes (spliceBytes (spliceBytes (spliceBytes raw0 0 8 (buf.take 8))
        8 2 (buf.drop 8)) 12 1 [BitVec.ofNat 8 startPos]) 13 1 [10#8]) c flags := by
  intro buf startPos
  have hBufLen : buf.length = 10 := escapeDebugHexBuf_length c
  have htd := spliceBytes_hex10_take_drop raw0 buf hLen hBufLen (BitVec.ofNat 8 startPos) 10#8
  have hSpec := escapeDebugHexBuf_slice_eq c hc
  have hStartLe : startPos ≤ 5 := hSpec.1
  have hStartEq : escapeDebugStartPos c = startPos := by
    simp [escapeDebugStartPos, hNotAscii2, startPos]
  have hAsciiEq : escapeDebugAsciiBytes c.toNat = escapeDebugHexBytes c.toNat := by
    have hcases : c.toNat ≠ 0x00 ∧ c.toNat ≠ 0x09 ∧ c.toNat ≠ 0x0A ∧ c.toNat ≠ 0x0D ∧
        c.toNat ≠ 0x22 ∧ c.toNat ≠ 0x27 ∧ c.toNat ≠ 0x5C := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNotAscii2
      exact ⟨hNotAscii2.1.1.1.1.1.1, hNotAscii2.1.1.1.1.1.2, hNotAscii2.1.1.1.1.2,
        hNotAscii2.1.1.1.2, hNotAscii2.1.1.2, hNotAscii2.1.2, hNotAscii2.2⟩
    rcases hcases with ⟨h0, h9, ha, hd, h22, h27, h5c⟩
    simp [escapeDebugAsciiBytes, h0, h9, ha, hd, h22, h27, h5c]
  have hEndEq : startPos + (escapeDebugHexBytes c.toNat).length = 10 := by
    have hlen := congrArg List.length hSpec.2
    simp only [List.length_take, List.length_drop, escapeDebugHexBuf_length] at hlen
    change min (10 - startPos) (10 - startPos) = _ at hlen
    omega
  refine ⟨htd.1, ?_⟩
  simp only [hEsc, Bool.false_eq_true, ↓reduceIte, hStartEq, hAsciiEq, hEndEq]
  exact ⟨by omega, by omega, by rw [htd.2.1]; exact hSpec.2, htd.2.2⟩

private def escapeDebugPost (outPtr : BitVec 64) (c flags : BitVec 32)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun _ => |==> (allocaRes charEscapeDebugExt_l2.allocas ab ∗
    ∃ₛ raw14, ⌜EscapeDebugRaw14Matches raw14 c flags⌝ ∗ ptsTo outPtr .full raw14)

private theorem leBytes16_bvInsertBits8 (b0 b1 : BitVec 8) :
    Arm64.leBytes16 (bvInsertBits 8 8 (b0.zeroExtend 16) (b1.zeroExtend 16)) = [b0, b1] := by
  simp only [Arm64.leBytes16, bvInsertBits]
  congr 1
  · bv_solve
  · congr 1; bv_solve

private theorem finish_escapeDebugPost {outPtr : BitVec 64} {c flags : BitVec 32}
    {ab : AllocaId → BitVec 64} {raw : List (BitVec 8)} {F : SepProp} {rets : List Val}
    (hMatch : EscapeDebugRaw14Matches raw c flags) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ F) ⊢
      escapeDebugPost outPtr c flags ab rets := by
  simp only [escapeDebugPost]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (affine_elim F))) ?_
  rw [sepConj_emp]
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  refine sepConj_mono (Entails.refl _) ?_
  refine Entails.trans ?_ (sepExists_intro (fun raw14 => ⌜EscapeDebugRaw14Matches raw14 c flags⌝ ∗ ptsTo outPtr .full raw14) raw)
  exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
    (sepConj_mono (pure_intro hMatch) (Entails.refl _))

private theorem escapeDebug_blk17_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {outPtr w8 w9 : BitVec 64} {c flags : BitVec 32} {raw : List (BitVec 8)} {F : SepProp}
    (hOutNw : outPtr.toNat + 14 ≤ 2 ^ 64)
    (hLen : raw.length = 14)
    (hMatch : EscapeDebugRaw14Matches
      (spliceBytes (spliceBytes raw 12 1 [w8.truncate 8]) 13 1 [w9.truncate 8]) c flags) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
        (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
        (fun out _ => onExit out) 17 [.int .w64 outPtr, .int .w64 w8, .int .w64 w9] := by
  wp_erased_enter
  wp_erased_pure
  refine store_single_off (off := 12) (n := 2) (v := [w8.truncate 8, w9.truncate 8]) rfl
    (by omega) (by rfl) (by omega)
    (by simp [Val.encodeLE, Val.asInt, leBytes16_bvInsertBits8]) ?_
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_ret_erased
  rw [splice_out14_tail16 raw hLen]
  exact finish_escapeDebugPost hMatch

private theorem escapeDebug_blk20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {outPtr a1 : BitVec 64} {c flags : BitVec 32} {raw : List (BitVec 8)} {F : SepProp}
    (ha1 : a1.truncate 32 = c)
    (hOutNw : outPtr.toNat + 14 ≤ 2 ^ 64)
    (hLen : raw.length = 14)
    (hPrint : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat = true) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
        (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
        (fun out _ => onExit out) 20 [.int .w64 outPtr, .int .w64 a1] := by
  wp_erased_enter
  wp_erased_pure
  refine store_single_off (off := 0) (n := 4) (v := Arm64.leBytes32 c) rfl (by omega)
    (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, ha1]) ?_
  wp_erased_pure
  have hLen1 : (spliceBytes raw 0 4 (Arm64.leBytes32 c)).length = 14 :=
    (spliceBytes_length raw 0 4 _ (by omega) (by simp [Arm64.leBytes32])).trans hLen
  refine store_single_off (off := 12) (n := 2) (v := [0x80#8, 0x81#8]) rfl (by omega) (by rfl)
    (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_ret_erased
  rw [splice_out14_tail16 _ hLen1]
  exact finish_escapeDebugPost (escapeDebugRaw14_of_printable hLen hPrint)

private theorem escapeDebug_blk27_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {outPtr a1 : BitVec 64} {c flags : BitVec 32} {raw : List (BitVec 8)} {F : SepProp}
    (ha1 : a1.truncate 32 = c)
    (hOutNw : outPtr.toNat + 14 ≤ 2 ^ 64)
    (hLen : raw.length = 14)
    (hPrint : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat = true) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
        (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
        (fun out _ => onExit out) 27 [.int .w64 outPtr, .int .w64 a1] := by
  wp_erased_enter
  wp_erased_pure
  refine store_single_off (off := 0) (n := 4) (v := Arm64.leBytes32 c) rfl (by omega)
    (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, ha1]) ?_
  wp_erased_pure
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_br_erased
  exact escapeDebug_blk17_ok hOutNw
    ((spliceBytes_length raw 0 4 _ (by omega) (by simp [Arm64.leBytes32])).trans hLen)
    (escapeDebugRaw14_of_printable hLen hPrint)

private theorem ptsToUninit16_split_blk16 (base : BitVec 64) :
    ptsToUninit base 16 =
      (ptsToUninit (base + 6#64) 1 ∗ ptsToUninit (base + 4#64) 2 ∗
       ptsToUninit (base + 7#64) 2 ∗ ptsToUninit (base + 9#64) 1 ∗
       ptsToUninit (base + 10#64) 1 ∗ ptsToUninit (base + 11#64) 2 ∗
       ptsToUninit (base + 13#64) 1 ∗ ptsToUninit base 4 ∗ ptsToUninit (base + 14#64) 2) := by
  have h1 : ptsToUninit base 16 = (ptsToUninit base 4 ∗ ptsToUninit (base + 4#64) 12) :=
    ptsToUninit_split base 4 12 (by omega)
  have h2 : ptsToUninit (base + 4#64) 12 = (ptsToUninit (base + 4#64) 2 ∗ ptsToUninit (base + 6#64) 10) :=
    ptsToUninit_split_at base 4 2 10 (by omega)
  have h3 : ptsToUninit (base + 6#64) 10 = (ptsToUninit (base + 6#64) 1 ∗ ptsToUninit (base + 7#64) 9) :=
    ptsToUninit_split_at base 6 1 9 (by omega)
  have h4 : ptsToUninit (base + 7#64) 9 = (ptsToUninit (base + 7#64) 2 ∗ ptsToUninit (base + 9#64) 7) :=
    ptsToUninit_split_at base 7 2 7 (by omega)
  have h5 : ptsToUninit (base + 9#64) 7 = (ptsToUninit (base + 9#64) 1 ∗ ptsToUninit (base + 10#64) 6) :=
    ptsToUninit_split_at base 9 1 6 (by omega)
  have h6 : ptsToUninit (base + 10#64) 6 = (ptsToUninit (base + 10#64) 1 ∗ ptsToUninit (base + 11#64) 5) :=
    ptsToUninit_split_at base 10 1 5 (by omega)
  have h7 : ptsToUninit (base + 11#64) 5 = (ptsToUninit (base + 11#64) 2 ∗ ptsToUninit (base + 13#64) 3) :=
    ptsToUninit_split_at base 11 2 3 (by omega)
  have h8 : ptsToUninit (base + 13#64) 3 = (ptsToUninit (base + 13#64) 1 ∗ ptsToUninit (base + 14#64) 2) :=
    ptsToUninit_split_at base 13 1 2 (by omega)
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  sep_perm

private theorem hexLut_decode_w8 {n : Nat} (hn : n < 16) :
    Val.decodeLE .w8 ((hexLowerLut.drop n).take 1) = .int .w8 (hexLowerLut[n]'(by simp [hexLowerLut]; omega)) := by
  have h : (hexLowerLut.drop n).take 1 = [hexLowerLut[n]'(by simp [hexLowerLut]; omega)] := by
    apply List.ext_getElem (by simp [hexLowerLut]; omega)
    intro i hi _
    simp only [List.length_take, List.length_drop, hexLowerLut, List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  rw [h]; rfl

private theorem store_uninit_off
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {n : Nat} {v : List (BitVec 8)} {F : SepProp}
    (hW : w.bytes = n := by rfl)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE w (envGet env valVar) = v)
    (hCont :
      (F ∗ ptsTo addr .full v) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr n ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  subst hW
  refine ProofLib.Arm64.V4.wpOps_cons_store_uninit_erased (addr := addr) hAddr ?_
  rw [hVal]
  exact hCont

private theorem bv64_nibble_eq {a1 : BitVec 64} {c : BitVec 32} (ha1 : a1.truncate 32 = c)
    (k : Nat) (hk : k ≤ 28) :
    (a1 >>> k) &&& 15#64 = BitVec.ofNat 64 ((c.toNat >>> k) &&& 15) := by
  have h1 : c.toNat = a1.toNat % 2 ^ 32 := by rw [← ha1]; simp [BitVec.toNat_setWidth]
  have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have h16dvd : 2 ^ 4 ∣ 2 ^ (32 - k) := Nat.pow_dvd_pow 2 (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 15 < 2 ^ 64),
    show (15 : Nat) = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega : (c.toNat >>> k) % 2 ^ 4 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h1]
  rcases h16dvd with ⟨m, hm⟩
  have hdiv : (a1.toNat % 2 ^ 32) / 2 ^ k = (a1.toNat / 2 ^ k) % 2 ^ (32 - k) := by
    rw [hpow, Nat.mod_mul_right_div_self]
  rw [hdiv, hm, Nat.mod_mul_right_mod]

private theorem allocaRes_escapeDebug (ab : AllocaId → BitVec 64) :
    allocaRes charEscapeDebugExt_l2.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) := by
  simp only [allocaRes, charEscapeDebugExt_l2, allocaResAux, sepConj_emp]

private theorem ptsTo_merge_blk16_buf9 (base : BitVec 64)
    (d5 d4 d3 d2 d1 d0 : BitVec 8) :
    (ptsTo (base + 4#64) .full [0#8, 0#8] ∗ ptsTo (base + 6#64) .full [0#8] ∗
     ptsTo (base + 7#64) .full [d5, d4] ∗ ptsTo (base + 9#64) .full [d3] ∗
     ptsTo (base + 10#64) .full [d2] ∗ ptsTo (base + 11#64) .full [d1, d0]) =
    ptsTo (base + 4#64) .full [0#8, 0#8, 0#8, d5, d4, d3, d2, d1, d0] := by
  have h1 : ptsTo (base + 4#64) .full ([0#8, 0#8] ++ [0#8, d5, d4, d3, d2, d1, d0]) =
      (ptsTo (base + 4#64) .full [0#8, 0#8] ∗ ptsTo (base + 6#64) .full [0#8, d5, d4, d3, d2, d1, d0]) := by
    rw [ptsTo_append (by simp), BitVec.add_assoc]; rfl
  have h2 : ptsTo (base + 6#64) .full ([0#8] ++ [d5, d4, d3, d2, d1, d0]) =
      (ptsTo (base + 6#64) .full [0#8] ∗ ptsTo (base + 7#64) .full [d5, d4, d3, d2, d1, d0]) := by
    rw [ptsTo_append (by simp), BitVec.add_assoc]; rfl
  have h3 : ptsTo (base + 7#64) .full ([d5, d4] ++ [d3, d2, d1, d0]) =
      (ptsTo (base + 7#64) .full [d5, d4] ∗ ptsTo (base + 9#64) .full [d3, d2, d1, d0]) := by
    rw [ptsTo_append (by simp), BitVec.add_assoc]; rfl
  have h4 : ptsTo (base + 9#64) .full ([d3] ++ [d2, d1, d0]) =
      (ptsTo (base + 9#64) .full [d3] ∗ ptsTo (base + 10#64) .full [d2, d1, d0]) := by
    rw [ptsTo_append (by simp), BitVec.add_assoc]; rfl
  have h5 : ptsTo (base + 10#64) .full ([d2] ++ [d1, d0]) =
      (ptsTo (base + 10#64) .full [d2] ∗ ptsTo (base + 11#64) .full [d1, d0]) := by
    rw [ptsTo_append (by simp), BitVec.add_assoc]; rfl
  change _ = ptsTo (base + 4#64) .full ([0#8, 0#8] ++ [0#8, d5, d4, d3, d2, d1, d0])
  rw [h1, show [0#8, d5, d4, d3, d2, d1, d0] = [0#8] ++ [d5, d4, d3, d2, d1, d0] from rfl, h2,
    show [d5, d4, d3, d2, d1, d0] = [d5, d4] ++ [d3, d2, d1, d0] from rfl, h3,
    show [d3, d2, d1, d0] = [d3] ++ [d2, d1, d0] from rfl, h4,
    show [d2, d1, d0] = [d2] ++ [d1, d0] from rfl, h5]

private theorem hexLowerLut_eq_lowerHexDigit (n : Nat) (hn : n < 16) :
    hexLowerLut[n]'(by simp [hexLowerLut]; omega) = lowerHexDigit n := by
  have h : ∀ k : Fin 16, hexLowerLut[k.val]'(by simp [hexLowerLut]) = lowerHexDigit k.val := by
    decide
  exact h ⟨n, hn⟩

private theorem evalUnOp_clz32 (x : BitVec 32) :
    evalUnOp .clz .w32 x = BitVec.clz x := by
  have hgo : ∀ k, k < 32 →
      BitVec.ofNat 32 (bvClz.go x (k + 1)) = BitVec.clzAuxRec x k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [bvClz.go, BitVec.clzAuxRec]
      cases x.getLsbD 0 <;> decide
    | succ m ih =>
      intro hm
      simp only [bvClz.go, BitVec.clzAuxRec]
      cases hx : x.getLsbD (m + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega)
      · simp only [↓reduceIte]
  change BitVec.ofNat 32 (bvClz.go x 32) = BitVec.clzAuxRec x 31
  exact hgo 31 (by omega)

private theorem bv64_add_neg1_eq (q : BitVec 64) (h1 : 2 ≤ q.toNat) (h2 : q.toNat ≤ 7) :
    q + 18446744073709551615#64 = BitVec.ofNat 64 (q.toNat - 2 + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (q.toNat + 18446744073709551615) % 2 ^ 64 = (q.toNat - 2 + 1) % 2 ^ 64
  omega

private theorem spliceBytes_w16_eq (bs : List (BitVec 8)) (k : Nat) (b0 b1 : BitVec 8)
    (hBnd : k + 2 ≤ bs.length) :
    spliceBytes bs k 2 [b0, b1] = spliceBytes (spliceBytes bs k 1 [b0]) (k + 1) 1 [b1] := by
  have hL : (spliceBytes bs k 2 [b0, b1]).length = bs.length :=
    spliceBytes_length bs k 2 _ (by omega) rfl
  have hR1 : (spliceBytes bs k 1 [b0]).length = bs.length :=
    spliceBytes_length bs k 1 _ (by omega) rfl
  have hR : (spliceBytes (spliceBytes bs k 1 [b0]) (k + 1) 1 [b1]).length = bs.length :=
    (spliceBytes_length _ (k + 1) 1 _ (by omega) rfl).trans hR1
  apply List.ext_getElem (by omega)
  intro i hi _
  rw [spliceBytes_getElem bs k 2 _ (by omega) rfl i hi,
      spliceBytes_getElem _ (k + 1) 1 _ (by omega) rfl i (by omega)]
  by_cases hlt : i < k
  · rw [dite_eq_left hlt, dite_eq_left (by omega),
      spliceBytes_getElem bs k 1 _ (by omega) rfl i (by omega), dite_eq_left hlt]
  · by_cases heq0 : i = k
    · subst heq0
      rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega),
        spliceBytes_getElem bs i 1 _ (by omega) rfl i (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      simp
    · by_cases heq1 : i = k + 1
      · subst heq1
        rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)]
        simp [show k + 1 - k = 1 by omega]
      · rw [dite_eq_right hlt, dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), spliceBytes_getElem bs k 1 _ (by omega) rfl i (by omega),
          dite_eq_right hlt, dite_eq_right (by omega)]

private theorem clz_lsr2_bounds (c : BitVec 32) (hc : c.toNat ≤ 0x10FFFF) :
    2 ≤ ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat ∧
    ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat ≤ 7 := by
  have hq := clz32_or1_lsr2_spec c hc
  rcases hq with h | h | h | h | h | h <;> omega

private theorem splice_blk16_eq_hexBuf (c : BitVec 32) (hc : c.toNat ≤ 0x10FFFF) :
    let q := ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat
    let s := q - 2
    let base9 : List (BitVec 8) :=
      [0#8, 0#8, 0#8,
       hexLowerLut[c.toNat >>> 20]'(by rw [Nat.shiftRight_eq_div_pow]; simp [hexLowerLut]; omega),
       hexLowerLut[(c.toNat >>> 16) &&& 15]'(by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp [hexLowerLut]; omega),
       hexLowerLut[(c.toNat >>> 12) &&& 15]'(by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp [hexLowerLut]; omega),
       hexLowerLut[(c.toNat >>> 8) &&& 15]'(by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp [hexLowerLut]; omega),
       hexLowerLut[(c.toNat >>> 4) &&& 15]'(by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp [hexLowerLut]; omega),
       hexLowerLut[c.toNat &&& 15]'(by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp [hexLowerLut]; omega)]
    spliceBytes (spliceBytes (spliceBytes base9 s 1 [0x5c#8]) (s + 1) 1 [0x75#8]) (s + 2) 1 [0x7b#8] ++ [0x7d#8] =
      escapeDebugHexBuf c := by
  intro q s base9
  have hq := clz_lsr2_bounds c hc
  have hqLo : 2 ≤ q := hq.1
  have hqHi : q ≤ 7 := hq.2
  have hLen0 : base9.length = 9 := rfl
  have hLen1 : (spliceBytes base9 s 1 [0x5c#8]).length = 9 :=
    (spliceBytes_length base9 s 1 _ (by omega) rfl).trans hLen0
  have hLen2 : (spliceBytes (spliceBytes base9 s 1 [0x5c#8]) (s + 1) 1 [0x75#8]).length = 9 :=
    (spliceBytes_length _ (s + 1) 1 _ (by omega) rfl).trans hLen1
  have hLen3 : (spliceBytes (spliceBytes (spliceBytes base9 s 1 [0x5c#8]) (s + 1) 1 [0x75#8])
      (s + 2) 1 [0x7b#8]).length = 9 :=
    (spliceBytes_length _ (s + 2) 1 _ (by omega) rfl).trans hLen2
  have hHex : escapeDebugHexBuf c =
      (((base9 ++ [0x7d#8]).set s 0x5c#8).set (s + 1) 0x75#8).set (s + 2) 0x7b#8 := by
    unfold escapeDebugHexBuf
    have hd5 : c.toNat / 1048576 % 16 = c.toNat >>> 20 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hd4 : c.toNat / 65536 % 16 = (c.toNat >>> 16) &&& 15 := by
      rw [Nat.shiftRight_eq_div_pow, show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hd3 : c.toNat / 4096 % 16 = (c.toNat >>> 12) &&& 15 := by
      rw [Nat.shiftRight_eq_div_pow, show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hd2 : c.toNat / 256 % 16 = (c.toNat >>> 8) &&& 15 := by
      rw [Nat.shiftRight_eq_div_pow, show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hd1 : c.toNat / 16 % 16 = (c.toNat >>> 4) &&& 15 := by
      rw [Nat.shiftRight_eq_div_pow, show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hd0 : c.toNat % 16 = c.toNat &&& 15 := by
      rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [base9, List.cons_append, List.nil_append, show s + 1 = q - 1 by omega,
      show s + 2 = q by omega, hd5, hd4, hd3, hd2, hd1, hd0]
    rw [hexLowerLut_eq_lowerHexDigit _ (by rw [Nat.shiftRight_eq_div_pow]; omega),
        hexLowerLut_eq_lowerHexDigit _ (by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega),
        hexLowerLut_eq_lowerHexDigit _ (by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega),
        hexLowerLut_eq_lowerHexDigit _ (by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega),
        hexLowerLut_eq_lowerHexDigit _ (by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega),
        hexLowerLut_eq_lowerHexDigit _ (by rw [show (15:Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)]
  rw [hHex]
  apply List.ext_getElem (by simp [hLen3, hLen0])
  intro i hi _
  simp only [List.length_append, hLen3, List.length_cons, List.length_nil] at hi
  by_cases h9 : i = 9
  · subst h9
    rw [List.getElem_append_right (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_append_right (by omega)]
    simp [hLen3, hLen0]
  · rw [List.getElem_append_left (by omega)]
    rw [spliceBytes_getElem _ (s + 2) 1 _ (by omega) rfl i (by omega)]
    by_cases hi2 : i = s + 2
    · subst hi2
      rw [dite_eq_right (by omega), dite_eq_left (by omega), List.getElem_set_self]
      simp
    · rw [List.getElem_set_ne (by omega)]
      have hStep2 : (if hlt : i < s + 2 then
          (spliceBytes (spliceBytes base9 s 1 [0x5c#8]) (s + 1) 1 [0x75#8])[i]'(by omega)
        else if hmid : i < s + 2 + 1 then [0x7b#8][i - (s + 2)]'(by omega)
        else (spliceBytes (spliceBytes base9 s 1 [0x5c#8]) (s + 1) 1 [0x75#8])[i]'(by omega)) =
        (spliceBytes (spliceBytes base9 s 1 [0x5c#8]) (s + 1) 1 [0x75#8])[i]'(by omega) := by
        by_cases hlt : i < s + 2
        · rw [dite_eq_left hlt]
        · rw [dite_eq_right hlt, dite_eq_right (by omega)]
      rw [hStep2, spliceBytes_getElem _ (s + 1) 1 _ (by omega) rfl i (by omega)]
      by_cases hi1 : i = s + 1
      · subst hi1
        rw [dite_eq_right (by omega), dite_eq_left (by omega), List.getElem_set_self]
        simp
      · rw [List.getElem_set_ne (by omega)]
        have hStep1 : (if hlt : i < s + 1 then (spliceBytes base9 s 1 [0x5c#8])[i]'(by omega)
          else if hmid : i < s + 1 + 1 then [0x75#8][i - (s + 1)]'(by omega)
          else (spliceBytes base9 s 1 [0x5c#8])[i]'(by omega)) =
          (spliceBytes base9 s 1 [0x5c#8])[i]'(by omega) := by
          by_cases hlt : i < s + 1
          · rw [dite_eq_left hlt]
          · rw [dite_eq_right hlt, dite_eq_right (by omega)]
        rw [hStep1, spliceBytes_getElem base9 s 1 _ (by omega) rfl i (by omega)]
        by_cases hi0 : i = s
        · subst hi0
          rw [dite_eq_right (by omega), dite_eq_left (by omega), List.getElem_set_self]
          simp
        · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
          by_cases hlt : i < s
          · rw [dite_eq_left hlt]
          · rw [dite_eq_right hlt, dite_eq_right (by omega)]

private theorem reclaim_blk16_alloca (base : BitVec 64) (buf : List (BitVec 8))
    (hLen : buf.length = 10) :
    (ptsToUninit base 4 ∗ ptsTo (base + 4#64) .full buf ∗ ptsToUninit (base + 14#64) 2) ⊢
      |==> ptsToUninit base 16 := by
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
  refine bupd_reclaim_merge (a₁ := base) (a₂ := base + 14#64) (n₁ := 14) (n₂ := 2) (total := 16)
    ?_ (bupd_reclaim_uninit _ 2) rfl rfl
  exact bupd_reclaim_merge (a₁ := base) (a₂ := base + 4#64) (n₁ := 4) (n₂ := 10) (total := 14)
    (bupd_reclaim_uninit _ 4) (bupd_reclaim_ptsTo_len _ buf 10 hLen) rfl rfl

private theorem escapeDebug_blk16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {outPtr a1 : BitVec 64} {c flags : BitVec 32} {raw : List (BitVec 8)} {F : SepProp}
    (ha1 : a1.truncate 32 = c) (hc : c.toNat ≤ 0x10FFFF)
    (hOutNw : outPtr.toNat + 14 ≤ 2 ^ 64)
    (hCst80Nw : (pl.atomAddr cst16_off80AtomId).toNat + 16 ≤ 2 ^ 64)
    (hLen : raw.length = 14)
    (hEsc : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat = false)
    (hNotAscii2 : (c.toNat == 0x00 || c.toNat == 0x09 || c.toNat == 0x0A || c.toNat == 0x0D ||
      c.toNat == 0x22 || c.toNat == 0x27 || c.toNat == 0x5C) = false) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
      ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
        (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
        (fun out _ => onExit out) 16 [.int .w64 outPtr, .int .w64 a1] := by
  rw [allocaRes_escapeDebug ab]
  refine Entails.trans (Entails.of_eq (by sep_perm :
    (ptsTo outPtr .full raw ∗ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗
      ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) =
    (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (ptsTo outPtr .full raw ∗ ptsToUninit (ab 0) 16 ∗
      ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F)))) ?_
  refine pure_sepConj_elim_left fun hAbNw => ?_
  have hCstLen : hexLowerLut.length = 16 := rfl
  have hZextC : (a1.truncate 32).zeroExtend 64 = c.zeroExtend 64 := by rw [ha1]
  have hN5_eq : c.zeroExtend 64 >>> 20 = BitVec.ofNat 64 (c.toNat >>> 20) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : c.toNat >>> 20 < 2 ^ 64)]
  have hN4_eq := bv64_nibble_eq ha1 16 (by omega)
  have hN3_eq := bv64_nibble_eq ha1 12 (by omega)
  have hN2_eq := bv64_nibble_eq ha1 8 (by omega)
  have hN1_eq := bv64_nibble_eq ha1 4 (by omega)
  have hN0_eq : c.zeroExtend 64 &&& 15#64 = BitVec.ofNat 64 (c.toNat &&& 15) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 15 < 2 ^ 64),
      show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : c.toNat % 2 ^ 4 < 2 ^ 64)]
  have hBnd5 : c.toNat >>> 20 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hBnd4 : (c.toNat >>> 16) &&& 15 < 16 := by
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hBnd3 : (c.toNat >>> 12) &&& 15 < 16 := by
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hBnd2 : (c.toNat >>> 8) &&& 15 < 16 := by
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hBnd1 : (c.toNat >>> 4) &&& 15 < 16 := by
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hBnd0 : c.toNat &&& 15 < 16 := by
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  let qBv : BitVec 64 := (BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2
  have hqSpec := clz_lsr2_bounds c hc
  have hqLo : 2 ≤ qBv.toNat := hqSpec.1
  have hqHi : qBv.toNat ≤ 7 := hqSpec.2
  have hsBvEq : qBv - 2#64 = BitVec.ofNat 64 (qBv.toNat - 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hs1BvEq : (ab 0 + 4#64) + qBv + 18446744073709551615#64 =
      (ab 0 + 4#64) + BitVec.ofNat 64 (qBv.toNat - 2 + 1) := by
    rw [BitVec.add_assoc, bv64_add_neg1_eq qBv hqLo hqHi]
  have hAb4Nw : (ab 0 + 4#64).toNat + 10 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hClzEq : evalUnOp UnOp.clz W.w32 (a1.truncate 32 ||| 1#32) = BitVec.clz (c ||| 1#32) := by
    rw [ha1]; exact evalUnOp_clz32 _
  rw [ptsToUninit16_split_blk16 (ab 0)]
  wp_erased_enter
  wp_erased_pure
  -- 1. strb 0, [ab 0 + 6]
  refine Entails.trans (Entails.of_eq (by sep_perm :
    (ptsTo outPtr .full raw ∗
      (ptsToUninit (ab 0 + 6#64) 1 ∗ ptsToUninit (ab 0 + 4#64) 2 ∗
       ptsToUninit (ab 0 + 7#64) 2 ∗ ptsToUninit (ab 0 + 9#64) 1 ∗
       ptsToUninit (ab 0 + 10#64) 1 ∗ ptsToUninit (ab 0 + 11#64) 2 ∗
       ptsToUninit (ab 0 + 13#64) 1 ∗ ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2) ∗
      ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) =
    (ptsToUninit (ab 0 + 6#64) 1 ∗
      (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
       ptsTo outPtr .full raw ∗
       ptsToUninit (ab 0 + 4#64) 2 ∗ ptsToUninit (ab 0 + 7#64) 2 ∗
       ptsToUninit (ab 0 + 9#64) 1 ∗ ptsToUninit (ab 0 + 10#64) 1 ∗
       ptsToUninit (ab 0 + 11#64) 2 ∗ ptsToUninit (ab 0 + 13#64) 1 ∗
       ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗ F)))) ?_
  refine store_uninit_off (n := 1) (v := [0#8]) rfl rfl (by simp [Val.encodeLE, Val.asInt]) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  -- 2. ldrb d5, [cst80 + (c >>> 20)]
  refine load_single_off (off := c.toNat >>> 20) (by omega)
    (by change pl.atomAddr cst16_off80AtomId + _ = _; rw [hZextC, hN5_eq])
    (by simp [MemW.bytes]; omega) ?_
  rw [hexLut_decode_w8 hBnd5]
  wp_erased_pure
  -- 3. ldrb d4, [cst80 + ((c >>> 16) &&& 15)]
  refine load_single_off (off := (c.toNat >>> 16) &&& 15) (by omega)
    (by change pl.atomAddr cst16_off80AtomId + _ = _; rw [hN4_eq])
    (by simp [MemW.bytes]; omega) ?_
  rw [hexLut_decode_w8 hBnd4]
  wp_erased_pure
  -- 4. ldrb d3, [cst80 + ((c >>> 12) &&& 15)]
  refine load_single_off (off := (c.toNat >>> 12) &&& 15) (by omega)
    (by change pl.atomAddr cst16_off80AtomId + _ = _; rw [hN3_eq])
    (by simp [MemW.bytes]; omega) ?_
  rw [hexLut_decode_w8 hBnd3]
  wp_erased_pure
  -- 5. strh 0, [ab 0 + 4]
  refine Entails.trans (Entails.of_eq (by sep_perm :
    _ = (ptsToUninit (ab 0 + 4#64) 2 ∗
      (ptsToUninit (ab 0 + 7#64) 2 ∗
       ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
       ptsToUninit (ab 0 + 9#64) 1 ∗ ptsToUninit (ab 0 + 10#64) 1 ∗
       ptsToUninit (ab 0 + 11#64) 2 ∗ ptsToUninit (ab 0 + 13#64) 1 ∗
       ptsTo (ab 0 + 6#64) .full [0#8] ∗
       ptsTo outPtr .full raw ∗ ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗ F)))) ?_
  refine store_uninit_off (n := 2) (v := [0#8, 0#8]) rfl rfl
    (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  wp_erased_pure
  -- 6. strh [d5, d4], [ab 0 + 7]
  refine store_uninit_off (n := 2)
    (v := [hexLowerLut[c.toNat >>> 20], hexLowerLut[(c.toNat >>> 16) &&& 15]]) rfl rfl
    (by exact leBytes16_bvInsertBits8 _ _) ?_
  refine Entails.trans (Entails.of_eq (by sep_perm :
    _ = (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
      (ptsToUninit (ab 0 + 9#64) 1 ∗ ptsToUninit (ab 0 + 10#64) 1 ∗
       ptsToUninit (ab 0 + 11#64) 2 ∗ ptsToUninit (ab 0 + 13#64) 1 ∗
       ptsTo (ab 0 + 4#64) .full [0#8, 0#8] ∗ ptsTo (ab 0 + 6#64) .full [0#8] ∗
       ptsTo (ab 0 + 7#64) .full [hexLowerLut[c.toNat >>> 20], hexLowerLut[(c.toNat >>> 16) &&& 15]] ∗
       ptsTo outPtr .full raw ∗ ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗ F)))) ?_
  -- 7. ldrb d2, [cst80 + ((c >>> 8) &&& 15)]
  refine load_single_off (off := (c.toNat >>> 8) &&& 15) (by omega)
    (by change pl.atomAddr cst16_off80AtomId + _ = _; rw [hN2_eq])
    (by simp [MemW.bytes]; omega) ?_
  rw [hexLut_decode_w8 hBnd2]
  wp_erased_pure
  -- 8. strb d3, [ab 0 + 9]
  refine Entails.trans (Entails.of_eq (by sep_perm :
    _ = (ptsToUninit (ab 0 + 9#64) 1 ∗
      (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
       ptsToUninit (ab 0 + 10#64) 1 ∗ ptsToUninit (ab 0 + 11#64) 2 ∗
       ptsToUninit (ab 0 + 13#64) 1 ∗
       ptsTo (ab 0 + 4#64) .full [0#8, 0#8] ∗ ptsTo (ab 0 + 6#64) .full [0#8] ∗
       ptsTo (ab 0 + 7#64) .full [hexLowerLut[c.toNat >>> 20], hexLowerLut[(c.toNat >>> 16) &&& 15]] ∗
       ptsTo outPtr .full raw ∗ ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗ F)))) ?_
  refine store_uninit_off (n := 1) (v := [hexLowerLut[(c.toNat >>> 12) &&& 15]]) rfl rfl rfl ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  -- 9. ldrb d1, [cst80 + ((c >>> 4) &&& 15)]
  refine load_single_off (off := (c.toNat >>> 4) &&& 15) (by omega)
    (by change pl.atomAddr cst16_off80AtomId + _ = _; rw [hN1_eq])
    (by simp [MemW.bytes]; omega) ?_
  rw [hexLut_decode_w8 hBnd1]
  wp_erased_pure
  -- 10. strb d2, [ab 0 + 10]
  refine Entails.trans (Entails.of_eq (by sep_perm :
    _ = (ptsToUninit (ab 0 + 10#64) 1 ∗
      (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
       ptsToUninit (ab 0 + 11#64) 2 ∗ ptsToUninit (ab 0 + 13#64) 1 ∗
       ptsTo (ab 0 + 4#64) .full [0#8, 0#8] ∗ ptsTo (ab 0 + 6#64) .full [0#8] ∗
       ptsTo (ab 0 + 7#64) .full [hexLowerLut[c.toNat >>> 20], hexLowerLut[(c.toNat >>> 16) &&& 15]] ∗
       ptsTo (ab 0 + 9#64) .full [hexLowerLut[(c.toNat >>> 12) &&& 15]] ∗
       ptsTo outPtr .full raw ∗ ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗ F)))) ?_
  refine store_uninit_off (n := 1) (v := [hexLowerLut[(c.toNat >>> 8) &&& 15]]) rfl rfl rfl ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  -- 11. ldrb d0, [cst80 + (c &&& 15)]
  refine load_single_off (off := c.toNat &&& 15) (by omega)
    (by change pl.atomAddr cst16_off80AtomId + _ = _; rw [hZextC, hN0_eq])
    (by simp [MemW.bytes]; omega) ?_
  rw [hexLut_decode_w8 hBnd0]
  wp_erased_pure
  -- 12. strh [d1, d0], [ab 0 + 11]
  refine Entails.trans (Entails.of_eq (by sep_perm :
    _ = (ptsToUninit (ab 0 + 11#64) 2 ∗
      (ptsTo (ab 0 + 4#64) .full [0#8, 0#8] ∗ ptsTo (ab 0 + 6#64) .full [0#8] ∗
       ptsTo (ab 0 + 7#64) .full [hexLowerLut[c.toNat >>> 20], hexLowerLut[(c.toNat >>> 16) &&& 15]] ∗
       ptsTo (ab 0 + 9#64) .full [hexLowerLut[(c.toNat >>> 12) &&& 15]] ∗
       ptsTo (ab 0 + 10#64) .full [hexLowerLut[(c.toNat >>> 8) &&& 15]] ∗
       ptsToUninit (ab 0 + 13#64) 1 ∗ ptsTo outPtr .full raw ∗
       ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗
       ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F)))) ?_
  refine store_uninit_off (n := 2)
    (v := [hexLowerLut[(c.toNat >>> 4) &&& 15], hexLowerLut[c.toNat &&& 15]]) rfl rfl
    (by exact leBytes16_bvInsertBits8 _ _) ?_
  -- Merge 9 bytes at [ab 0 + 4 .. ab 0 + 13)
  refine Entails.trans (Entails.of_eq (by
    have hM := ptsTo_merge_blk16_buf9 (ab 0)
      hexLowerLut[c.toNat >>> 20] hexLowerLut[(c.toNat >>> 16) &&& 15]
      hexLowerLut[(c.toNat >>> 12) &&& 15] hexLowerLut[(c.toNat >>> 8) &&& 15]
      hexLowerLut[(c.toNat >>> 4) &&& 15] hexLowerLut[c.toNat &&& 15]
    rw [← hM]; sep_perm :
    _ = (ptsTo (ab 0 + 4#64) .full
          [0#8, 0#8, 0#8,
           hexLowerLut[c.toNat >>> 20], hexLowerLut[(c.toNat >>> 16) &&& 15],
           hexLowerLut[(c.toNat >>> 12) &&& 15], hexLowerLut[(c.toNat >>> 8) &&& 15],
           hexLowerLut[(c.toNat >>> 4) &&& 15], hexLowerLut[c.toNat &&& 15]] ∗
         (ptsToUninit (ab 0 + 13#64) 1 ∗ ptsTo outPtr .full raw ∗
          ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗
          ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F)))) ?_
  -- 13. strb '\\', [ab 0 + 4 + startPos]
  refine store_single_off (off := qBv.toNat - 2) (n := 1) (v := [0x5c#8]) rfl
    (by simp only [List.length_cons, List.length_nil]; omega)
    (by change (ab 0 + 4#64) + (_ - 2#64) = _; rw [hClzEq]; exact congrArg ((ab 0 + 4#64) + ·) hsBvEq)
    (by simp only [List.length_cons, List.length_nil]; omega) rfl ?_
  have hB9_1 : (spliceBytes [0#8, 0#8, 0#8,
      hexLowerLut[c.toNat >>> 20], hexLowerLut[(c.toNat >>> 16) &&& 15],
      hexLowerLut[(c.toNat >>> 12) &&& 15], hexLowerLut[(c.toNat >>> 8) &&& 15],
      hexLowerLut[(c.toNat >>> 4) &&& 15], hexLowerLut[c.toNat &&& 15]] (qBv.toNat - 2) 1 [0x5c#8]).length = 9 :=
    (spliceBytes_length _ _ 1 _ (by simp only [List.length_cons, List.length_nil]; omega) rfl).trans rfl
  wp_erased_pure
  -- 14 & 15. fused strh ['u', '{'], [ab 0 + 4 + q - 1]
  refine store_single_off (off := qBv.toNat - 2 + 1) (n := 2) (v := [0x75#8, 0x7b#8]) rfl
    (by omega)
    (by change ((ab 0 + 4#64) + _) + 18446744073709551615#64 = _; rw [hClzEq]; exact hs1BvEq)
    (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
  rw [spliceBytes_w16_eq _ (qBv.toNat - 2 + 1) 0x75#8 0x7b#8 (by omega),
      show qBv.toNat - 2 + 1 + 1 = qBv.toNat - 2 + 2 by omega]
  let buf9f := spliceBytes (spliceBytes (spliceBytes [0#8, 0#8, 0#8,
      hexLowerLut[c.toNat >>> 20], hexLowerLut[(c.toNat >>> 16) &&& 15],
      hexLowerLut[(c.toNat >>> 12) &&& 15], hexLowerLut[(c.toNat >>> 8) &&& 15],
      hexLowerLut[(c.toNat >>> 4) &&& 15], hexLowerLut[c.toNat &&& 15]] (qBv.toNat - 2) 1 [0x5c#8])
      (qBv.toNat - 2 + 1) 1 [0x75#8]) (qBv.toNat - 2 + 2) 1 [0x7b#8]
  have hB9_2 : (spliceBytes _ (qBv.toNat - 2 + 1) 1 [0x75#8]).length = 9 :=
    (spliceBytes_length _ _ 1 _ (by omega) rfl).trans hB9_1
  have hB9_3 : buf9f.length = 9 :=
    (spliceBytes_length _ _ 1 _ (by omega) rfl).trans hB9_2
  -- 16. strb '}', [ab 0 + 13]
  refine Entails.trans (Entails.of_eq (by sep_perm :
    _ = (ptsToUninit (ab 0 + 13#64) 1 ∗
      (ptsTo (ab 0 + 4#64) .full buf9f ∗ ptsTo outPtr .full raw ∗
       ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗
       ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F)))) ?_
  refine store_uninit_off (n := 1) (v := [0x7d#8]) rfl rfl rfl ?_
  -- Merge [ab 0 + 4 .. + 13) ++ [ab 0 + 13] = escapeDebugHexBuf c
  have hHexEq : buf9f ++ [0x7d#8] = escapeDebugHexBuf c := splice_blk16_eq_hexBuf c hc
  refine Entails.trans (Entails.of_eq (by
    have hApp : ptsTo (ab 0 + 4#64) .full (escapeDebugHexBuf c) =
        (ptsTo (ab 0 + 4#64) .full buf9f ∗ ptsTo (ab 0 + 13#64) .full [0x7d#8]) := by
      rw [← hHexEq, ptsTo_append (by simp [hB9_3]), hB9_3, BitVec.add_assoc]; rfl
    rw [hApp]; sep_perm :
    _ = (ptsTo (ab 0 + 4#64) .full (escapeDebugHexBuf c) ∗
      (ptsTo outPtr .full raw ∗ ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 14#64) 2 ∗
       ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F)))) ?_
  have hHexLen : (escapeDebugHexBuf c).length = 10 := escapeDebugHexBuf_length c
  -- 17. ldur x9, [ab 0 + 4]
  refine load_single_off (off := 0) (by omega) (by simp [BitVec.add_zero])
    (by simp [MemW.bytes]; omega) ?_
  wp_erased_pure
  -- 18. ldrh w10, [ab 0 + 12]
  refine load_single_off (off := 8) (by omega)
    (by change ab 0 + 12#64 = (ab 0 + 4#64) + 8#64; rw [BitVec.add_assoc]; rfl)
    (by simp [MemW.bytes]; omega) ?_
  wp_erased_pure
  -- Reclaim ab 0 before storing to outPtr
  refine wpOps_bupd_left_erased
    (P' := ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
           ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) ?_ ?_
  · rw [allocaRes_escapeDebug ab]
    refine Entails.trans (Entails.of_eq (by sep_perm :
      _ = ((ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + 4#64) .full (escapeDebugHexBuf c) ∗
            ptsToUninit (ab 0 + 14#64) 2) ∗
           (ptsTo outPtr .full raw ∗
            ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F)))) ?_
    refine Entails.trans (sepConj_mono (reclaim_blk16_alloca (ab 0) (escapeDebugHexBuf c) hHexLen) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine Entails.trans (sepConj_mono (pure_intro hAbNw) (Entails.refl _)) ?_
    exact Entails.of_eq (by sep_perm)
  -- 19. str x9, [outPtr + 0]
  refine store_single_off (off := 0) (n := 8) (v := (escapeDebugHexBuf c).take 8) rfl
    (by omega) (by simp [BitVec.add_zero]) (by omega)
    (by change Val.encodeLE .w64 (Val.decodeLE .w64 (((escapeDebugHexBuf c).drop 0).take 8)) = _
        rw [List.drop_zero]; exact Val.encodeLE_decodeLE .w64 (by simp [hHexLen, MemW.bytes])) ?_
  have hOut1 : (spliceBytes raw 0 8 ((escapeDebugHexBuf c).take 8)).length = 14 :=
    (spliceBytes_length raw 0 8 _ (by omega) (by simp [hHexLen])).trans hLen
  -- 20. strh w10, [outPtr + 8]
  refine store_single_off (off := 8) (n := 2) (v := (escapeDebugHexBuf c).drop 8) rfl
    (by omega) rfl (by omega)
    (by change Val.encodeLE .w16 (Val.decodeLE .w16 (((escapeDebugHexBuf c).drop 8).take 2)) = _
        have hd2 : ((escapeDebugHexBuf c).drop 8).take 2 = (escapeDebugHexBuf c).drop 8 :=
          List.take_of_length_le (by simp [hHexLen])
        rw [hd2]; exact Val.encodeLE_decodeLE .w16 (by simp [hHexLen, MemW.bytes])) ?_
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_br_erased
  have hOut2 : (spliceBytes (spliceBytes raw 0 8 ((escapeDebugHexBuf c).take 8)) 8 2
      ((escapeDebugHexBuf c).drop 8)).length = 14 :=
    (spliceBytes_length _ 8 2 _ (by omega) (by simp [hHexLen])).trans hOut1
  have hStartTrunc : (qBv - 2#64).truncate 8 = BitVec.ofNat 8 (qBv.toNat - 2) := by
    rw [hsBvEq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  refine escapeDebug_blk17_ok hOutNw hOut2 ?_
  rw [hClzEq]
  change EscapeDebugRaw14Matches
    (spliceBytes (spliceBytes _ 12 1 [(qBv - 2#64).truncate 8]) 13 1 [10#8]) c flags
  rw [hStartTrunc]
  exact escapeDebugRaw14_of_hex hc hLen hEsc hNotAscii2

private theorem call_bool_callee
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {argVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {c : BitVec 32} {res : Bool} {P : SepProp}
    (hCall : (escapeDebugEnvCtx pl c).calls sym (ccId_gpr 1 1)
      { cc := ccId_gpr 1 1
        pre := fun args => match args with
          | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
          | _ => ⌜False⌝
        post := fun _ rets => match rets with
          | [.int .w64 ret] => ⌜ret = if res then 1#64 else 0#64⌝
          | _ => ⌜False⌝ })
    (hArg : ∃ a : BitVec 64, envGetList env [argVar] = [.int .w64 a] ∧ a.truncate 32 = c)
    (hc : c.toNat ≤ 0x10FFFF)
    (hCont : P ⊢ wpOps arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg ab onExit rest
      (.int .w64 (if res then 1#64 else 0#64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg ab onExit
      (.call sym (ccId_gpr 1 1) [argVar] :: rest) env k := by
  rcases hArg with ⟨a, hList, hTrunc⟩
  refine Entails.trans (Entails.of_eq (emp_sepConj P).symm) ?_
  have hPure : emp ⊢ (⌜a.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝ : SepProp) :=
    pure_intro ⟨hTrunc, hc⟩
  refine Entails.trans (sepConj_mono hPure (Entails.refl P)) ?_
  refine Entails.trans (sepConj_mono (Entails.of_eq (by
    change (match [Val.int .w64 a] with | [Val.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝ | _ => ⌜False⌝) = _
    rw [← hList])) (Entails.refl P)) ?_
  refine ProofLib.Arm64.V4.wpOps_cons_call_erased (envCtx := escapeDebugEnvCtx pl c) hCall ?_
  intro rets
  cases rets with
  | nil =>
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    exact pure_sepConj_elim_left False.elim
  | cons r0 rs =>
    cases r0 with
    | int w v =>
      cases w with
      | w64 =>
        cases rs with
        | nil =>
          refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
          refine pure_sepConj_elim_left fun hr0 => ?_
          subst hr0
          simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] using hCont
        | cons _ _ =>
          refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
          exact pure_sepConj_elim_left False.elim
      | _ =>
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        exact pure_sepConj_elim_left False.elim
    | _ =>
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      exact pure_sepConj_elim_left False.elim

private theorem step_simd_eval
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {r : RawId} {eff : RawEffect} {timing : RawTiming} {retTy : Ty}
    {argVars : List VarId} {outVal : Val} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hGe : 0x100 ≤ r)
    (hTab : arm64RawTable r = some (eff, timing, [retTy]))
    (hEval : arm64RawSimdEval r (envGetList env argVars) = some [outVal])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outVal :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw r argVars :: rest) env k :=
  wpOps_cons_simd_erased hTab
    (fun _ hRel => arm64RawRel_simd_eq_of_eval cfg hGe hRel hEval) hCont

private theorem escapeDebug_blk26_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {outPtr a1 : BitVec 64} {c flags : BitVec 32} {raw : List (BitVec 8)} {F : SepProp}
    (ha1 : a1.truncate 32 = c) (hc : c.toNat ≤ 0x10FFFF)
    (hOutNw : outPtr.toNat + 14 ≤ 2 ^ 64)
    (hCst80Nw : (pl.atomAddr cst16_off80AtomId).toNat + 16 ≤ 2 ^ 64)
    (hLen : raw.length = 14)
    (hNotAscii2 : (c.toNat == 0x00 || c.toNat == 0x09 || c.toNat == 0x0A || c.toNat == 0x0D ||
      c.toNat == 0x22 || c.toNat == 0x27 || c.toNat == 0x5C) = false)
    (hPrintIff : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat = charIsAssignedModel c.toNat) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
      ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
        (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
        (fun out _ => onExit out) 26 [.int .w64 outPtr, .int .w64 a1] := by
  wp_erased_enter
  wp_erased_pure
  refine call_bool_callee (res := charIsAssignedModel c.toNat)
    ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ ⟨c.zeroExtend 64, by rw [← ha1]; rfl, by
      apply BitVec.eq_of_toNat_eq; simp⟩ hc ?_
  wp_erased_pure
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_condBr_erased
  cases hA : charIsAssignedModel c.toNat
  · simp only [hA] at hPrintIff ⊢
    change (ptsTo outPtr .full raw ∗ _) ⊢
      wpBlockTerm _ _ _ _ _ _ _ _ _ 16 [.int .w64 (0#64 ||| (0#64 ||| outPtr)), .int .w64 (0#64 ||| (0#64 ||| a1))]
    rw [BitVec.zero_or, BitVec.zero_or, BitVec.zero_or, BitVec.zero_or]
    exact escapeDebug_blk16_ok ha1 hc hOutNw hCst80Nw hLen hPrintIff hNotAscii2
  · simp only [hA] at hPrintIff ⊢
    change (ptsTo outPtr .full raw ∗ _) ⊢
      wpBlockTerm _ _ _ _ _ _ _ _ _ 27 [.int .w64 (0#64 ||| (0#64 ||| outPtr)), .int .w64 (0#64 ||| (0#64 ||| a1))]
    rw [BitVec.zero_or, BitVec.zero_or, BitVec.zero_or, BitVec.zero_or]
    exact escapeDebug_blk27_ok ha1 hOutNw hLen hPrintIff

private theorem escapeDebug_blk34_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {outPtr a1 : BitVec 64} {c flags : BitVec 32} {raw : List (BitVec 8)} {F : SepProp}
    (ha1 : a1.truncate 32 = c) (hc : c.toNat ≤ 0x10FFFF)
    (hOutNw : outPtr.toNat + 14 ≤ 2 ^ 64)
    (hCst80Nw : (pl.atomAddr cst16_off80AtomId).toNat + 16 ≤ 2 ^ 64)
    (hLen : raw.length = 14)
    (hNotAscii2 : (c.toNat == 0x00 || c.toNat == 0x09 || c.toNat == 0x0A || c.toNat == 0x0D ||
      c.toNat == 0x22 || c.toNat == 0x27 || c.toNat == 0x5C) = false)
    (hPrintIff : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat =
      (!defIgnLookupModel c.toNat && !cfLookupModel c.toNat && charIsAssignedModel c.toNat)) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
      ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
        (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
        (fun out _ => onExit out) 34 [.int .w64 a1, .int .w64 outPtr, .int .w64 a1] := by
  have hZc : (c.zeroExtend 64).truncate 32 = c := by apply BitVec.eq_of_toNat_eq; simp
  wp_erased_enter
  wp_erased_pure
  refine call_bool_callee (res := defIgnLookupModel c.toNat)
    ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩ ⟨c.zeroExtend 64, by rw [← ha1]; rfl, hZc⟩ hc ?_
  wp_erased_pure
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_condBr_erased
  cases hD : defIgnLookupModel c.toNat
  · simp only [hD, Bool.not_false, Bool.true_and] at hPrintIff ⊢
    change (ptsTo outPtr .full raw ∗ _) ⊢
      wpBlockTerm _ _ _ _ _ _ _ _ _ 35 [.int .w64 (0#64 ||| a1), .int .w64 outPtr, .int .w64 a1]
    rw [BitVec.zero_or]
    wp_erased_enter
    wp_erased_pure
    refine call_bool_callee (res := cfLookupModel c.toNat)
      ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩ ⟨c.zeroExtend 64, by rw [← ha1]; rfl, hZc⟩ hc ?_
    wp_erased_pure
    dsimp only [wpOps]
    apply ProofLib.Arm64.V4.wpTerm_condBr_erased
    cases hCf : cfLookupModel c.toNat
    · simp only [hCf, Bool.not_false, Bool.true_and] at hPrintIff ⊢
      change (ptsTo outPtr .full raw ∗ _) ⊢
        wpBlockTerm _ _ _ _ _ _ _ _ _ 36 [.int .w64 (0#64 ||| outPtr), .int .w64 (0#64 ||| a1)]
      rw [BitVec.zero_or, BitVec.zero_or]
      wp_erased_enter
      dsimp only [wpOps]
      apply ProofLib.Arm64.V4.wpTerm_br_erased
      exact escapeDebug_blk26_ok ha1 hc hOutNw hCst80Nw hLen hNotAscii2 hPrintIff
    · simp only [hCf, Bool.not_true, Bool.false_and] at hPrintIff ⊢
      change (ptsTo outPtr .full raw ∗ _) ⊢
        wpBlockTerm _ _ _ _ _ _ _ _ _ 16 [.int .w64 (0#64 ||| outPtr), .int .w64 (0#64 ||| a1)]
      rw [BitVec.zero_or, BitVec.zero_or]
      exact escapeDebug_blk16_ok ha1 hc hOutNw hCst80Nw hLen hPrintIff hNotAscii2
  · simp only [hD, Bool.not_true, Bool.false_and] at hPrintIff ⊢
    change (ptsTo outPtr .full raw ∗ _) ⊢
      wpBlockTerm _ _ _ _ _ _ _ _ _ 16 [.int .w64 (0#64 ||| outPtr), .int .w64 (0#64 ||| a1)]
    rw [BitVec.zero_or, BitVec.zero_or]
    exact escapeDebug_blk16_ok ha1 hc hOutNw hCst80Nw hLen hPrintIff hNotAscii2

private theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a + 0#64 := by
  bv_solve

private theorem escapeDebug_blk14_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {outPtr a1 a2 : BitVec 64} {c flags : BitVec 32} {raw : List (BitVec 8)} {F : SepProp}
    (ha1 : a1.truncate 32 = c) (ha2 : a2.truncate 32 = flags) (hc : c.toNat ≤ 0x10FFFF)
    (hOutNw : outPtr.toNat + 14 ≤ 2 ^ 64)
    (hCst0Nw : (pl.atomAddr cst16_off0AtomId).toNat + 16 ≤ 2 ^ 64)
    (hCst10Nw : (pl.atomAddr cst16_off10AtomId).toNat + 16 ≤ 2 ^ 64)
    (hCst80Nw : (pl.atomAddr cst16_off80AtomId).toNat + 16 ≤ 2 ^ 64)
    (hLen : raw.length = 14)
    (hNotSpecial : c.toNat ≠ 0x00 ∧ c.toNat ≠ 0x09 ∧ c.toNat ≠ 0x0A ∧ c.toNat ≠ 0x0D ∧
      c.toNat ≠ 0x22 ∧ c.toNat ≠ 0x27 ∧ c.toNat ≠ 0x5C) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
      ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
      ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
      ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
        (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
        (fun out _ => onExit out) 14 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2] := by
  rcases hNotSpecial with ⟨h00, h09, h0a, h0d, h22, h27, h5c⟩
  have hNotAscii2 : (c.toNat == 0x00 || c.toNat == 0x09 || c.toNat == 0x0A || c.toNat == 0x0D ||
      c.toNat == 0x22 || c.toNat == 0x27 || c.toNat == 0x5C) = false := by
    simp [h00, h09, h0a, h0d, h22, h27, h5c]
  have hZc : (c.zeroExtend 64).truncate 32 = c := by apply BitVec.eq_of_toNat_eq; simp
  have hCst0Len : escapeDebugCst16Off0Bytes.length = 16 := rfl
  have hCst10Len : escapeDebugCst16Off10Bytes.length = 16 := rfl
  wp_erased_enter
  wp_erased_pure
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_condBr_erased
  have hAsciiIff : (c - 0x20#32).ult 0x5f#32 = true ↔ (0x20 ≤ c.toNat ∧ c.toNat < 0x7f) := by
    simpa using bv32_sub_ult_iff (c := c) (lo := 0x20#32) (len := 0x5f#32) (by decide)
  by_cases hAscii : 0x20 ≤ c.toNat ∧ c.toNat < 0x7f
  · have hCond : (a1.truncate 32 - 32#32).ult 95#32 = true := by rw [ha1]; exact hAsciiIff.mpr hAscii
    change (ptsTo outPtr .full raw ∗ _) ⊢
      if (a1.truncate 32 - 32#32).ult 95#32 = true then
        wpBlockTerm _ _ _ _ _ _ _ _ _ 20 [.int .w64 outPtr, .int .w64 a1]
      else _
    simp only [hCond, ↓reduceIte]
    have hPrint : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
        (escapeGraphemeFlag flags) c.toNat = true := by
      simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, h00, h09, h0a, h0d, h22, h27, h5c,
        hAscii.1, hAscii.2]
    exact escapeDebug_blk20_ok ha1 hOutNw hLen hPrint
  · have hCond : (a1.truncate 32 - 32#32).ult 95#32 = false := by
      cases h : (a1.truncate 32 - 32#32).ult 95#32
      · rfl
      · rw [ha1] at h; exact (hAscii (hAsciiIff.mp h)).elim
    change (ptsTo outPtr .full raw ∗ _) ⊢
      if (a1.truncate 32 - 32#32).ult 95#32 = true then _ else
        wpBlockTerm _ _ _ _ _ _ _ _ _ 15 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    -- Block 15: 4-lane SIMD range check
    wp_erased_enter
    wp_erased_pure
    -- dup v0.4s, w1 (5185)
    refine step_simd_eval (r := 5185) (outVal := .v128 (dup4s c)) (by decide) rfl
      (by change arm64RawSimdEval 5185 [.int .w64 a1] = _; rw [simdEval_dup4s, ha1]) ?_
    wp_erased_pure
    -- ldr q1, [cst16_off0]
    refine Entails.trans (Entails.of_eq (by sep_perm :
      _ = (ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
           (ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
            ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
            ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F)))) ?_
    refine load_single_off (off := 0) (by omega)
      (by change (pl.atomAddr cst16_off0AtomId &&& 18446744073709547520#64) +
            (pl.atomAddr cst16_off0AtomId &&& 4095#64) = _; exact bv64_page_add_lo12 _)
      (by simp [MemW.bytes]; omega) ?_
    rw [List.drop_zero, show escapeDebugCst16Off0Bytes.take MemW.w128.bytes = escapeDebugCst16Off0Bytes from rfl,
        decodeLE_w128_cst16_off0]
    wp_erased_pure
    -- add v0.4s, v0.4s, v1.4s (848)
    refine step_simd_eval (r := 848) (outVal := .v128 (add4s (dup4s c) escapeDebugCst16Off0Vec))
      (by decide) rfl (by exact simdEval_add4s _ _) ?_
    wp_erased_pure
    -- ldr q1, [cst16_off10]
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine load_single_off (off := 0) (by omega)
      (by change (pl.atomAddr cst16_off10AtomId &&& 18446744073709547520#64) +
            (pl.atomAddr cst16_off10AtomId &&& 4095#64) = _; exact bv64_page_add_lo12 _)
      (by simp [MemW.bytes]; omega) ?_
    rw [List.drop_zero, show escapeDebugCst16Off10Bytes.take MemW.w128.bytes = escapeDebugCst16Off10Bytes from rfl,
        decodeLE_w128_cst16_off10]
    -- cmhi v0.4s, v1.4s, v0.4s (966)
    refine step_simd_eval (r := 966)
      (outVal := .v128 (cmhi4s escapeDebugCst16Off10Vec (add4s (dup4s c) escapeDebugCst16Off0Vec)))
      (by decide) rfl (by exact simdEval_cmhi4s _ _) ?_
    -- umaxv s0, v0.4s (1994)
    refine step_simd_eval (r := 1994)
      (outVal := .v128 ((umaxv4s (cmhi4s escapeDebugCst16Off10Vec (add4s (dup4s c) escapeDebugCst16Off0Vec))).zeroExtend 128))
      (by decide) rfl (by exact simdEval_umaxv4s _) ?_
    rw [escapeDebugSimd_umaxv_eq c]
    -- fmov w8, s0 (272)
    refine step_simd_eval (r := 272)
      (outVal := .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 128 (if escapeDebugSimdRangeHit c.toNat then 0xffffffff#32 else 0#32)))))
      (by decide) rfl (by exact simdEval_fmovWFromS _) ?_
    wp_erased_pure
    dsimp only [wpOps]
    apply ProofLib.Arm64.V4.wpTerm_condBr_erased
    have hSimdHitDef : escapeDebugSimdRangeHit c.toNat =
        (decide (c.toNat < 0x20) || (decide (0x7f ≤ c.toNat) && decide (c.toNat < 0xa0)) ||
         (decide (0xe000 ≤ c.toNat) && decide (c.toNat < 0xf900)) ||
         (decide (0xf0000 ≤ c.toNat) && decide (c.toNat < 0xffffe))) := rfl
    have hNonAsciiBase : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
        (escapeGraphemeFlag flags) c.toNat =
        escapeDebugNonAsciiPrintable (escapeGraphemeFlag flags) c.toNat := by
      unfold escapeDebugIsPrintable escapeDebugIsPrintablePure
      simp [h00, h09, h0a, h0d, h22, h27, h5c, hAscii]
    -- Re-pack spatial context back to standard order
    refine Entails.trans (Entails.of_eq (by sep_perm :
      _ = (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
           ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
           (ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
            ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗ F)))) ?_
    cases hHit : escapeDebugSimdRangeHit c.toNat
    · -- No SIMD hit → Block 23
      change (ptsTo outPtr .full raw ∗ _) ⊢
        wpBlockTerm _ _ _ _ _ _ _ _ _ 23 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
      have hNo4 : ¬(c.toNat < 0x20) ∧ ¬(0x7f ≤ c.toNat ∧ c.toNat < 0xa0) ∧
          ¬(0xe000 ≤ c.toNat ∧ c.toNat < 0xf900) ∧ ¬(0xf0000 ≤ c.toNat ∧ c.toNat < 0xffffe) := by
        rw [hSimdHitDef] at hHit
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hHit
        exact ⟨hHit.1.1.1, fun h => hHit.1.1.2.elim (· h.1) (· h.2),
          fun h => hHit.1.2.elim (· h.1) (· h.2), fun h => hHit.2.elim (· h.1) (· h.2)⟩
      have hGeA0 : 0xa0 ≤ c.toNat := by omega
      -- Block 23: c == 0x20 (false since c ≥ 0xa0) → Block 24
      wp_erased_enter
      wp_erased_pure
      dsimp only [wpOps]
      apply ProofLib.Arm64.V4.wpTerm_condBr_erased
      have hNe20 : (a1.truncate 32 == 32#32) = false := by
        rw [ha1]; simp only [beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      change (ptsTo outPtr .full raw ∗ _) ⊢
        if (a1.truncate 32 == 32#32) = true then _ else
          wpBlockTerm _ _ _ _ _ _ _ _ _ 24 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
      simp only [hNe20, Bool.false_eq_true, ↓reduceIte]
      -- Block 24: (c - 0x100000) < 0xfffe → blk16 else blk25
      wp_erased_enter
      wp_erased_pure
      dsimp only [wpOps]
      apply ProofLib.Arm64.V4.wpTerm_condBr_erased
      have hPuaIff : (c - 0x100000#32).ult 0xfffe#32 = true ↔ (0x100000 ≤ c.toNat ∧ c.toNat < 0x10fffe) := by
        simpa using bv32_sub_ult_iff (c := c) (lo := 0x100000#32) (len := 0xfffe#32) (by decide)
      by_cases hPua : 0x100000 ≤ c.toNat ∧ c.toNat < 0x10fffe
      · have hCondPua : (a1.truncate 32 - 1048576#32).ult 65534#32 = true := by
          rw [ha1]; exact hPuaIff.mpr hPua
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (a1.truncate 32 - 1048576#32).ult 65534#32 = true then
            wpBlockTerm _ _ _ _ _ _ _ _ _ 16 [.int .w64 outPtr, .int .w64 a1]
          else _
        simp only [hCondPua, ↓reduceIte]
        have hEscPua : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
            (escapeGraphemeFlag flags) c.toNat = false := by
          rw [hNonAsciiBase]
          unfold escapeDebugNonAsciiPrintable escapeDebugNonAsciiPrintablePure
          have h1 : ¬(c.toNat < 0x20) := by omega
          have h2 : ¬(0x7f ≤ c.toNat ∧ c.toNat < 0xa0) := by omega
          have h3 : ¬(0xe000 ≤ c.toNat ∧ c.toNat < 0xf900) := by omega
          have h4 : ¬(0xf0000 ≤ c.toNat ∧ c.toNat < 0xffffe) := by omega
          have h5 : c.toNat ≠ 0x20 := by omega
          simp [h1, h2, h3, h4, h5, hPua.1, hPua.2]
        exact escapeDebug_blk16_ok ha1 hc hOutNw hCst80Nw hLen hEscPua hNotAscii2
      · have hCondPua : (a1.truncate 32 - 1048576#32).ult 65534#32 = false := by
          cases h : (a1.truncate 32 - 1048576#32).ult 65534#32
          · rfl
          · rw [ha1] at h; exact (hPua (hPuaIff.mp h)).elim
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (a1.truncate 32 - 1048576#32).ult 65534#32 = true then _ else
            wpBlockTerm _ _ _ _ _ _ _ _ _ 25 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
        simp only [hCondPua, Bool.false_eq_true, ↓reduceIte]
        -- Helper: reduce escapeDebugIsPrintable past the first 7 checks (since c ≥ 0xa0, not PUA)
        have hAfter85 : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
            (escapeGraphemeFlag flags) c.toNat =
            if rustWhiteSpaceNonAscii c.toNat then false
            else if 0x2ff < c.toNat then
              if escapeGraphemeFlag flags && graphemeLookupModel c.toNat then false
              else !defIgnLookupModel c.toNat && !cfLookupModel c.toNat && charIsAssignedModel c.toNat
            else if c.toNat ≤ 0xac then charIsAssignedModel c.toNat
            else !defIgnLookupModel c.toNat && !cfLookupModel c.toNat && charIsAssignedModel c.toNat := by
          rw [hNonAsciiBase]
          unfold escapeDebugNonAsciiPrintable escapeDebugNonAsciiPrintablePure
          have h1 : ¬(c.toNat < 0x20) := by omega
          have h2 : ¬(0x7f ≤ c.toNat ∧ c.toNat < 0xa0) := by omega
          have h3 : ¬(0xe000 ≤ c.toNat ∧ c.toNat < 0xf900) := by omega
          have h4 : ¬(0xf0000 ≤ c.toNat ∧ c.toNat < 0xffffe) := by omega
          have h5 : c.toNat ≠ 0x20 := by omega
          have h7 : ¬(c.toNat < 0x85) := by omega
          simp only [h1, h2, h3, h4, h5, hPua, h7, ↓reduceIte, beq_iff_eq, Bool.and_eq_true,
            decide_eq_true_eq]
          cases rustWhiteSpaceNonAscii c.toNat <;> cases escapeGraphemeFlag flags <;>
            cases graphemeLookupModel c.toNat <;> cases defIgnLookupModel c.toNat <;>
            cases cfLookupModel c.toNat <;>
            simp [charIsAssignedModel, charIsAssignedPure]
        -- Block 25: c ≥ 0x85 → Block 28
        wp_erased_enter
        wp_erased_pure
        dsimp only [wpOps]
        apply ProofLib.Arm64.V4.wpTerm_condBr_erased
        have hUge85 : (133#32).ule (a1.truncate 32) = true := by
          rw [ha1]; simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (133#32).ule (a1.truncate 32) = true then
            wpBlockTerm _ _ _ _ _ _ _ _ _ 28 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
          else _
        simp only [hUge85, ↓reduceIte]
        -- Block 28: call white_space::lookup (sym 4)
        wp_erased_enter
        wp_erased_pure
        refine call_bool_callee (res := rustWhiteSpaceNonAscii c.toNat)
          ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ ⟨c.zeroExtend 64, by rw [← ha1]; rfl, hZc⟩ hc ?_
        wp_erased_pure
        dsimp only [wpOps]
        apply ProofLib.Arm64.V4.wpTerm_condBr_erased
        cases hWs : rustWhiteSpaceNonAscii c.toNat
        · simp only [hWs, Bool.false_eq_true, ↓reduceIte] at hAfter85 ⊢
          change (ptsTo outPtr .full raw ∗ _) ⊢
            wpBlockTerm _ _ _ _ _ _ _ _ _ 29
              [.int .w64 (0#64 ||| (0#64 ||| outPtr)), .int .w64 (0#64 ||| (0#64 ||| a1)),
               .int .w64 (0#64 ||| outPtr), .int .w64 (0#64 ||| a1),
               .int .w64 ((a2.truncate 32).zeroExtend 64)]
          simp only [BitVec.zero_or]
          -- Helper for Block 33 (c ≤ 0xac → blk26 else blk34)
          have hBlk33 :
              (escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
                (escapeGraphemeFlag flags) c.toNat =
                if c.toNat ≤ 0xac then charIsAssignedModel c.toNat
                else !defIgnLookupModel c.toNat && !cfLookupModel c.toNat && charIsAssignedModel c.toNat) →
              (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
                ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
                (ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
                 ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗ F)) ⊢
                wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
                  (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
                  (fun out _ => onExit out) 33 [.int .w64 outPtr, .int .w64 a1, .int .w64 outPtr, .int .w64 a1] := by
            intro hP33
            wp_erased_enter
            wp_erased_pure
            dsimp only [wpOps]
            apply ProofLib.Arm64.V4.wpTerm_condBr_erased
            by_cases hLeAc : c.toNat ≤ 0xac
            · have hC33 : (a1.truncate 32).ule 172#32 = true := by
                rw [ha1]; simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
              change (ptsTo outPtr .full raw ∗ _) ⊢
                if (a1.truncate 32).ule 172#32 = true then
                  wpBlockTerm _ _ _ _ _ _ _ _ _ 26 [.int .w64 outPtr, .int .w64 a1]
                else _
              simp only [hC33, ↓reduceIte]
              simp only [hLeAc, ↓reduceIte] at hP33
              exact escapeDebug_blk26_ok ha1 hc hOutNw hCst80Nw hLen hNotAscii2 hP33
            · have hC33 : (a1.truncate 32).ule 172#32 = false := by
                rw [ha1]; simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
              change (ptsTo outPtr .full raw ∗ _) ⊢
                if (a1.truncate 32).ule 172#32 = true then _ else
                  wpBlockTerm _ _ _ _ _ _ _ _ _ 34 [.int .w64 a1, .int .w64 outPtr, .int .w64 a1]
              simp only [hC33, Bool.false_eq_true, ↓reduceIte]
              simp only [hLeAc, ↓reduceIte] at hP33
              exact escapeDebug_blk34_ok ha1 hc hOutNw hCst80Nw hLen hNotAscii2 hP33
          -- Block 29: c < 0x300 → blk33 else blk30
          wp_erased_enter
          wp_erased_pure
          dsimp only [wpOps]
          apply ProofLib.Arm64.V4.wpTerm_condBr_erased
          by_cases hLt300 : c.toNat < 0x300
          · have hC29 : (a1.truncate 32).ult 768#32 = true := by
              rw [ha1]; simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
            change (ptsTo outPtr .full raw ∗ _) ⊢
              if (a1.truncate 32).ult 768#32 = true then
                wpBlockTerm _ _ _ _ _ _ _ _ _ 33 [.int .w64 outPtr, .int .w64 a1, .int .w64 outPtr, .int .w64 a1]
              else _
            simp only [hC29, ↓reduceIte]
            have hNotGt : ¬(0x2ff < c.toNat) := by omega
            simp only [hNotGt, ↓reduceIte] at hAfter85
            exact hBlk33 hAfter85
          · have hC29 : (a1.truncate 32).ult 768#32 = false := by
              rw [ha1]; simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
            change (ptsTo outPtr .full raw ∗ _) ⊢
              if (a1.truncate 32).ult 768#32 = true then _ else
                wpBlockTerm _ _ _ _ _ _ _ _ _ 30
                  [.int .w64 outPtr, .int .w64 a1, .int .w64 outPtr, .int .w64 a1,
                   .int .w64 ((a2.truncate 32).zeroExtend 64)]
            simp only [hC29, Bool.false_eq_true, ↓reduceIte]
            have hGt2ff : 0x2ff < c.toNat := by omega
            simp only [hGt2ff, ↓reduceIte] at hAfter85
            -- Block 30: (w21 &&& 1) == 0 → blk33 else blk31
            wp_erased_enter
            wp_erased_pure
            dsimp only [wpOps]
            apply ProofLib.Arm64.V4.wpTerm_condBr_erased
            have hFlagEq : ((a2.truncate 32).zeroExtend 64 &&& 1#64 == 0#64) = !(escapeGraphemeFlag flags) := by
              rw [ha2]; unfold escapeGraphemeFlag; bv_solve
            cases hGrFlag : escapeGraphemeFlag flags
            · simp only [hGrFlag, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hAfter85 hFlagEq
              change (ptsTo outPtr .full raw ∗ _) ⊢
                if ((a2.truncate 32).zeroExtend 64 &&& 1#64 == 0#64) = true then
                  wpBlockTerm _ _ _ _ _ _ _ _ _ 33 [.int .w64 outPtr, .int .w64 a1, .int .w64 outPtr, .int .w64 a1]
                else _
              simp only [hFlagEq, Bool.not_false, ↓reduceIte]
              exact hBlk33 (by rw [hGrFlag, ite_eq_right (by omega : ¬(c.toNat ≤ 0xac))]; exact hAfter85)
            · simp only [hGrFlag, Bool.true_and] at hAfter85 hFlagEq
              change (ptsTo outPtr .full raw ∗ _) ⊢
                if ((a2.truncate 32).zeroExtend 64 &&& 1#64 == 0#64) = true then _ else
                  wpBlockTerm _ _ _ _ _ _ _ _ _ 31 [.int .w64 a1, .int .w64 outPtr, .int .w64 a1]
              simp only [hFlagEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              -- Block 31: call grapheme_extend::lookup_slow (sym 5)
              wp_erased_enter
              wp_erased_pure
              refine call_bool_callee (res := graphemeLookupModel c.toNat)
                ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ ⟨c.zeroExtend 64, by rw [← ha1]; rfl, hZc⟩ hc ?_
              wp_erased_pure
              dsimp only [wpOps]
              apply ProofLib.Arm64.V4.wpTerm_condBr_erased
              cases hGr : graphemeLookupModel c.toNat
              · simp only [hGr, Bool.false_eq_true, ↓reduceIte] at hAfter85 ⊢
                change (ptsTo outPtr .full raw ∗ _) ⊢
                  wpBlockTerm _ _ _ _ _ _ _ _ _ 32 [.int .w64 (0#64 ||| a1), .int .w64 outPtr, .int .w64 a1]
                rw [BitVec.zero_or]
                wp_erased_enter
                dsimp only [wpOps]
                apply ProofLib.Arm64.V4.wpTerm_br_erased
                exact escapeDebug_blk34_ok ha1 hc hOutNw hCst80Nw hLen hNotAscii2 (by rw [hGrFlag]; exact hAfter85)
              · simp only [hGr, ↓reduceIte] at hAfter85 ⊢
                change (ptsTo outPtr .full raw ∗ _) ⊢
                  wpBlockTerm _ _ _ _ _ _ _ _ _ 16 [.int .w64 (0#64 ||| outPtr), .int .w64 (0#64 ||| a1)]
                rw [BitVec.zero_or, BitVec.zero_or]
                exact escapeDebug_blk16_ok ha1 hc hOutNw hCst80Nw hLen (by rw [hGrFlag]; exact hAfter85) hNotAscii2
        · simp only [hWs, ↓reduceIte] at hAfter85 ⊢
          change (ptsTo outPtr .full raw ∗ _) ⊢
            wpBlockTerm _ _ _ _ _ _ _ _ _ 16 [.int .w64 (0#64 ||| (0#64 ||| outPtr)), .int .w64 (0#64 ||| (0#64 ||| a1))]
          simp only [BitVec.zero_or]
          exact escapeDebug_blk16_ok ha1 hc hOutNw hCst80Nw hLen hAfter85 hNotAscii2
    · -- SIMD hit → Block 16
      change (ptsTo outPtr .full raw ∗ _) ⊢
        wpBlockTerm _ _ _ _ _ _ _ _ _ 16 [.int .w64 outPtr, .int .w64 a1]
      have hEscSimd : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
          (escapeGraphemeFlag flags) c.toNat = false := by
        rw [hNonAsciiBase]
        unfold escapeDebugNonAsciiPrintable escapeDebugNonAsciiPrintablePure
        rw [hSimdHitDef] at hHit
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hHit
        rcases hHit with ((h1 | h2) | h3) | h4
        · simp [h1]
        · have : ¬(c.toNat < 0x20) := by omega
          simp [this, h2.1, h2.2]
        · have : ¬(c.toNat < 0x20) := by omega
          have : ¬(0x7f ≤ c.toNat ∧ c.toNat < 0xa0) := by omega
          simp_all
        · have : ¬(c.toNat < 0x20) := by omega
          have : ¬(0x7f ≤ c.toNat ∧ c.toNat < 0xa0) := by omega
          have : ¬(0xe000 ≤ c.toNat ∧ c.toNat < 0xf900) := by omega
          simp_all
      exact escapeDebug_blk16_ok ha1 hc hOutNw hCst80Nw hLen hEscSimd hNotAscii2

private theorem bv32_sle_iff_of_le_max {c : BitVec 32} (hc : c.toNat ≤ 0x10FFFF) (k : Nat)
    (hk : k < 0x80000000) :
    c.sle (BitVec.ofNat 32 k) = true ↔ c.toNat ≤ k := by
  simp only [BitVec.sle, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  have h1 : 2 * c.toNat < 2 ^ 32 := by omega
  have h2 : 2 * k < 2 ^ 32 := by omega
  simp only [h1, h2, ↓reduceIte]; omega

private theorem bv32_slt_iff_of_le_max {c : BitVec 32} (hc : c.toNat ≤ 0x10FFFF) (k : Nat)
    (hk : k < 0x80000000) :
    (BitVec.ofNat 32 k).slt c = true ↔ k < c.toNat := by
  simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  have h1 : 2 * c.toNat < 2 ^ 32 := by omega
  have h2 : 2 * k < 2 ^ 32 := by omega
  simp only [h1, h2, ↓reduceIte]; omega

private theorem escapeDebug_blk0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {outPtr a1 a2 : BitVec 64} {c flags : BitVec 32} {raw : List (BitVec 8)} {F : SepProp}
    (ha1 : a1.truncate 32 = c) (ha2 : a2.truncate 32 = flags) (hc : c.toNat ≤ 0x10FFFF)
    (hOutNw : outPtr.toNat + 14 ≤ 2 ^ 64)
    (hCst0Nw : (pl.atomAddr cst16_off0AtomId).toNat + 16 ≤ 2 ^ 64)
    (hCst10Nw : (pl.atomAddr cst16_off10AtomId).toNat + 16 ≤ 2 ^ 64)
    (hCst80Nw : (pl.atomAddr cst16_off80AtomId).toNat + 16 ≤ 2 ^ 64)
    (hLen : raw.length = 14) :
    (ptsTo outPtr .full raw ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
      ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
      ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
      ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (escapeDebugEnvCtx pl c) cfg charEscapeDebugExt_l2 ab
        (escapeDebugPost outPtr c flags ab) (escapeDebugPost outPtr c flags ab)
        (fun out _ => onExit out) 0 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2] := by
  have hAscii2Finish : ∀ {b1 : BitVec 8}
      (hEsc : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
        (escapeGraphemeFlag flags) c.toNat = false)
      (hStart : escapeDebugStartPos c = 0)
      (hBytes : escapeDebugAsciiBytes c.toNat = [0x5c#8, b1]),
      (ptsTo outPtr .full (spliceBytes (spliceBytes (spliceBytes raw 0 2 [0x5c#8, b1]) 2 8 (Arm64.leBytes64 0#64)) 12 2 [0#8, 2#8]) ∗
        allocaRes charEscapeDebugExt_l2.allocas ab ∗
        ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
        ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
        ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ F) ⊢
        escapeDebugPost outPtr c flags ab [] := by
    intro b1 hEsc hStart hBytes
    have hL1 : (spliceBytes raw 0 2 [0x5c#8, b1]).length = 14 :=
      (spliceBytes_length raw 0 2 _ (by omega) rfl).trans hLen
    have hL2 : (spliceBytes (spliceBytes raw 0 2 [0x5c#8, b1]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
      (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hL1
    rw [splice_out14_tail16 _ hL2]
    exact finish_escapeDebugPost (escapeDebugRaw14_of_ascii2 hLen hEsc hStart hBytes)
  -- Block 0: c <=s 12 → blk6 else blk1
  wp_erased_enter
  wp_erased_pure
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_condBr_erased
  by_cases hLe12 : c.toNat ≤ 12
  · have hC0 : (a1.truncate 32).sle 12#32 = true := by
      rw [ha1]; exact (bv32_sle_iff_of_le_max hc 12 (by decide)).mpr hLe12
    change (ptsTo outPtr .full raw ∗ _) ⊢
      if (a1.truncate 32).sle 12#32 = true then
        wpBlockTerm _ _ _ _ _ _ _ _ _ 6 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
      else _
    simp only [hC0, ↓reduceIte]
    -- Block 6: c == 0 → blk13 (\0) else blk7
    wp_erased_enter
    wp_erased_pure
    dsimp only [wpOps]
    apply ProofLib.Arm64.V4.wpTerm_condBr_erased
    by_cases hEq0 : c.toNat = 0
    · have hC6 : (a1.truncate 32 == 0#32) = true := by
        rw [ha1]; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hEq0]
      change (ptsTo outPtr .full raw ∗ _) ⊢
        if (a1.truncate 32 == 0#32) = true then
          wpBlockTerm _ _ _ _ _ _ _ _ _ 13 [.int .w64 outPtr]
        else _
      simp only [hC6, ↓reduceIte]
      wp_erased_enter; wp_erased_pure
      refine store_single_off (off := 0) (n := 2) (v := [0x5c#8, 0x30#8]) rfl (by omega)
        (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
      have hL1 : (spliceBytes raw 0 2 [0x5c#8, 0x30#8]).length = 14 :=
        (spliceBytes_length raw 0 2 _ (by omega) rfl).trans hLen
      refine store_single_off (off := 2) (n := 8) (v := Arm64.leBytes64 0#64) rfl (by omega) rfl
        (by omega) (by simp [Val.encodeLE]) ?_
      have hL2 : (spliceBytes (spliceBytes raw 0 2 [0x5c#8, 0x30#8]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
        (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hL1
      wp_erased_pure
      refine store_single_off (off := 12) (n := 2) (v := [0#8, 2#8]) rfl (by omega) rfl
        (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
      dsimp only [wpOps]; apply ProofLib.Arm64.V4.wpTerm_ret_erased
      exact hAscii2Finish (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq0])
        (by simp [escapeDebugStartPos, hEq0]) (by simp [escapeDebugAsciiBytes, hEq0])
    · have hC6 : (a1.truncate 32 == 0#32) = false := by
        rw [ha1]; simp only [beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      change (ptsTo outPtr .full raw ∗ _) ⊢
        if (a1.truncate 32 == 0#32) = true then _ else
          wpBlockTerm _ _ _ _ _ _ _ _ _ 7 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
      simp only [hC6, Bool.false_eq_true, ↓reduceIte]
      -- Block 7: c == 9 → blk21 (\t) else blk8
      wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
      apply ProofLib.Arm64.V4.wpTerm_condBr_erased
      by_cases hEq9 : c.toNat = 9
      · have hC7 : (a1.truncate 32 == 9#32) = true := by
          rw [ha1]; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hEq9]
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (a1.truncate 32 == 9#32) = true then
            wpBlockTerm _ _ _ _ _ _ _ _ _ 21 [.int .w64 outPtr]
          else _
        simp only [hC7, ↓reduceIte]
        wp_erased_enter; wp_erased_pure
        refine store_single_off (off := 0) (n := 2) (v := [0x5c#8, 0x74#8]) rfl (by omega)
          (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
        have hL1 : (spliceBytes raw 0 2 [0x5c#8, 0x74#8]).length = 14 :=
          (spliceBytes_length raw 0 2 _ (by omega) rfl).trans hLen
        refine store_single_off (off := 2) (n := 8) (v := Arm64.leBytes64 0#64) rfl (by omega) rfl
          (by omega) (by simp [Val.encodeLE]) ?_
        have hL2 : (spliceBytes (spliceBytes raw 0 2 [0x5c#8, 0x74#8]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
          (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hL1
        wp_erased_pure
        refine store_single_off (off := 12) (n := 2) (v := [0#8, 2#8]) rfl (by omega) rfl
          (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
        dsimp only [wpOps]; apply ProofLib.Arm64.V4.wpTerm_ret_erased
        exact hAscii2Finish (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq9])
          (by simp [escapeDebugStartPos, hEq9]) (by simp [escapeDebugAsciiBytes, hEq9])
      · have hC7 : (a1.truncate 32 == 9#32) = false := by
          rw [ha1]; simp only [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (a1.truncate 32 == 9#32) = true then _ else
            wpBlockTerm _ _ _ _ _ _ _ _ _ 8 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
        simp only [hC7, Bool.false_eq_true, ↓reduceIte]
        -- Block 8: c != 10 → blk14 else blk9 (\n)
        wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
        apply ProofLib.Arm64.V4.wpTerm_condBr_erased
        by_cases hEq10 : c.toNat = 10
        · have hC8 : (a1.truncate 32 != 10#32) = false := by
            rw [ha1]; simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hEq10]
          change (ptsTo outPtr .full raw ∗ _) ⊢
            if (a1.truncate 32 != 10#32) = true then _ else
              wpBlockTerm _ _ _ _ _ _ _ _ _ 9 [.int .w64 outPtr]
          simp only [hC8, Bool.false_eq_true, ↓reduceIte]
          wp_erased_enter; wp_erased_pure
          refine store_single_off (off := 0) (n := 2) (v := [0x5c#8, 0x6e#8]) rfl (by omega)
            (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
          have hL1 : (spliceBytes raw 0 2 [0x5c#8, 0x6e#8]).length = 14 :=
            (spliceBytes_length raw 0 2 _ (by omega) rfl).trans hLen
          refine store_single_off (off := 2) (n := 8) (v := Arm64.leBytes64 0#64) rfl (by omega) rfl
            (by omega) (by simp [Val.encodeLE]) ?_
          have hL2 : (spliceBytes (spliceBytes raw 0 2 [0x5c#8, 0x6e#8]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
            (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hL1
          wp_erased_pure
          refine store_single_off (off := 12) (n := 2) (v := [0#8, 2#8]) rfl (by omega) rfl
            (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
          dsimp only [wpOps]; apply ProofLib.Arm64.V4.wpTerm_ret_erased
          exact hAscii2Finish (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq10])
            (by simp [escapeDebugStartPos, hEq10]) (by simp [escapeDebugAsciiBytes, hEq10])
        · have hC8 : (a1.truncate 32 != 10#32) = true := by
            rw [ha1]; simp only [bne_iff_ne]
            intro h; have := congrArg BitVec.toNat h; simp at this; omega
          change (ptsTo outPtr .full raw ∗ _) ⊢
            if (a1.truncate 32 != 10#32) = true then
              wpBlockTerm _ _ _ _ _ _ _ _ _ 14 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
            else _
          simp only [hC8, ↓reduceIte]
          exact escapeDebug_blk14_ok ha1 ha2 hc hOutNw hCst0Nw hCst10Nw hCst80Nw hLen
            ⟨hEq0, hEq9, hEq10, by omega, by omega, by omega, by omega⟩
  · -- c > 12 → Block 1: c >s 38 → blk10 else blk2
    have hC0 : (a1.truncate 32).sle 12#32 = false := by
      cases h : (a1.truncate 32).sle 12#32
      · rfl
      · rw [ha1] at h; exact (hLe12 ((bv32_sle_iff_of_le_max hc 12 (by decide)).mp h)).elim
    change (ptsTo outPtr .full raw ∗ _) ⊢
      if (a1.truncate 32).sle 12#32 = true then _ else
        wpBlockTerm _ _ _ _ _ _ _ _ _ 1 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
    simp only [hC0, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
    apply ProofLib.Arm64.V4.wpTerm_condBr_erased
    by_cases hGt38 : 38 < c.toNat
    · have hC1 : (38#32).slt (a1.truncate 32) = true := by
        rw [ha1]; exact (bv32_slt_iff_of_le_max hc 38 (by decide)).mpr hGt38
      change (ptsTo outPtr .full raw ∗ _) ⊢
        if (38#32).slt (a1.truncate 32) = true then
          wpBlockTerm _ _ _ _ _ _ _ _ _ 10 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
        else _
      simp only [hC1, ↓reduceIte]
      -- Block 10: c == 39 ('\'') → blk19 else blk11
      wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
      apply ProofLib.Arm64.V4.wpTerm_condBr_erased
      by_cases hEq39 : c.toNat = 39
      · have hC10 : (a1.truncate 32 == 39#32) = true := by
          rw [ha1]; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hEq39]
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (a1.truncate 32 == 39#32) = true then
            wpBlockTerm _ _ _ _ _ _ _ _ _ 19 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
          else _
        simp only [hC10, ↓reduceIte]
        -- Block 19: tbnz w2, #8 → blk22 (\') else blk20 (printable)
        wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
        apply ProofLib.Arm64.V4.wpTerm_condBr_erased
        have hSglEq : (a2 &&& 256#64 != 0#64) = escapeSingleFlag flags := by
          unfold escapeSingleFlag; rw [← ha2]; bv_solve
        cases hSgl : escapeSingleFlag flags
        · change (ptsTo outPtr .full raw ∗ _) ⊢
            if (a2 &&& 256#64 != 0#64) = true then _ else
              wpBlockTerm _ _ _ _ _ _ _ _ _ 20 [.int .w64 outPtr, .int .w64 a1]
          rw [hSglEq, hSgl]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact escapeDebug_blk20_ok ha1 hOutNw hLen
            (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq39, hSgl])
        · change (ptsTo outPtr .full raw ∗ _) ⊢
            if (a2 &&& 256#64 != 0#64) = true then
              wpBlockTerm _ _ _ _ _ _ _ _ _ 22 [.int .w64 outPtr]
            else _
          rw [hSglEq, hSgl]; simp only [↓reduceIte]
          wp_erased_enter; wp_erased_pure
          refine store_single_off (off := 0) (n := 2) (v := [0x5c#8, 0x27#8]) rfl (by omega)
            (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
          have hL1 : (spliceBytes raw 0 2 [0x5c#8, 0x27#8]).length = 14 :=
            (spliceBytes_length raw 0 2 _ (by omega) rfl).trans hLen
          refine store_single_off (off := 2) (n := 8) (v := Arm64.leBytes64 0#64) rfl (by omega) rfl
            (by omega) (by simp [Val.encodeLE]) ?_
          have hL2 : (spliceBytes (spliceBytes raw 0 2 [0x5c#8, 0x27#8]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
            (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hL1
          wp_erased_pure
          refine store_single_off (off := 12) (n := 2) (v := [0#8, 2#8]) rfl (by omega) rfl
            (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
          dsimp only [wpOps]; apply ProofLib.Arm64.V4.wpTerm_ret_erased
          exact hAscii2Finish (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq39, hSgl])
            (by simp [escapeDebugStartPos, hEq39]) (by simp [escapeDebugAsciiBytes, hEq39])
      · have hC10 : (a1.truncate 32 == 39#32) = false := by
          rw [ha1]; simp only [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (a1.truncate 32 == 39#32) = true then _ else
            wpBlockTerm _ _ _ _ _ _ _ _ _ 11 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
        simp only [hC10, Bool.false_eq_true, ↓reduceIte]
        -- Block 11: c != 92 ('\\') → blk14 else blk12 (\\)
        wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
        apply ProofLib.Arm64.V4.wpTerm_condBr_erased
        by_cases hEq92 : c.toNat = 92
        · have hC11 : (a1.truncate 32 != 92#32) = false := by
            rw [ha1]; simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hEq92]
          change (ptsTo outPtr .full raw ∗ _) ⊢
            if (a1.truncate 32 != 92#32) = true then _ else
              wpBlockTerm _ _ _ _ _ _ _ _ _ 12 [.int .w64 outPtr]
          simp only [hC11, Bool.false_eq_true, ↓reduceIte]
          wp_erased_enter; wp_erased_pure
          refine store_single_off (off := 0) (n := 2) (v := [0x5c#8, 0x5c#8]) rfl (by omega)
            (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
          have hL1 : (spliceBytes raw 0 2 [0x5c#8, 0x5c#8]).length = 14 :=
            (spliceBytes_length raw 0 2 _ (by omega) rfl).trans hLen
          refine store_single_off (off := 2) (n := 8) (v := Arm64.leBytes64 0#64) rfl (by omega) rfl
            (by omega) (by simp [Val.encodeLE]) ?_
          have hL2 : (spliceBytes (spliceBytes raw 0 2 [0x5c#8, 0x5c#8]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
            (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hL1
          wp_erased_pure
          refine store_single_off (off := 12) (n := 2) (v := [0#8, 2#8]) rfl (by omega) rfl
            (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
          dsimp only [wpOps]; apply ProofLib.Arm64.V4.wpTerm_ret_erased
          exact hAscii2Finish (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq92])
            (by simp [escapeDebugStartPos, hEq92]) (by simp [escapeDebugAsciiBytes, hEq92])
        · have hC11 : (a1.truncate 32 != 92#32) = true := by
            rw [ha1]; simp only [bne_iff_ne]
            intro h; have := congrArg BitVec.toNat h; simp at this; omega
          change (ptsTo outPtr .full raw ∗ _) ⊢
            if (a1.truncate 32 != 92#32) = true then
              wpBlockTerm _ _ _ _ _ _ _ _ _ 14 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
            else _
          simp only [hC11, ↓reduceIte]
          exact escapeDebug_blk14_ok ha1 ha2 hc hOutNw hCst0Nw hCst10Nw hCst80Nw hLen
            ⟨by omega, by omega, by omega, by omega, by omega, hEq39, hEq92⟩
    · -- 13 ≤ c ≤ 38 → Block 2: c == 13 ('\r') → blk18 else blk3
      have hC1 : (38#32).slt (a1.truncate 32) = false := by
        cases h : (38#32).slt (a1.truncate 32)
        · rfl
        · rw [ha1] at h; exact (hGt38 ((bv32_slt_iff_of_le_max hc 38 (by decide)).mp h)).elim
      change (ptsTo outPtr .full raw ∗ _) ⊢
        if (38#32).slt (a1.truncate 32) = true then _ else
          wpBlockTerm _ _ _ _ _ _ _ _ _ 2 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
      simp only [hC1, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
      apply ProofLib.Arm64.V4.wpTerm_condBr_erased
      by_cases hEq13 : c.toNat = 13
      · have hC2 : (a1.truncate 32 == 13#32) = true := by
          rw [ha1]; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hEq13]
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (a1.truncate 32 == 13#32) = true then
            wpBlockTerm _ _ _ _ _ _ _ _ _ 18 [.int .w64 outPtr]
          else _
        simp only [hC2, ↓reduceIte]
        wp_erased_enter; wp_erased_pure
        refine store_single_off (off := 0) (n := 2) (v := [0x5c#8, 0x72#8]) rfl (by omega)
          (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
        have hL1 : (spliceBytes raw 0 2 [0x5c#8, 0x72#8]).length = 14 :=
          (spliceBytes_length raw 0 2 _ (by omega) rfl).trans hLen
        refine store_single_off (off := 2) (n := 8) (v := Arm64.leBytes64 0#64) rfl (by omega) rfl
          (by omega) (by simp [Val.encodeLE]) ?_
        have hL2 : (spliceBytes (spliceBytes raw 0 2 [0x5c#8, 0x72#8]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
          (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hL1
        wp_erased_pure
        refine store_single_off (off := 12) (n := 2) (v := [0#8, 2#8]) rfl (by omega) rfl
          (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
        dsimp only [wpOps]; apply ProofLib.Arm64.V4.wpTerm_ret_erased
        exact hAscii2Finish (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq13])
          (by simp [escapeDebugStartPos, hEq13]) (by simp [escapeDebugAsciiBytes, hEq13])
      · have hC2 : (a1.truncate 32 == 13#32) = false := by
          rw [ha1]; simp only [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        change (ptsTo outPtr .full raw ∗ _) ⊢
          if (a1.truncate 32 == 13#32) = true then _ else
            wpBlockTerm _ _ _ _ _ _ _ _ _ 3 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
        simp only [hC2, Bool.false_eq_true, ↓reduceIte]
        -- Block 3: c != 34 ('"') → blk14 else blk4
        wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
        apply ProofLib.Arm64.V4.wpTerm_condBr_erased
        by_cases hEq34 : c.toNat = 34
        · have hC3 : (a1.truncate 32 != 34#32) = false := by
            rw [ha1]; simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hEq34]
          change (ptsTo outPtr .full raw ∗ _) ⊢
            if (a1.truncate 32 != 34#32) = true then _ else
              wpBlockTerm _ _ _ _ _ _ _ _ _ 4 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
          simp only [hC3, Bool.false_eq_true, ↓reduceIte]
          -- Block 4: (w2 &&& 0xffffff) < 0x10000 → blk20 (printable) else blk5 (\")
          wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
          apply ProofLib.Arm64.V4.wpTerm_condBr_erased
          have hDblEq : ((a2.truncate 32 &&& 0xffffff#32).ult 0x10000#32) = !(escapeDoubleFlag flags) := by
            rw [ha2, ← escapeDoubleFlag_eq_not_ult, Bool.not_not]
          cases hDbl : escapeDoubleFlag flags
          · change (ptsTo outPtr .full raw ∗ _) ⊢
              if (a2.truncate 32 &&& 16777215#32).ult 65536#32 = true then
                wpBlockTerm _ _ _ _ _ _ _ _ _ 20 [.int .w64 outPtr, .int .w64 a1]
              else _
            rw [hDblEq, hDbl]; simp only [Bool.not_false, ↓reduceIte]
            exact escapeDebug_blk20_ok ha1 hOutNw hLen
              (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq34, hDbl])
          · change (ptsTo outPtr .full raw ∗ _) ⊢
              if (a2.truncate 32 &&& 16777215#32).ult 65536#32 = true then _ else
                wpBlockTerm _ _ _ _ _ _ _ _ _ 5 [.int .w64 outPtr]
            rw [hDblEq, hDbl]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            wp_erased_enter; wp_erased_pure
            refine store_single_off (off := 0) (n := 2) (v := [0x5c#8, 0x22#8]) rfl (by omega)
              (by simp [BitVec.add_zero]) (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
            have hL1 : (spliceBytes raw 0 2 [0x5c#8, 0x22#8]).length = 14 :=
              (spliceBytes_length raw 0 2 _ (by omega) rfl).trans hLen
            refine store_single_off (off := 2) (n := 8) (v := Arm64.leBytes64 0#64) rfl (by omega) rfl
              (by omega) (by simp [Val.encodeLE]) ?_
            have hL2 : (spliceBytes (spliceBytes raw 0 2 [0x5c#8, 0x22#8]) 2 8 (Arm64.leBytes64 0#64)).length = 14 :=
              (spliceBytes_length _ 2 8 _ (by omega) (by simp [Arm64.leBytes64])).trans hL1
            wp_erased_pure
            refine store_single_off (off := 12) (n := 2) (v := [0#8, 2#8]) rfl (by omega) rfl
              (by omega) (by simp [Val.encodeLE, Val.asInt, Arm64.leBytes16]) ?_
            dsimp only [wpOps]; apply ProofLib.Arm64.V4.wpTerm_ret_erased
            exact hAscii2Finish (by simp [escapeDebugIsPrintable, escapeDebugIsPrintablePure, hEq34, hDbl])
              (by simp [escapeDebugStartPos, hEq34]) (by simp [escapeDebugAsciiBytes, hEq34])
        · have hC3 : (a1.truncate 32 != 34#32) = true := by
            rw [ha1]; simp only [bne_iff_ne]
            intro h; have := congrArg BitVec.toNat h; simp at this; omega
          change (ptsTo outPtr .full raw ∗ _) ⊢
            if (a1.truncate 32 != 34#32) = true then
              wpBlockTerm _ _ _ _ _ _ _ _ _ 14 [.int .w64 outPtr, .int .w64 a1, .int .w64 a2]
            else _
          simp only [hC3, ↓reduceIte]
          exact escapeDebug_blk14_ok ha1 ha2 hc hOutNw hCst0Nw hCst10Nw hCst80Nw hLen
            ⟨by omega, by omega, by omega, hEq13, hEq34, by omega, by omega⟩

private theorem escapeDebugRaw14_to_at (outPtr : BitVec 64) (c flags : BitVec 32) :
    (∃ₛ raw14, ⌜EscapeDebugRaw14Matches raw14 c flags⌝ ∗ ptsTo outPtr .full raw14) ⊢
      |==> EscapeDebugAt outPtr c flags := by
  refine sepExists_elim fun raw14 => pure_sepConj_elim_left fun hMatch => ?_
  rcases hMatch with ⟨hLen, hBody⟩
  unfold EscapeDebugAt
  cases hP : escapeDebugIsPrintable (escapeSingleFlag flags) (escapeDoubleFlag flags)
      (escapeGraphemeFlag flags) c.toNat
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
    rcases hBody with ⟨hLe1, hLe2, hSlice, hDrop12⟩
    have hSplit1 : raw14 = raw14.take 10 ++ ((raw14.drop 10).take 2 ++ raw14.drop 12) := by
      have h1 := List.take_append_drop 10 raw14
      have h2 := List.take_append_drop 2 (raw14.drop 10)
      rw [List.drop_drop] at h2
      rw [← h2] at h1; exact h1.symm
    have hPts : ptsTo outPtr .full raw14 =
        (ptsTo outPtr .full (raw14.take 10) ∗
         ptsTo (outPtr + 10#64) .full ((raw14.drop 10).take 2) ∗
         ptsTo (outPtr + 12#64) .full (raw14.drop 12)) := by
      have h0 : ptsTo outPtr .full raw14 =
          ptsTo outPtr .full (raw14.take 10 ++ ((raw14.drop 10).take 2 ++ raw14.drop 12)) :=
        congrArg (ptsTo outPtr .full) hSplit1
      rw [h0, ptsTo_append (by simp [hLen]), ptsTo_append (by simp [hLen]),
        show (raw14.take 10).length = 10 by simp [hLen],
        show ((raw14.drop 10).take 2).length = 2 by simp [hLen], BitVec.add_assoc]
      rfl
    rw [hPts, hDrop12]
    refine Entails.trans (Entails.of_eq (by sep_perm :
      _ = (ptsTo (outPtr + 10#64) .full ((raw14.drop 10).take 2) ∗
           (ptsTo outPtr .full (raw14.take 10) ∗
            ptsTo (outPtr + 12#64) .full
              [BitVec.ofNat 8 (escapeDebugStartPos c),
               BitVec.ofNat 8 (escapeDebugStartPos c + (escapeDebugAsciiBytes c.toNat).length)])))) ?_
    refine Entails.trans (sepConj_mono (bupd_reclaim_ptsTo_len _ _ 2 (by simp [hLen])) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    refine Entails.trans ?_ (sepExists_intro _ (raw14.take 10))
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    have hP0 : (raw14.take 10).length = 10 ∧
        escapeDebugStartPos c ≤ escapeDebugStartPos c + (escapeDebugAsciiBytes c.toNat).length ∧
        escapeDebugStartPos c + (escapeDebugAsciiBytes c.toNat).length ≤ 10 ∧
        ((raw14.take 10).drop (escapeDebugStartPos c)).take
          (escapeDebugStartPos c + (escapeDebugAsciiBytes c.toNat).length - escapeDebugStartPos c) =
          escapeDebugAsciiBytes c.toNat :=
      ⟨by simp [hLen], hLe1, hLe2, hSlice⟩
    refine Entails.trans (sepConj_mono (pure_intro hP0) (Entails.refl _)) ?_
    change (_ ∗ ptsToUninit (outPtr + 10#64) 2 ∗ _) ⊢ _
    exact Entails.of_eq (by sep_perm)
  · simp only [hP, ↓reduceIte] at hBody ⊢
    rcases hBody with ⟨hTake4, hDrop12⟩
    have hSplit1 : raw14 = raw14.take 4 ++ ((raw14.drop 4).take 8 ++ raw14.drop 12) := by
      have h1 := List.take_append_drop 4 raw14
      have h2 := List.take_append_drop 8 (raw14.drop 4)
      rw [List.drop_drop] at h2
      rw [← h2] at h1; exact h1.symm
    have hPts : ptsTo outPtr .full raw14 =
        (ptsTo outPtr .full (raw14.take 4) ∗
         ptsTo (outPtr + 4#64) .full ((raw14.drop 4).take 8) ∗
         ptsTo (outPtr + 12#64) .full (raw14.drop 12)) := by
      have h0 : ptsTo outPtr .full raw14 =
          ptsTo outPtr .full (raw14.take 4 ++ ((raw14.drop 4).take 8 ++ raw14.drop 12)) :=
        congrArg (ptsTo outPtr .full) hSplit1
      rw [h0, ptsTo_append (by simp [hLen]), ptsTo_append (by simp [hLen]),
        show (raw14.take 4).length = 4 by simp [hLen],
        show ((raw14.drop 4).take 8).length = 8 by simp [hLen], BitVec.add_assoc]
      rfl
    rw [hPts, hTake4, hDrop12]
    refine Entails.trans (Entails.of_eq (by sep_perm :
      _ = (ptsTo (outPtr + 4#64) .full ((raw14.drop 4).take 8) ∗
           (ptsTo outPtr .full (Arm64.leBytes32 c) ∗
            ptsTo (outPtr + 12#64) .full [0x80#8, 0x81#8])))) ?_
    refine Entails.trans (sepConj_mono (bupd_reclaim_ptsTo_len _ _ 8 (by simp [hLen])) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    change (ptsToUninit (outPtr + 4#64) 8 ∗ _) ⊢ _
    exact Entails.of_eq (by sep_perm)

private theorem escapeDebugRaw14_to_strDebug {raw14 pad2 : List (BitVec 8)}
    {c : BitVec 32} (hc : c.toNat ≤ 0x10FFFF)
    (hMatch : EscapeDebugRaw14Matches raw14 c 0x10001#32) (hPad : pad2.length = 2) :
    EscapeBufMatches (raw14 ++ pad2) (escapeDebugResultOf c hc) := by
  rcases hMatch with ⟨hLen, hBody⟩
  have hFl := escapeFlags_strDebug
  rw [hFl.1, hFl.2.1, hFl.2.2] at hBody
  unfold EscapeBufMatches escapeDebugResultOf
  refine ⟨by simp [hLen, hPad], ?_⟩
  have hGet12 : ∀ b12 b13, raw14.drop 12 = [b12, b13] →
      (raw14 ++ pad2).getD 12 0#8 = b12 ∧ (raw14 ++ pad2).getD 13 0#8 = b13 := by
    intro b12 b13 hd
    have h12 : raw14[12]'(by omega) = b12 := by
      have := congrArg (fun l => l[0]?) hd
      simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : 12 < raw14.length)] at this
      exact this
    have h13 : raw14[13]'(by omega) = b13 := by
      have := congrArg (fun l => l[1]?) hd
      simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : 13 < raw14.length)] at this
      exact this
    constructor
    · simp [List.getD, List.getElem?_append_left (by omega : 12 < raw14.length),
        List.getElem?_eq_getElem (by omega : 12 < raw14.length), h12]
    · simp [List.getD, List.getElem?_append_left (by omega : 13 < raw14.length),
        List.getElem?_eq_getElem (by omega : 13 < raw14.length), h13]
  cases hP : escapeDebugIsPrintable false true true c.toNat
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
    rcases hBody with ⟨hLe1, hLe2, hSlice, hDrop12⟩
    have hg := hGet12 _ _ hDrop12
    refine ⟨?_, ?_, ?_⟩
    · rw [hg.1, BitVec.toNat_ofNat]; omega
    · rw [hg.2, BitVec.toNat_ofNat]; omega
    · have hEqSlice : List.take (escapeDebugAsciiBytes c.toNat).length (List.drop (escapeDebugStartPos c) (raw14 ++ pad2)) =
          ((raw14.take 10).drop (escapeDebugStartPos c)).take (escapeDebugStartPos c + (escapeDebugAsciiBytes c.toNat).length - escapeDebugStartPos c) := by
        rw [Nat.add_sub_cancel_left]
        apply List.ext_getElem
        · simp [hLen, hPad]; omega
        · intro i hi _
          simp only [List.length_take, List.length_drop, List.length_append, hLen, hPad] at hi
          rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_drop, List.getElem_take]
      rw [hEqSlice, hSlice]
  · simp only [hP, ↓reduceIte] at hBody ⊢
    have hg := hGet12 _ _ hBody.2
    rw [hg.1, hg.2]; decide

private theorem fnSpecAt_v4_1arg_of_callSpec {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat}
    {c : BitVec 32} {res : Bool} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc1_1 stackNeed .sysv = some sig)
    (hSpec : spec =
      { cc := ccId_gpr 1 1
        pre := fun args => match args with
          | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
          | _ => ⌜False⌝
        post := fun _ rets => match rets with
          | [.int .w64 ret] => ⌜ret = if res then 1#64 else 0#64⌝
          | _ => ⌜False⌝ })
    (hFn : ctx ⊢ FnSpecAt onExit entry
      (.fn1 (stackNeed := stackNeed)
        (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
        (post := fun _ ret => ⌜ret = if res then 1#64 else 0#64⌝))) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hSigEq : sig = CallSig.c 1 1 stackNeed .sysv := Option.some.inj hSig.symm
  subst hSigEq; subst hSpec
  have hAbi := abiCallOk_of_fnSpecAt hFn
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hAbi
  · intro rb; exact Entails.refl _
  · intro _ _ _; exact Entails.refl _

private theorem charEscapeDebugExt_init14_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (c flags : BitVec 32) (raw0 : List (BitVec 8)) (hRawLen : raw0.length = 14)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hcst0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (hcst10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (hcst80 : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hIsAssigned : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtomId)
      (charIsAssignedSpec c))
    (hWhiteSpace : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtomId)
      (coreUnicodeWhiteSpaceLookupSpec c))
    (hGraphemeUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) = false)
    (hGrapheme : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) 0)
      (coreUnicodeGraphemeLookupSlowSpec c))
    (hDefIgnUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) = false)
    (hDefIgn : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) 0)
      (coreUnicodeDefIgnLookupSlowSpec c))
    (hCfUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) = false)
    (hCf : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) 0)
      (coreUnicodeCfLookupSlowSpec c)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom.id)
      ctx
      { stackNeed := 80
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = flags ∧
           c.toNat ≤ 0x10FFFF ∧ outPtr.toNat + 14 ≤ 2 ^ 64⌝ ∗
          ptsTo outPtr .full raw0
        post := fun _ _ =>
          ∃ₛ raw14, ⌜EscapeDebugRaw14Matches raw14 c flags⌝ ∗ ptsTo outPtr .full raw14 } .sysv := by
  have hCst0Pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes := by
    have h1 := Entails.trans hcst0 (roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel))
    rwa [cst16_off0Atom_bytes] at h1
  have hCst10Pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes := by
    have h1 := Entails.trans hcst10 (roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel))
    rwa [cst16_off10Atom_bytes] at h1
  have hCst80Pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut := by
    have h1 := Entails.trans hcst80 (roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel))
    rwa [cst16_off80Atom_bytes] at h1
  have hLower := charEscapeDebugExt_lower_l2 (onExit := onExit) pl ctx (escapeDebugEnvCtx pl c)
    hcode hven rfl rfl rfl
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, hDisj⟩
      rcases hDisj with ⟨_, hEq⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ <;> try contradiction
      exact fnSpecAt_v4_1arg_of_callSpec hSig hEq hIsAssigned)
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, hDisj⟩
      rcases hDisj with ⟨hF, _⟩ | ⟨_, hEq⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ <;> try contradiction
      exact fnSpecAt_v4_1arg_of_callSpec hSig hEq hWhiteSpace)
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, hDisj⟩
      rcases hDisj with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, hEq⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ <;> try contradiction
      exact ⟨hGraphemeUndef, fnSpecAt_v4_1arg_of_callSpec hSig hEq hGrapheme⟩)
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, hDisj⟩
      rcases hDisj with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, hEq⟩ | ⟨hF, _⟩ <;> try contradiction
      exact ⟨hDefIgnUndef, fnSpecAt_v4_1arg_of_callSpec hSig hEq hDefIgn⟩)
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, hDisj⟩
      rcases hDisj with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, hEq⟩ <;> try contradiction
      exact ⟨hCfUndef, fnSpecAt_v4_1arg_of_callSpec hSig hEq hCf⟩)
  let roTables : SepProp :=
    ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
    ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
    ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 0
      pre := fun args => match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2] =>
          ⌜a0 = outPtr ∧ a1.truncate 32 = c ∧ a2.truncate 32 = flags ∧
           c.toNat ≤ 0x10FFFF ∧ outPtr.toNat + 14 ≤ 2 ^ 64⌝ ∗
          ptsTo outPtr .full raw0 ∗ roTables
        | _ => ⌜False⌝
      post := fun _ _ =>
        ∃ₛ raw14, ⌜EscapeDebugRaw14Matches raw14 c flags⌝ ∗ ptsTo outPtr .full raw14 }
  have hAbiWithRo : AbiCallOk onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom.id) ctx
      { stackNeed := 80
        pre := fun rb =>
          (⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = flags ∧
            c.toNat ≤ 0x10FFFF ∧ outPtr.toNat + 14 ≤ 2 ^ 64⌝ ∗
           ptsTo outPtr .full raw0) ∗ roTables
        post := fun _ _ =>
          ∃ₛ raw14, ⌜EscapeDebugRaw14Matches raw14 c flags⌝ ∗ ptsTo outPtr .full raw14 } .sysv := by
    have hV4 : AbiCallOk onExit
        (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom.id) ctx
        (V4CallSpec.toAbiSpec cc3_0 80 v4Spec) .sysv :=
      ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWith (spec := v4Spec) hLower
        (fun args ab _ => by
          rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
          · simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
          · simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
          · simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
          · cases v0 with
            | int w0 a0 =>
              cases w0 <;> try (simp only [v4Spec]; exact pure_sepConj_elim_left False.elim)
              cases v1 with
              | int w1 a1 =>
                cases w1 <;> try (simp only [v4Spec]; exact pure_sepConj_elim_left False.elim)
                cases v2 with
                | int w2 a2 =>
                  cases w2 <;> try (simp only [v4Spec]; exact pure_sepConj_elim_left False.elim)
                  simp only [v4Spec, wpFnTerm]
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
                  refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, hc, hOutNw⟩ => ?_
                  subst a0
                  refine Entails.trans (Entails.of_eq (by
                    simp only [roTables]; sep_perm :
                    ((ptsTo outPtr .full raw0 ∗ roTables) ∗ allocaRes charEscapeDebugExt_l2.allocas ab) =
                    (ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
                     ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
                     ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
                     ptsTo outPtr .full raw0 ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ emp))) ?_
                  refine Entails.trans (sepConj_mono (shallow_ptsTo_noWrap _ _ _) (Entails.refl _)) ?_
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
                  refine pure_sepConj_elim_left fun hCst0Nw => ?_
                  refine Entails.trans (Entails.of_eq (by sep_perm :
                    (ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
                     ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
                     ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
                     ptsTo outPtr .full raw0 ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ emp) =
                    (ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
                     ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
                     ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
                     ptsTo outPtr .full raw0 ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ emp))) ?_
                  refine Entails.trans (sepConj_mono (shallow_ptsTo_noWrap _ _ _) (Entails.refl _)) ?_
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
                  refine pure_sepConj_elim_left fun hCst10Nw => ?_
                  refine Entails.trans (Entails.of_eq (by sep_perm :
                    (ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
                     ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
                     ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
                     ptsTo outPtr .full raw0 ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ emp) =
                    (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗
                     ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
                     ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
                     ptsTo outPtr .full raw0 ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗ emp))) ?_
                  refine Entails.trans (sepConj_mono (shallow_ptsTo_noWrap _ _ _) (Entails.refl _)) ?_
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
                  refine pure_sepConj_elim_left fun hCst80Nw => ?_
                  refine Entails.trans (Entails.of_eq (by sep_perm :
                    _ = (ptsTo outPtr .full raw0 ∗ allocaRes charEscapeDebugExt_l2.allocas ab ∗
                         ptsTo (pl.atomAddr cst16_off0AtomId) .discarded escapeDebugCst16Off0Bytes ∗
                         ptsTo (pl.atomAddr cst16_off10AtomId) .discarded escapeDebugCst16Off10Bytes ∗
                         ptsTo (pl.atomAddr cst16_off80AtomId) .discarded hexLowerLut ∗ emp))) ?_
                  exact escapeDebug_blk0_ok ha1 ha2 hc hOutNw hCst0Nw hCst10Nw hCst80Nw hRawLen
                | _ => simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
              | _ => simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
            | _ => simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
          · simp only [v4Spec]; exact pure_sepConj_elim_left False.elim)
    exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec cc3_0 80 v4Spec) (Nat.le_refl 80)
      (fun rb => by
        change ((⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = flags ∧
            c.toNat ≤ 0x10FFFF ∧ outPtr.toNat + 14 ≤ 2 ^ 64⌝ ∗
           ptsTo outPtr .full raw0) ∗ roTables) ⊢
          (⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = flags ∧
            c.toNat ≤ 0x10FFFF ∧ outPtr.toNat + 14 ≤ 2 ^ 64⌝ ∗
           ptsTo outPtr .full raw0 ∗ roTables)
        exact Entails.of_eq (sepConj_assoc _ _ _))
      (fun _ _ => Entails.refl _)
      hV4
  have hCtxRo : ctx ⊢ roTables := by
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
    refine sepConj_mono hCst0Pts ?_
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
    exact sepConj_mono hCst10Pts hCst80Pts
  intro rb cap hsp hcap
  have hstep := hAbiWithRo rb cap hsp hcap
  refine Reaches.mono_pre ?_ hstep
  refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) (Entails.refl _)) ?_
  refine Entails.trans (sepConj_mono (sepConj_mono (Entails.refl _) hCtxRo) (Entails.refl _)) ?_
  dsimp only
  exact Entails.of_eq (by sep_perm)

/-! ## 4. Public Atom, `@[fn_spec]`, & `StrDebug` Theorems -/

/-- Callee-parametric ProofLib V4 Shallow proof of `core::char::methods::<impl char>::escape_debug_ext`. -/
theorem charEscapeDebugExt_atom_ok_of_callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (c flags : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hcst0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (hcst10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (hcst80 : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hIsAssigned : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtomId)
      (charIsAssignedSpec c))
    (hWhiteSpace : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtomId)
      (coreUnicodeWhiteSpaceLookupSpec c))
    (hGraphemeUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) = false)
    (hGrapheme : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) 0)
      (coreUnicodeGraphemeLookupSlowSpec c))
    (hDefIgnUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) = false)
    (hDefIgn : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) 0)
      (coreUnicodeDefIgnLookupSlowSpec c))
    (hCfUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) = false)
    (hCf : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) 0)
      (coreUnicodeCfLookupSlowSpec c)) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom.id)
      (charEscapeDebugExtSpec outPtr c flags) := by
  refine fnSpecAt_of_abiCallOk ?_
  refine abiCallOk_materialize_uninit outPtr 14
    (fun rb => ⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = flags ∧
                c.toNat ≤ 0x10FFFF ∧ outPtr.toNat + 14 ≤ 2 ^ 64⌝)
    (fun rb => Entails.of_eq (sepConj_comm _ _)) ?_
  intro raw0 hRawLen
  refine abiCallOk_bupd_post ?_
  have hInit := charEscapeDebugExt_init14_ok outPtr c flags raw0 hRawLen hcode hven hcst0 hcst10 hcst80
    hIsAssigned hWhiteSpace hGraphemeUndef hGrapheme hDefIgnUndef hDefIgn hCfUndef hCf
  exact AbiCallOk.conseq (Nat.le_refl 80) (fun _ => Entails.of_eq (sepConj_comm _ _))
    (fun _ _ => escapeDebugRaw14_to_at outPtr c flags) hInit

/-- Concrete sysroot ProofLib V4 Shallow proof of
    `core::char::methods::<impl char>::escape_debug_ext`. -/
theorem charEscapeDebugExt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (c flags : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hcst0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (hcst10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (hcst80 : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hisCode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hisVen : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hcnUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" false) = false)
    (hcnSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slowAtom.id)
    (hcnCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slowAtom pl)
    (hcnRuns : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_317SHORT_OFFSET_RUNSAtom pl)
    (hcnOffs : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_37OFFSETSAtom pl)
    (hwsCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom pl)
    (hwsGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" false))
    (hwsSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtomId)
    (hwsMap : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtom pl)
    (hgrUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) = false)
    (hgrSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom.id)
    (hgrCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom pl)
    (hgrRuns : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend17SHORT_OFFSET_RUNSAtom pl)
    (hgrOffs : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend7OFFSETSAtom pl)
    (hdiUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) = false)
    (hdiSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom.id)
    (hdiCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom pl)
    (hdiRuns : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtom pl)
    (hdiOffs : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtom pl)
    (hcfUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) = false)
    (hcfSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slowAtom.id)
    (hcfCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slowAtom pl)
    (hcfRuns : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf17SHORT_OFFSET_RUNSAtom pl)
    (hcfOffs : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf7OFFSETSAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom.id)
      (charEscapeDebugExtSpec outPtr c flags) :=
  charEscapeDebugExt_atom_ok_of_callees outPtr c flags hcode hven hcst0 hcst10 hcst80
    (charIsAssigned_atom_ok c hisCode hisVen hcnUndef hcnSym hcnCode hcnRuns hcnOffs)
    (coreUnicodeWhiteSpaceLookup_atom_ok c hwsCode hwsGot hwsSym hwsMap)
    hgrUndef (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      coreUnicodeGraphemeLookupSlow_sym_ok c hgrSym hgrCode hgrRuns hgrOffs)
    hdiUndef (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      coreUnicodeDefIgnLookupSlow_sym_ok c hdiSym hdiCode hdiRuns hdiOffs)
    hcfUndef (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      coreUnicodeCfLookupSlow_sym_ok c hcfSym hcfCode hcfRuns hcfOffs)

/-- Symbol-level `@[fn_spec]` theorem for
    `core::char::methods::<impl char>::escape_debug_ext`. -/
@[fn_spec "_RNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_ext"]
theorem charEscapeDebugExt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (c flags : BitVec 32)
    (hsym : pl.symAddr "_RNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_ext" =
      pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hcst0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (hcst10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (hcst80 : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hisCode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hisVen : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hcnUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" false) = false)
    (hcnSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slowAtom.id)
    (hcnCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slowAtom pl)
    (hcnRuns : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_317SHORT_OFFSET_RUNSAtom pl)
    (hcnOffs : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_37OFFSETSAtom pl)
    (hwsCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom pl)
    (hwsGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" false))
    (hwsSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtomId)
    (hwsMap : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtom pl)
    (hgrUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) = false)
    (hgrSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom.id)
    (hgrCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom pl)
    (hgrRuns : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend17SHORT_OFFSET_RUNSAtom pl)
    (hgrOffs : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend7OFFSETSAtom pl)
    (hdiUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) = false)
    (hdiSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom.id)
    (hdiCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom pl)
    (hdiRuns : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtom pl)
    (hdiOffs : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtom pl)
    (hcfUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) = false)
    (hcfSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slowAtom.id)
    (hcfCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slowAtom pl)
    (hcfRuns : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf17SHORT_OFFSET_RUNSAtom pl)
    (hcfOffs : ctx ⊢ RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf7OFFSETSAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_ext")
      (charEscapeDebugExtSpec outPtr c flags) := by
  rw [hsym]
  exact charEscapeDebugExt_atom_ok outPtr c flags hcode hven hcst0 hcst10 hcst80
    hisCode hisVen hcnUndef hcnSym hcnCode hcnRuns hcnOffs
    hwsCode hwsGot hwsSym hwsMap
    hgrUndef hgrSym hgrCode hgrRuns hgrOffs
    hdiUndef hdiSym hdiCode hdiRuns hdiOffs
    hcfUndef hcfSym hcfCode hcfRuns hcfOffs

/-- Bridge to `StrDebug.EscapeBufMatches` on a 16-byte stack output buffer (`flags = 0x10001#32`)
    for any valid Unicode scalar value (`c.toNat ≤ 0x10FFFF`). -/
theorem charEscapeDebugExt_strDebug_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (c : BitVec 32) (hc : c.toNat ≤ 0x10FFFF)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hcst0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (hcst10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (hcst80 : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hIsAssigned : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtomId)
      (charIsAssignedSpec c))
    (hWhiteSpace : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtomId)
      (coreUnicodeWhiteSpaceLookupSpec c))
    (hGraphemeUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) = false)
    (hGrapheme : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) 0)
      (coreUnicodeGraphemeLookupSlowSpec c))
    (hDefIgnUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) = false)
    (hDefIgn : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) 0)
      (coreUnicodeDefIgnLookupSlowSpec c))
    (hCfUndef : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) = false)
    (hCf : ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) 0)
      (coreUnicodeCfLookupSlowSpec c)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtomId)
      ctx
      { stackNeed := 80
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = 0x10001#32 ∧
           outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 16
        post := fun _ _ =>
          ∃ₛ raw : List (BitVec 8),
            ⌜EscapeBufMatches raw (escapeDebugResultOf c hc)⌝ ∗
            ptsTo outPtr .full raw } .sysv := by
  refine abiCallOk_materialize_uninit outPtr 16
    (fun rb => ⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = 0x10001#32 ∧
                outPtr.toNat + 16 ≤ 2 ^ 64⌝)
    (fun rb => Entails.of_eq (sepConj_comm _ _)) ?_
  intro raw16 hLen16
  let raw14 := raw16.take 14
  let pad2 := raw16.drop 14
  have h14 : raw14.length = 14 := by simp [raw14, hLen16]
  have h2 : pad2.length = 2 := by simp [pad2, hLen16]
  have hSplit : ptsTo outPtr .full raw16 =
      (ptsTo outPtr .full raw14 ∗ ptsTo (outPtr + 14#64) .full pad2) := by
    have h0 : ptsTo outPtr .full raw16 = ptsTo outPtr .full (raw14 ++ pad2) :=
      congrArg (ptsTo outPtr .full) (List.take_append_drop 14 raw16).symm
    rw [h0, ptsTo_append (by simp [h14, h2]), h14]
  have hBase := charEscapeDebugExt_init14_ok outPtr c 0x10001#32 raw14 h14
    hcode hven hcst0 hcst10 hcst80 hIsAssigned hWhiteSpace
    hGraphemeUndef hGrapheme hDefIgnUndef hDefIgn hCfUndef hCf
  have hFramed := AbiCallOk.frame (ptsTo (outPtr + 14#64) .full pad2) hBase
  refine AbiCallOk.conseq (Nat.le_refl 80) ?_ ?_ hFramed
  · intro rb
    rw [hSplit]
    refine Entails.trans (Entails.of_eq (by sep_perm :
      ((ptsTo outPtr .full raw14 ∗ ptsTo (outPtr + 14#64) .full pad2) ∗
       ⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = 0x10001#32 ∧
        outPtr.toNat + 16 ≤ 2 ^ 64⌝) =
      (⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = 0x10001#32 ∧
        outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
       (ptsTo outPtr .full raw14 ∗ ptsTo (outPtr + 14#64) .full pad2)))) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hNw16⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    have hPre0 : rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = 0x10001#32 ∧
        c.toNat ≤ 0x10FFFF ∧ outPtr.toNat + 14 ≤ 2 ^ 64 := ⟨hx0, hx1, hx2, hc, by omega⟩
    refine Entails.trans (sepConj_mono (pure_intro hPre0) (Entails.refl _)) ?_
    dsimp only [AbiSpec.frame]
    exact Entails.of_eq (by sep_perm)
  · intro _ _
    dsimp only [AbiSpec.frame]
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
    refine sepExists_elim fun out14 => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun hMatch => ?_
    have hJoin : (ptsTo outPtr .full out14 ∗ ptsTo (outPtr + 14#64) .full pad2) =
        ptsTo outPtr .full (out14 ++ pad2) := by
      rw [ptsTo_append (by simp [hMatch.1, h2]), hMatch.1]
    rw [hJoin]
    refine Entails.trans ?_ (sepExists_intro _ (out14 ++ pad2))
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    exact sepConj_mono (pure_intro (escapeDebugRaw14_to_strDebug hc hMatch h2)) (Entails.refl _)

end VerifiedLibraries.RustStd

end
