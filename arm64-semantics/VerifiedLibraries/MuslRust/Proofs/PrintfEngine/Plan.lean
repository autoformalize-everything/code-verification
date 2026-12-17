/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Types
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Pure

/-!
# Pure Pass-1 Checker & Pass-2 Execution Plan (`PrintfEngine.Plan`)

- **Layer / Role**: Untrusted proof specification & pure model (`Role::Proof`, zero TCB cost).
- **Purpose**: Defines the public, atom-free Pass 1 format classifier (`Pass1Outcome`,
  `evalPass1Fmt`) and the Pass 2 conversion-step plan (`Pass2WidthArg`, `Pass2PrecArg`,
  `Pass2ConvPayload`, `Pass2Step`, `Pass2Plan`) used in `PrintfCore.lean`'s exported
  `AbiSpec` and `PrintfCoreIface` contracts. Zero dependency on generated atom tables.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep

/-! ## 1. Pure Pass-1 Format Classifier -/

/-- Check whether `bs` begins with a musl positional argument prefix (`[0-9]$`). -/
@[expose] def startsWithPosArgPure (bs : List (BitVec 8)) : Bool :=
  match bs with
  | d :: 0x24#8 :: _ => isAsciiDigit d
  | _ => false

/-- Pass-1 (`f = NULL`) outcome of `printf_core`. -/
inductive Pass1Outcome where
  | ok
  | failEinval
  deriving DecidableEq

/-- Single Pass-1 scan/check step on `fmt` starting at `(idx, cnt)`. -/
@[expose] def evalPass1Go (fmt : List (BitVec 8)) : Nat → Nat → Nat → Option Pass1Outcome
  | 0, _, _ => none
  | fuel + 1, idx, cnt =>
    if idx == fmt.length then
      if cnt ≤ 0x7fffffff then some .ok else none
    else
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      if litLen + pctPairs > 0 then
        if cnt + (litLen + pctPairs) ≤ 0x7fffffff then
          evalPass1Go fmt fuel (idx + litLen + 2 * pctPairs) (cnt + (litLen + pctPairs))
        else none
      else if idx < fmt.length then
        if startsWithPosArgPure (fmt.drop (idx + 1)) then none
        else
          let resF := parseFlags 0#32 (fmt.drop (idx + 1))
          let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
          let optIdxP : Option Nat :=
            if (fmt ++ [0#8]).getD idxW 0#8 == 0x2a#8 then
              if idxW < fmt.length && !startsWithPosArgPure (fmt.drop (idxW + 1)) then
                some (idxW + 1)
              else none
            else
              let resW := parseIntDigits 0#32 (fmt.drop idxW)
              if resW.1.toNat < 2 ^ 31 then
                some (idxW + ((fmt.drop idxW).length - resW.2.length))
              else none
          match optIdxP with
          | none => none
          | some idxP =>
            let optIdxD : Option Nat :=
              if (fmt ++ [0#8]).getD idxP 0#8 == 0x2e#8 then
                if (fmt ++ [0#8]).getD (idxP + 1) 0#8 == 0x2a#8 then
                  if idxP + 1 < fmt.length && !startsWithPosArgPure (fmt.drop (idxP + 2)) then
                    some (idxP + 2)
                  else none
                else if idxP < fmt.length then
                  let resP := parseIntDigits 0#32 (fmt.drop (idxP + 1))
                  some (idxP + 1 + ((fmt.drop (idxP + 1)).length - resP.2.length))
                else none
              else some idxP
            match optIdxD with
            | none => none
            | some idxD =>
              match parseStateDfa 0 (fmt.drop idxD) with
              | none => some .failEinval
              | some (_, st, _, _) => if st != 27#32 then some .ok else none
      else none

/-- Computable Pass-1 (`f = NULL`) format classifier for non-positional format strings. -/
@[expose] def evalPass1Fmt (fmt : List (BitVec 8)) : Option Pass1Outcome :=
  evalPass1Go fmt (fmt.length + 1) 0 0

/-! ## 2. Pure Pass-2 Execution Plan -/

/-- Advance a `VaListState` using `popArgVaStep ty`. -/
@[expose] def VaListState.step (va : VaListState) (ty : BitVec 32) : BitVec 64 × VaListState :=
  let s := popArgVaStep ty va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs
  (s.1, { stackPtr := s.2.1, grTop := va.grTop, vrTop := va.vrTop,
          grOffs := s.2.2.1, vrOffs := s.2.2.2 })

/-- Width argument source for a Pass-2 conversion specifier. -/
inductive Pass2WidthArg where
  | inline
  | star (dq : Dfrac) (rawBs : List (BitVec 8))

/-- Precision argument source for a Pass-2 conversion specifier. -/
inductive Pass2PrecArg where
  | absent
  | inline
  | star (dq : Dfrac) (rawBs : List (BitVec 8))

/-- Conversion-specific payload (caller resources for `%s`, none for int/ptr/char/fp). -/
inductive Pass2ConvKind where
  | hex
  | ptr
  | oct
  | sdec
  | udec
  | char
  | str (dqStr : Dfrac) (strBs : List (BitVec 8)) (strLen : Nat)
  | fp

/-- One outer-loop step of `printf_core` Pass 2 (`+00a0`). -/
inductive Pass2Step where
  | chunk
  | conv (wArg : Pass2WidthArg) (pArg : Pass2PrecArg)
         (dqArg : Dfrac) (rawArg : List (BitVec 8))
         (kind : Pass2ConvKind)

/-- Effective width & flag update for a width argument. -/
@[expose] def evalWidthArg (fmt : List (BitVec 8)) (idxW : Nat) (fl : BitVec 32)
    (va : VaListState) : Pass2WidthArg → Nat × Nat × BitVec 32 × VaListState × SepProp × Prop
  | .inline =>
    let resW := parseIntDigits 0#32 (fmt.drop idxW)
    let consumed := (fmt.drop idxW).length - resW.2.length
    let w := resW.1.toNat
    (idxW + consumed, w, fl, va, emp,
      (fmt ++ [0#8]).getD idxW 0#8 ≠ 0x2a#8 ∧ w < 2 ^ 31)
  | .star dq rawBs =>
    let (src, va') := va.step 10#32
    let wRaw := AsmCore.word32OfBytesLE rawBs 0
    let wNat := if wRaw.toInt < 0 then (-wRaw).toNat else wRaw.toNat
    let fl' := if wRaw.toInt < 0 then fl ||| FLAG_LEFT_ADJ else fl
    (idxW + 1, wNat, fl', va', ptsTo src dq rawBs,
      idxW < fmt.length ∧ (fmt ++ [0#8]).getD idxW 0#8 = 0x2a#8 ∧
      startsWithPosArgPure (fmt.drop (idxW + 1)) = false ∧
      rawBs.length = 4 ∧ src.toNat % 4 = 0 ∧ wNat < 2 ^ 31)

/-- Effective precision & `xp` flag update for a precision argument. -/
@[expose] def evalPrecArg (fmt : List (BitVec 8)) (idxP : Nat)
    (va : VaListState) : Pass2PrecArg → Nat × BitVec 32 × Bool × VaListState × SepProp × Prop
  | .absent =>
    (idxP, 0xffffffff#32, false, va, emp,
      (fmt ++ [0#8]).getD idxP 0#8 ≠ 0x2e#8)
  | .inline =>
    let resP := parseIntDigits 0#32 (fmt.drop (idxP + 1))
    let consumed := (fmt.drop (idxP + 1)).length - resP.2.length
    (idxP + 1 + consumed, resP.1, true, va, emp,
      idxP < fmt.length ∧ (fmt ++ [0#8]).getD idxP 0#8 = 0x2e#8 ∧
      (fmt ++ [0#8]).getD (idxP + 1) 0#8 ≠ 0x2a#8 ∧ 0 ≤ resP.1.toInt)
  | .star dq rawBs =>
    let (src, va') := va.step 10#32
    let pVal := AsmCore.word32OfBytesLE rawBs 0
    (idxP + 2, pVal, decide (0 ≤ pVal.toInt), va', ptsTo src dq rawBs,
      idxP + 1 < fmt.length ∧ (fmt ++ [0#8]).getD idxP 0#8 = 0x2e#8 ∧
      (fmt ++ [0#8]).getD (idxP + 1) 0#8 = 0x2a#8 ∧
      startsWithPosArgPure (fmt.drop (idxP + 2)) = false ∧
      rawBs.length = 4 ∧ src.toNat % 4 = 0)

/-- Decode the 64-bit integer value written by `pop_arg` for `9 ≤ ty ≤ 24`. -/
@[expose] def decodePopArgU64 (ty : BitVec 32) (rawBs : List (BitVec 8)) : BitVec 64 :=
  if ty == 10#32 then (AsmCore.word32OfBytesLE rawBs 0).signExtend 64
  else if ty == 11#32 then (AsmCore.word32OfBytesLE rawBs 0).zeroExtend 64
  else if ty == 15#32 then (AsmCore.word16OfBytesLE rawBs 0).signExtend 64
  else if ty == 16#32 then (AsmCore.word16OfBytesLE rawBs 0).zeroExtend 64
  else if ty == 17#32 then (rawBs.getD 0 0#8).signExtend 64
  else if ty == 18#32 then (rawBs.getD 0 0#8).zeroExtend 64
  else AsmCore.word64OfBytesLE rawBs 0

/-- Decode the 128-bit float value written by `pop_arg` for `ty ∈ {25, 26}`. -/
@[expose] def decodePopArgF128 (f64ToF128 : BitVec 64 → BitVec 128)
    (ty : BitVec 32) (rawBs : List (BitVec 8)) : BitVec 128 :=
  if ty == 25#32 then f64ToF128 (AsmCore.word64OfBytesLE rawBs 0)
  else AsmCore.word128OfBytesLE rawBs 0

theorem popArgEncode_int_eq (f64ToF128 : BitVec 64 → BitVec 128)
    (ty : BitVec 32) (rawBs : List (BitVec 8))
    (hlo : 9#32 ≤ ty) (hhi : ty ≤ 24#32) :
    popArgEncode f64ToF128 ty rawBs = AsmCore.leBytes64 (decodePopArgU64 ty rawBs) := by
  unfold popArgEncode decodePopArgU64
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  have hcond : (ty == 9#32 || ty == 12#32 || ty == 13#32 || ty == 14#32 ||
      (19#32 ≤ ty && ty ≤ 24#32)) = true := by bv_solve
  simp only [hcond, ↓reduceIte]

theorem popArgEncode_fp_eq (f64ToF128 : BitVec 64 → BitVec 128)
    (ty : BitVec 32) (rawBs : List (BitVec 8))
    (hfp : ty = 25#32 ∨ ty = 26#32) :
    popArgEncode f64ToF128 ty rawBs = AsmCore.leBytes128 (decodePopArgF128 f64ToF128 ty rawBs) := by
  rcases hfp with rfl | rfl <;> rfl

/-- Effective precision matching `IntTail.intEffectivePrec`. -/
@[expose] def planIntEffPrec (argVal : BitVec 64) (p : BitVec 32) (bodyLen : Nat) : Nat :=
  if argVal == 0#64 && p == 0#32 then 0
  else
    let minDigits := bodyLen + (if argVal == 0#64 then 1 else 0)
    let pNat := if p.toInt < 0 then 0 else p.toNat
    max bodyLen (max minDigits pNat)

/-- Pure output bytes, caller `SepProp`, and side condition for a conversion arm. -/
@[expose] def evalConvArm (f64ToF128 : BitVec 64 → BitVec 128)
    (fmtFpOut : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 8))
    (fmtFpPred : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Prop)
    (st : BitVec 32) (t : BitVec 8) (fl : BitVec 32) (w : Nat) (p : BitVec 32) (xp : Bool)
    (cnt : Nat) (rawArg : List (BitVec 8)) : Pass2ConvKind → List (BitVec 8) × SepProp × Prop
  | .hex =>
    let argVal := decodePopArgU64 st rawArg
    let out := formatHexSpec fl (BitVec.ofNat 32 w) p xp t argVal
    let bodyBs := fmtHexDigits argVal (t &&& 0x20#8)
    let prefLen := if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
    let pEff := planIntEffPrec argVal p bodyBs.length
    (out, emp,
      (9#32 ≤ st ∧ st ≤ 24#32) ∧ (t = 0x78#8 ∨ t = 0x58#8) ∧
      prefLen + pEff < 2 ^ 31 ∧ cnt + max w (prefLen + pEff) ≤ 0x7fffffff)
  | .ptr =>
    let argVal := decodePopArgU64 st rawArg
    let out := formatPtrSpec fl (BitVec.ofNat 32 w) p xp argVal
    let p' := if 16#32 ≤ p then p else 16#32
    let bodyBs := fmtHexDigits argVal 0x20#8
    let prefLen := if argVal != 0#64 then 2 else 0
    let pEff := planIntEffPrec argVal p' bodyBs.length
    (out, emp,
      (9#32 ≤ st ∧ st ≤ 24#32) ∧ t = 0x70#8 ∧
      prefLen + pEff < 2 ^ 31 ∧ cnt + max w (prefLen + pEff) ≤ 0x7fffffff)
  | .oct =>
    let argVal := decodePopArgU64 st rawArg
    let out := formatOctSpec fl (BitVec.ofNat 32 w) p xp argVal
    let bodyBs := fmtOctDigits argVal
    let p' := if (fl &&& FLAG_ALT_FORM) != 0#32 && !(Int.ofNat bodyBs.length < p.toInt) then
                BitVec.ofNat 32 (bodyBs.length + 1) else p
    let pEff := planIntEffPrec argVal p' bodyBs.length
    (out, emp,
      (9#32 ≤ st ∧ st ≤ 24#32) ∧ t = 0x6f#8 ∧
      pEff < 2 ^ 31 ∧ cnt + max w pEff ≤ 0x7fffffff)
  | .sdec =>
    let argVal := decodePopArgU64 st rawArg
    let out := formatSignedDecSpec fl (BitVec.ofNat 32 w) p xp argVal
    let absVal := if argVal.getLsbD 63 then -argVal else argVal
    let prefLen :=
      if argVal.getLsbD 63 || (fl &&& FLAG_MARK_POS) != 0#32 || (fl &&& FLAG_PAD_POS) != 0#32
      then 1 else 0
    let bodyBs := fmtDecDigits absVal
    let pEff := planIntEffPrec absVal p bodyBs.length
    (out, emp,
      (9#32 ≤ st ∧ st ≤ 24#32) ∧ (t = 0x64#8 ∨ t = 0x69#8) ∧
      prefLen + pEff < 2 ^ 31 ∧ cnt + max w (prefLen + pEff) ≤ 0x7fffffff)
  | .udec =>
    let argVal := decodePopArgU64 st rawArg
    let out := formatUnsignedDecSpec fl (BitVec.ofNat 32 w) p xp argVal
    let bodyBs := fmtDecDigits argVal
    let pEff := planIntEffPrec argVal p bodyBs.length
    (out, emp,
      (9#32 ≤ st ∧ st ≤ 24#32) ∧ t = 0x75#8 ∧
      pEff < 2 ^ 31 ∧ cnt + max w pEff ≤ 0x7fffffff)
  | .char =>
    let argVal := decodePopArgU64 st rawArg
    let out := formatCharSpec fl (BitVec.ofNat 32 w) argVal
    (out, emp,
      (9#32 ≤ st ∧ st ≤ 24#32) ∧ t = 0x63#8 ∧ cnt + max w 1 ≤ 0x7fffffff)
  | .str dqStr strBs strLen =>
    let argVal := decodePopArgU64 st rawArg
    let effBs := if argVal == 0#64 then nullStrBytes else strBs
    let out := formatStrSpec fl (BitVec.ofNat 32 w) (effBs.take strLen)
    let maxL : BitVec 64 := if p.getLsbD 31 then 0x7fffffff#64 else BitVec.ofNat 64 p.toNat
    let mem := if argVal == 0#64 then emp else ptsTo argVal dqStr strBs
    (out, mem,
      (9#32 ≤ st ∧ st ≤ 24#32) ∧ t = 0x73#8 ∧
      strLen ≤ effBs.length ∧ strLen < 2 ^ 31 ∧
      cnt + max w strLen ≤ 0x7fffffff ∧
      (argVal ≠ 0#64 → argVal.toNat + strBs.length ≤ 2 ^ 64 ∧ 1 ≤ argVal.toNat) ∧
      ((effBs.length = maxL.toNat ∧ strLen = (bytesFindIdx effBs 0#8).getD effBs.length) ∨
       (strLen < effBs.length ∧ effBs[strLen]? = some 0#8 ∧
        (∀ i < strLen, effBs[i]? ≠ some 0#8) ∧ strLen ≤ maxL.toNat ∧
        ((argVal ≠ 0#64 ∧ ((argVal.toNat + strLen) / 8 + 1) * 8 ≤ argVal.toNat + effBs.length) ∨
         maxL.toNat ≤ effBs.length))) ∧
      (p.getLsbD 31 = true → ∃ h : strLen < effBs.length, effBs[strLen]'h = 0#8))
  | .fp =>
    let y := decodePopArgF128 f64ToF128 st rawArg
    let out := fmtFpOut y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32)
    (out, emp,
      (st = 25#32 ∨ st = 26#32) ∧
      (t = 0x65#8 ∨ t = 0x45#8 ∨ t = 0x66#8 ∨ t = 0x46#8 ∨
       t = 0x67#8 ∨ t = 0x47#8 ∨ t = 0x61#8 ∨ t = 0x41#8) ∧
      fmtFpPred y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32) ∧
      out.length < 2 ^ 31 ∧ cnt + out.length ≤ 0x7fffffff)

/-- Fold a list of `Pass2Step`s over `(fmt, idx, va, acc, cnt)`, producing:
    `(finalIdx, finalVa, finalOut, finalCnt, callerMem, valid)`. -/
@[expose] def evalPass2Steps (f64ToF128 : BitVec 64 → BitVec 128)
    (fmtFpOut : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 8))
    (fmtFpPred : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Prop)
    (fmt : List (BitVec 8)) :
    Nat → VaListState → List (BitVec 8) → Nat → List Pass2Step →
    Nat × VaListState × List (BitVec 8) × Nat × SepProp × Prop
  | idx, va, acc, cnt, [] =>
    (idx, va, acc, cnt, emp, idx = fmt.length ∧ cnt ≤ 0x7fffffff)
  | idx, va, acc, cnt, .chunk :: rest =>
    let litLen := scanLitLen (fmt.drop idx)
    let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
    let chunkBs := (fmt.drop idx).take litLen ++ List.replicate pctPairs 0x25#8
    let r := evalPass2Steps f64ToF128 fmtFpOut fmtFpPred fmt
      (idx + litLen + 2 * pctPairs) va (acc ++ chunkBs) (cnt + (litLen + pctPairs)) rest
    (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
      idx < fmt.length ∧ litLen + pctPairs > 0 ∧
      cnt + (litLen + pctPairs) ≤ 0x7fffffff ∧ r.2.2.2.2.2)
  | idx, va, acc, cnt, .conv wArg pArg dqArg rawArg kind :: rest =>
    let litLen := scanLitLen (fmt.drop idx)
    let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
    let resF := parseFlags 0#32 (fmt.drop (idx + 1))
    let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
    let wRes := evalWidthArg fmt idxW resF.1 va wArg
    let idxP := wRes.1
    let w := wRes.2.1
    let flW := wRes.2.2.1
    let vaW := wRes.2.2.2.1
    let memW := wRes.2.2.2.2.1
    let okW := wRes.2.2.2.2.2
    let pRes := evalPrecArg fmt idxP vaW pArg
    let idxD := pRes.1
    let p := pRes.2.1
    let xp := pRes.2.2.1
    let vaP := pRes.2.2.2.1
    let memP := pRes.2.2.2.2.1
    let okP := pRes.2.2.2.2.2
    match parseStateDfa 0 (fmt.drop idxD) with
    | none => (idx, va, acc, cnt, emp, False)
    | some (psOut, st, convChar, restD) =>
      let idxEnd := idxD + ((fmt.drop idxD).length - restD.length)
      let t := adjustConvChar psOut convChar
      let flNorm := normalizeFlags flW
      let (srcA, vaA) := vaP.step st
      let armRes := evalConvArm f64ToF128 fmtFpOut fmtFpPred st t flNorm w p xp cnt rawArg kind
      let out := armRes.1
      let memArm := armRes.2.1
      let okArm := armRes.2.2
      let r := evalPass2Steps f64ToF128 fmtFpOut fmtFpPred fmt
        idxEnd vaA (acc ++ out) (cnt + out.length) rest
      (r.1, r.2.1, r.2.2.1, r.2.2.2.1,
        memW ∗ memP ∗ ptsTo srcA dqArg rawArg ∗ memArm ∗ r.2.2.2.2.1,
        idx < fmt.length ∧ litLen + pctPairs = 0 ∧
        startsWithPosArgPure (fmt.drop (idx + 1)) = false ∧
        okW ∧ okP ∧
        psOut < 8 ∧ st ≠ 27#32 ∧ rawArg.length = popArgReadSize st ∧
        okArm ∧ r.2.2.2.2.2)

theorem formatIntCommon_length (fl : BitVec 32) (w : Nat) (p : BitVec 32) (xp : Bool)
    (argVal : BitVec 64) (prefixBs bodyBs : List (BitVec 8))
    (hnoBoth : (fl &&& FLAG_LEFT_ADJ) = 0#32 ∨ (fl &&& FLAG_ZERO_PAD) = 0#32)
    (hwBound : w < 2 ^ 31)
    (hpEffBound : planIntEffPrec argVal p bodyBs.length < 2 ^ 31) :
    (formatIntCommon fl (BitVec.ofNat 32 w) p xp argVal prefixBs bodyBs).length =
      max w (prefixBs.length + planIntEffPrec argVal p bodyBs.length) := by
  have hnoBoth' :
      ((if xp then fl &&& ~~~FLAG_ZERO_PAD else fl) &&& FLAG_LEFT_ADJ) = 0#32 ∨
      ((if xp then fl &&& ~~~FLAG_ZERO_PAD else fl) &&& FLAG_ZERO_PAD) = 0#32 := by
    split
    · right; unfold FLAG_ZERO_PAD; bv_solve
    · exact hnoBoth
  unfold planIntEffPrec at hpEffBound ⊢
  unfold formatIntCommon
  dsimp only at hpEffBound ⊢
  split
  · rw [formatPaddedOutput_length _ _ _ _ _ hnoBoth' (by simp)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 32), Nat.add_zero]
    rfl
  · rename_i hne
    have hlt : max bodyBs.length (max (bodyBs.length + if (argVal == 0#64) = true then 1 else 0)
        (if p.toInt < 0 then 0 else p.toNat)) < 2 ^ 31 := by
      split at hpEffBound
      · contradiction
      · exact hpEffBound
    have hbodyLe : bodyBs.length ≤ (BitVec.ofNat 32
        (max bodyBs.length (max (bodyBs.length + if (argVal == 0#64) = true then 1 else 0)
          (if p.toInt < 0 then 0 else p.toNat)))).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [formatPaddedOutput_length _ _ _ _ _ hnoBoth' hbodyLe]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : max bodyBs.length (max (bodyBs.length + if (argVal == 0#64) = true then 1 else 0) (if p.toInt < 0 then 0 else p.toNat)) < 2 ^ 32)]

theorem formatCharSpec_length (fl : BitVec 32) (w : Nat) (argVal : BitVec 64)
    (hwBound : w < 2 ^ 31) :
    (formatCharSpec fl (BitVec.ofNat 32 w) argVal).length = max w 1 := by
  unfold formatCharSpec
  have hnoBoth : ((fl &&& ~~~FLAG_ZERO_PAD) &&& FLAG_LEFT_ADJ) = 0#32 ∨
      ((fl &&& ~~~FLAG_ZERO_PAD) &&& FLAG_ZERO_PAD) = 0#32 := by
    right; unfold FLAG_ZERO_PAD; bv_solve
  rw [formatPaddedOutput_length _ _ _ _ _ hnoBoth (by simp)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 32), List.length_nil, Nat.zero_add]

theorem formatStrSpec_length (fl : BitVec 32) (w : Nat) (bs : List (BitVec 8))
    (hwBound : w < 2 ^ 31) (hbsBound : bs.length < 2 ^ 31) :
    (formatStrSpec fl (BitVec.ofNat 32 w) bs).length = max w bs.length := by
  unfold formatStrSpec
  have hnoBoth : ((fl &&& ~~~FLAG_ZERO_PAD) &&& FLAG_LEFT_ADJ) = 0#32 ∨
      ((fl &&& ~~~FLAG_ZERO_PAD) &&& FLAG_ZERO_PAD) = 0#32 := by
    right; unfold FLAG_ZERO_PAD; bv_solve
  rw [formatPaddedOutput_length _ _ _ _ _ hnoBoth
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 32), List.length_nil, Nat.zero_add]

end VerifiedLibraries.MuslRust.PrintfEngine
