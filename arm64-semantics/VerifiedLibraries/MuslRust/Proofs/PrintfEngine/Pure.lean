/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Types

/-!
# Pure Functional Model of Musl `printf_core` (`PrintfEngine.Pure`)

- **Layer / Role**: Untrusted pure specification & math support (`Role::Proof`, zero TCB cost).
- **Purpose**: Defines the machine-free functional semantics of musl `printf_core`:
  literal and `%%` chunk scanning, flag/`getint`/`states`-DFA specifier parsing,
  hex/octal/decimal digit formatting, shared width/precision padding, string/char
  formatting, and floating-point delegation to an abstract `fmt_fp` function.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 AtomSep

/-! ## 1. Literal & `%%` Chunk Scanning (`+00a0..+00c0`, `+0048..+0068`) -/

/-- Length of the leading literal run (bytes other than `'%'` and NUL). -/
@[expose] def scanLitLen : List (BitVec 8) → Nat
  | [] => 0
  | b :: rest => if b == 0x25#8 || b == 0#8 then 0 else 1 + scanLitLen rest

/-- Number of consecutive `"%%"` pairs at the front of `bs`. -/
@[expose] def countPercentPairs : List (BitVec 8) → Nat
  | 0x25#8 :: 0x25#8 :: rest => 1 + countPercentPairs rest
  | _ => 0

theorem scanLitLen_le (bs : List (BitVec 8)) : scanLitLen bs ≤ bs.length := by
  induction bs with
  | nil => simp [scanLitLen]
  | cons b rest ih =>
    simp only [scanLitLen, List.length_cons]
    split <;> omega

theorem countPercentPairs_double_le (bs : List (BitVec 8)) :
    2 * countPercentPairs bs ≤ bs.length := by
  match bs with
  | 0x25#8 :: 0x25#8 :: rest =>
    simp only [countPercentPairs, List.length_cons]
    have ih := countPercentPairs_double_le rest
    omega
  | [] => simp [countPercentPairs]
  | [_] => simp [countPercentPairs]
  | a :: b :: rest =>
    by_cases h : a = 0x25#8 ∧ b = 0x25#8
    · rcases h with ⟨rfl, rfl⟩
      simp only [countPercentPairs, List.length_cons]
      have ih := countPercentPairs_double_le rest
      omega
    · have : countPercentPairs (a :: b :: rest) = 0 := by
        unfold countPercentPairs
        split
        · rename_i r heq; cases heq; exact absurd ⟨rfl, rfl⟩ h
        · rfl
      rw [this]; omega

theorem take_double_percentPairs (bs : List (BitVec 8)) :
    bs.take (2 * countPercentPairs bs) = List.replicate (2 * countPercentPairs bs) 0x25#8 := by
  match bs with
  | 0x25#8 :: 0x25#8 :: rest =>
    have ih := take_double_percentPairs rest
    simp only [countPercentPairs]
    have hmul : 2 * (1 + countPercentPairs rest) = (2 * countPercentPairs rest) + 2 := by omega
    rw [hmul, List.take_succ_cons, List.take_succ_cons, ih]
    rw [List.replicate_succ, List.replicate_succ]
  | [] => simp [countPercentPairs]
  | [_] => simp [countPercentPairs]
  | a :: b :: rest =>
    by_cases h : a = 0x25#8 ∧ b = 0x25#8
    · rcases h with ⟨rfl, rfl⟩
      have ih := take_double_percentPairs rest
      simp only [countPercentPairs]
      have hmul : 2 * (1 + countPercentPairs rest) = (2 * countPercentPairs rest) + 2 := by omega
      rw [hmul, List.take_succ_cons, List.take_succ_cons, ih]
      rw [List.replicate_succ, List.replicate_succ]
    · have hc : countPercentPairs (a :: b :: rest) = 0 := by
        unfold countPercentPairs
        split
        · rename_i r heq; cases heq; exact absurd ⟨rfl, rfl⟩ h
        · rfl
      rw [hc]; simp

theorem drop_take_percentPairs (bs : List (BitVec 8)) :
    bs.take (countPercentPairs bs) = List.replicate (countPercentPairs bs) 0x25#8 := by
  have h2 := take_double_percentPairs bs
  have hmin : min (countPercentPairs bs) (2 * countPercentPairs bs) = countPercentPairs bs := by omega
  have := congrArg (List.take (countPercentPairs bs)) h2
  rw [List.take_take, hmin, List.take_replicate, hmin] at this
  exact this

theorem take_lit_and_percentPairs (fmt : List (BitVec 8)) :
    let litLen := scanLitLen fmt
    let k := countPercentPairs (fmt.drop litLen)
    fmt.take (litLen + k) = fmt.take litLen ++ List.replicate k 0x25#8 := by
  dsimp only
  have h1 : fmt.take (scanLitLen fmt + countPercentPairs (fmt.drop (scanLitLen fmt))) =
      fmt.take (scanLitLen fmt) ++ (fmt.drop (scanLitLen fmt)).take (countPercentPairs (fmt.drop (scanLitLen fmt))) := by
    rw [List.take_add]
  rw [h1, drop_take_percentPairs]

/-! ## 2. Specifier Flag, Integer (`getint`), & `states` DFA Parsing -/

/-- Whether byte `b` is one of musl's flag characters (`' '`, `'#'`, `'\''`, `'+'`, `'-'`, `'0'`). -/
@[expose] def isFlagByte (b : BitVec 8) : Bool :=
  let d := (b.zeroExtend 32) - 0x20#32
  decide (d ≤ 0x1f#32) && (((FLAG_MASK >>> d.toNat) &&& 1#32) == 1#32)

/-- Flag bit mask contributed by a single flag byte `b`. -/
@[expose] def flagBitOf (b : BitVec 8) : BitVec 32 :=
  1#32 <<< ((b.zeroExtend 32) - 0x20#32).toNat

/-- Consume leading flag characters, accumulating into `fl`. -/
@[expose] def parseFlags (fl : BitVec 32) : List (BitVec 8) → BitVec 32 × List (BitVec 8)
  | [] => (fl, [])
  | b :: rest =>
    if isFlagByte b then parseFlags (fl ||| flagBitOf b) rest
    else (fl, b :: rest)

/-- Whether byte `b` is an ASCII decimal digit `'0'..'9'`. -/
@[expose] def isAsciiDigit (b : BitVec 8) : Bool :=
  decide ((b.zeroExtend 32 - 0x30#32) ≤ 9#32)

/-- Musl `getint(&s)` decimal parser matching `+022c..+025c` / `+0384..+03b4` bit-for-bit.
    Returns `(-1#32, rest)` on overflow (`> 0x7fffffff`). -/
@[expose] def parseIntDigits (acc : BitVec 32) : List (BitVec 8) → BitVec 32 × List (BitVec 8)
  | [] => (acc, [])
  | b :: rest =>
    let d := b.zeroExtend 32 - 0x30#32
    if d ≤ 9#32 then
      let acc' : BitVec 32 :=
        if 0x0ccccccc#32 < acc then 0xffffffff#32
        else
          let rem := 0x7fffffff#32 - 10#32 * acc
          if d ≤ rem then 10#32 * acc + d else 0xffffffff#32
      parseIntDigits acc' rest
    else
      (acc, b :: rest)

/-- Musl `states` DFA loop (`+03c8..+040c`) over `bs`: returns
    `some (ps, st, convChar, rest)` where `ps < 8`, `9 ≤ st ≤ 27`, `convChar` is the
    final byte consumed, and `rest` is the remaining format string. -/
@[expose] def parseStateDfa : Nat → List (BitVec 8) → Option (Nat × BitVec 32 × BitVec 8 × List (BitVec 8))
  | _, [] => none
  | ps, ch :: rest =>
    let d := ch.zeroExtend 32 - 0x41#32
    if d ≤ 0x39#32 then
      let st := muslStateTrans ps ch
      if 1#8 ≤ st && st ≤ 8#8 then
        parseStateDfa st.toNat rest
      else if st == 0#8 then
        none
      else
        some (ps, st.zeroExtend 32, ch, rest)
    else
      none

/-- `muslStateTrans` never produces state `8` (`STOP`), so intermediate states are always `< 8`. -/
theorem muslStateTrans_lt8_of_le8 (ps : Nat) (ch : BitVec 8) (hps : ps < 8)
    (h1 : 1#8 ≤ muslStateTrans ps ch) (h8 : muslStateTrans ps ch ≤ 8#8) :
    (muslStateTrans ps ch).toNat < 8 := by
  have hall : ∀ (p : Fin 8) (c : BitVec 8),
      1#8 ≤ muslStateTrans p.val c → muslStateTrans p.val c ≤ 8#8 →
      (muslStateTrans p.val c).toNat < 8 := by
    decide
  exact hall ⟨ps, hps⟩ ch h1 h8

/-- Effective conversion char after `%lc -> %C` / `%ls -> %S` adjustment (`+0448..+0458`). -/
@[expose] def adjustConvChar (ps : Nat) (t : BitVec 8) : BitVec 8 :=
  if ps != 0 && (t &&& 0x0f#8) == 3#8 then t &&& 0xdf#8 else t

/-- Whether conversion specifier `t` is one of the 17 supported specifiers in `printf_core`:
    `%d`, `%i`, `%u`, `%o`, `%x`, `%X`, `%p`, `%s`, `%c`,
    `%e`, `%E`, `%f`, `%F`, `%g`, `%G`, `%a`, `%A`. -/
@[expose] def isSupportedConvChar (t : BitVec 8) : Bool :=
  t == 0x64#8 || t == 0x69#8 || t == 0x75#8 || t == 0x6f#8 ||
  t == 0x78#8 || t == 0x58#8 || t == 0x70#8 || t == 0x73#8 || t == 0x63#8 ||
  t == 0x65#8 || t == 0x45#8 || t == 0x66#8 || t == 0x46#8 ||
  t == 0x67#8 || t == 0x47#8 || t == 0x61#8 || t == 0x41#8

/-- Whether `t` is a floating-point conversion specifier (`a/A/e/E/f/F/g/G`). -/
@[expose] def isFloatConvChar (t : BitVec 8) : Bool :=
  t == 0x41#8 || t == 0x45#8 || t == 0x46#8 || t == 0x47#8 ||
  t == 0x61#8 || t == 0x65#8 || t == 0x66#8 || t == 0x67#8

/-! ## 3. Pure Digit Formatters (`fmt_x`, `fmt_o`, `fmt_u`) -/

/-- Hexadecimal digits of `n` (empty when `n = 0`), with lowercase mask `lcMask ∈ {0x00, 0x20}`. -/
@[expose] def fmtHexDigits (n : BitVec 64) (lcMask : BitVec 8) : List (BitVec 8) :=
  if h : n = 0#64 then []
  else
    have hlt : (n >>> 4).toNat < n.toNat := by
      have hpos : 0 < n.toNat := Nat.pos_of_ne_zero (fun hz => h (BitVec.eq_of_toNat_eq hz))
      rw [BitVec.toNat_ushiftRight]; omega
    fmtHexDigits (n >>> 4) lcMask ++ [hexDigitUpper (n &&& 0xf#64).toNat ||| lcMask]
termination_by n.toNat

/-- Octal digits of `n` (empty when `n = 0`). -/
@[expose] def fmtOctDigits (n : BitVec 64) : List (BitVec 8) :=
  if h : n = 0#64 then []
  else
    have hlt : (n >>> 3).toNat < n.toNat := by
      have hpos : 0 < n.toNat := Nat.pos_of_ne_zero (fun hz => h (BitVec.eq_of_toNat_eq hz))
      rw [BitVec.toNat_ushiftRight]; omega
    fmtOctDigits (n >>> 3) ++ [BitVec.ofNat 8 (0x30 + (n &&& 7#64).toNat)]
termination_by n.toNat

/-- Decimal digits of `n` (empty when `n = 0`). -/
@[expose] def fmtDecDigits (n : BitVec 64) : List (BitVec 8) :=
  if h : n = 0#64 then []
  else
    have hlt : (BitVec.ofNat 64 (n.toNat / 10)).toNat < n.toNat := by
      have hpos : 0 < n.toNat := Nat.pos_of_ne_zero (fun hz => h (BitVec.eq_of_toNat_eq hz))
      have hlt64 : n.toNat < 2 ^ 64 := n.isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    fmtDecDigits (BitVec.ofNat 64 (n.toNat / 10)) ++ [BitVec.ofNat 8 (0x30 + n.toNat % 10)]
termination_by n.toNat

theorem fmtHexDigits_zero (lcMask : BitVec 8) : fmtHexDigits 0#64 lcMask = [] := by
  simp [fmtHexDigits]

theorem fmtHexDigits_ne_zero {n : BitVec 64} (hn : n ≠ 0#64) (lcMask : BitVec 8) :
    fmtHexDigits n lcMask =
      fmtHexDigits (n >>> 4) lcMask ++ [hexDigitUpper (n &&& 0xf#64).toNat ||| lcMask] := by
  rw [fmtHexDigits]; simp [hn]

theorem fmtOctDigits_zero : fmtOctDigits 0#64 = [] := by
  simp [fmtOctDigits]

theorem fmtOctDigits_ne_zero {n : BitVec 64} (hn : n ≠ 0#64) :
    fmtOctDigits n = fmtOctDigits (n >>> 3) ++ [BitVec.ofNat 8 (0x30 + (n &&& 7#64).toNat)] := by
  rw [fmtOctDigits]; simp [hn]

theorem fmtDecDigits_zero : fmtDecDigits 0#64 = [] := by
  simp [fmtDecDigits]

theorem fmtDecDigits_ne_zero {n : BitVec 64} (hn : n ≠ 0#64) :
    fmtDecDigits n =
      fmtDecDigits (BitVec.ofNat 64 (n.toNat / 10)) ++ [BitVec.ofNat 8 (0x30 + n.toNat % 10)] := by
  rw [fmtDecDigits]; simp [hn]

private theorem fmtHexDigits_len_aux (k : Nat) (n : BitVec 64) (lcMask : BitVec 8)
    (hb : n.toNat < 16 ^ k) : (fmtHexDigits n lcMask).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0#64 := BitVec.eq_of_toNat_eq (by simp only [Nat.pow_zero, BitVec.toNat_ofNat] at hb ⊢; omega)
    simp [hz, fmtHexDigits_zero]
  | succ k ih =>
    by_cases hn : n = 0#64
    · simp [hn, fmtHexDigits_zero]
    · rw [fmtHexDigits_ne_zero hn, List.length_append, List.length_singleton]
      have hdiv : (n >>> 4).toNat < 16 ^ k := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
        omega
      have := ih (n >>> 4) hdiv; omega

theorem fmtHexDigits_length_le (n : BitVec 64) (lcMask : BitVec 8) :
    (fmtHexDigits n lcMask).length ≤ 16 :=
  fmtHexDigits_len_aux 16 n lcMask (by have := n.isLt; omega)

private theorem fmtOctDigits_len_aux (k : Nat) (n : BitVec 64)
    (hb : n.toNat < 8 ^ k) : (fmtOctDigits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0#64 := BitVec.eq_of_toNat_eq (by simp only [Nat.pow_zero, BitVec.toNat_ofNat] at hb ⊢; omega)
    simp [hz, fmtOctDigits_zero]
  | succ k ih =>
    by_cases hn : n = 0#64
    · simp [hn, fmtOctDigits_zero]
    · rw [fmtOctDigits_ne_zero hn, List.length_append, List.length_singleton]
      have hdiv : (n >>> 3).toNat < 8 ^ k := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have : 8 ^ (k + 1) = 8 ^ k * 8 := Nat.pow_succ 8 k
        omega
      have := ih (n >>> 3) hdiv; omega

theorem fmtOctDigits_length_le (n : BitVec 64) : (fmtOctDigits n).length ≤ 22 :=
  fmtOctDigits_len_aux 22 n (by have := n.isLt; omega)

private theorem fmtDecDigits_len_aux (k : Nat) (n : BitVec 64)
    (hb : n.toNat < 10 ^ k) : (fmtDecDigits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0#64 := BitVec.eq_of_toNat_eq (by simp only [Nat.pow_zero, BitVec.toNat_ofNat] at hb ⊢; omega)
    simp [hz, fmtDecDigits_zero]
  | succ k ih =>
    by_cases hn : n = 0#64
    · simp [hn, fmtDecDigits_zero]
    · rw [fmtDecDigits_ne_zero hn, List.length_append, List.length_singleton]
      have hdiv : (BitVec.ofNat 64 (n.toNat / 10)).toNat < 10 ^ k := by
        have hlt64 : n.toNat < 2 ^ 64 := n.isLt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
        omega
      have := ih (BitVec.ofNat 64 (n.toNat / 10)) hdiv; omega

theorem fmtDecDigits_length_le (n : BitVec 64) : (fmtDecDigits n).length ≤ 20 :=
  fmtDecDigits_len_aux 20 n (by have := n.isLt; omega)

/-! ## 4. Shared Padding Output & Conversion Specifier Formatters -/

/-- Exact 6-phase padded output matching `printf_core` `+0728..+07d8`.
    Assumes `fl` has already had `FLAG_ZERO_PAD` cleared when `FLAG_LEFT_ADJ` is set,
    `0 ≤ w.toInt`, `0 ≤ p.toInt`, and `bodyBs.length ≤ p.toNat`. -/
@[expose] def formatPaddedOutput (fl w p : BitVec 32)
    (prefixBs bodyBs : List (BitVec 8)) : List (BitVec 8) :=
  let l := prefixBs.length + p.toNat
  let totalW := max w.toNat l
  let padFl := fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)
  let leadSpace := if padFl == 0#32 && l < totalW then List.replicate (totalW - l) 0x20#8 else []
  let leadZero  := if padFl == FLAG_ZERO_PAD && l < totalW then List.replicate (totalW - l) 0x30#8 else []
  let precZero  := if bodyBs.length < p.toNat then List.replicate (p.toNat - bodyBs.length) 0x30#8 else []
  let trailSpace := if padFl == FLAG_LEFT_ADJ && l < totalW then List.replicate (totalW - l) 0x20#8 else []
  leadSpace ++ prefixBs ++ leadZero ++ precZero ++ bodyBs ++ trailSpace

theorem formatPaddedOutput_length (fl w p : BitVec 32)
    (prefixBs bodyBs : List (BitVec 8))
    (hnoBoth : (fl &&& FLAG_LEFT_ADJ) = 0#32 ∨ (fl &&& FLAG_ZERO_PAD) = 0#32)
    (hbody : bodyBs.length ≤ p.toNat) :
    (formatPaddedOutput fl w p prefixBs bodyBs).length = max w.toNat (prefixBs.length + p.toNat) := by
  unfold formatPaddedOutput
  dsimp only
  have hpad : (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) = 0#32 ∨
      (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) = FLAG_ZERO_PAD ∨
      (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) = FLAG_LEFT_ADJ := by
    unfold FLAG_LEFT_ADJ FLAG_ZERO_PAD at hnoBoth ⊢
    rcases hnoBoth with h | h <;> bv_solve
  rcases hpad with h0 | hz | hl
  · have hne1 : (0#32 == FLAG_ZERO_PAD) = false := by decide
    have hne2 : (0#32 == FLAG_LEFT_ADJ) = false := by decide
    simp only [h0, beq_self_eq_true, hne1, hne2, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, List.length_append, List.length_nil]
    split <;> split <;> simp only [List.length_replicate, List.length_nil] <;> omega
  · have hne1 : (FLAG_ZERO_PAD == 0#32) = false := by decide
    have hne2 : (FLAG_ZERO_PAD == FLAG_LEFT_ADJ) = false := by decide
    simp only [hz, beq_self_eq_true, hne1, hne2, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, List.length_append, List.length_nil]
    split <;> split <;> simp only [List.length_replicate, List.length_nil] <;> omega
  · have hne1 : (FLAG_LEFT_ADJ == 0#32) = false := by decide
    have hne2 : (FLAG_LEFT_ADJ == FLAG_ZERO_PAD) = false := by decide
    simp only [hl, beq_self_eq_true, hne1, hne2, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, List.length_append, List.length_nil]
    split <;> split <;> simp only [List.length_replicate, List.length_nil] <;> omega

/-- Shared integer common tail (`+06c4..+0728`): computes effective precision `pEff` and
    clears `FLAG_ZERO_PAD` when explicit precision `xp = true`. -/
@[expose] def formatIntCommon (fl w p : BitVec 32) (xp : Bool)
    (argVal : BitVec 64) (prefixBs bodyBs : List (BitVec 8)) : List (BitVec 8) :=
  let fl' := if xp then fl &&& ~~~FLAG_ZERO_PAD else fl
  if argVal == 0#64 && p == 0#32 then
    formatPaddedOutput fl' w 0#32 prefixBs []
  else
    let minDigits := bodyBs.length + (if argVal == 0#64 then 1 else 0)
    let pNat := if p.toInt < 0 then 0 else p.toNat
    let pEff := max bodyBs.length (max minDigits pNat)
    formatPaddedOutput fl' w (BitVec.ofNat 32 pEff) prefixBs bodyBs

/-- Pure formatting for `%x` / `%X` (`t ∈ {'x', 'X'}`). -/
@[expose] def formatHexSpec (fl w p : BitVec 32) (xp : Bool)
    (t : BitVec 8) (argVal : BitVec 64) : List (BitVec 8) :=
  let lcMask := t &&& 0x20#8
  let bodyBs := fmtHexDigits argVal lcMask
  let prefixBs :=
    if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then
      if t == 0x58#8 then [0x30#8, 0x58#8] else [0x30#8, 0x78#8]
    else []
  formatIntCommon fl w p xp argVal prefixBs bodyBs

/-- Pure formatting for `%p` (promotes `p := max_u32(p, 16)`, `fl |= ALT_FORM`, `t := 'x'`). -/
@[expose] def formatPtrSpec (fl w p : BitVec 32) (xp : Bool) (argVal : BitVec 64) : List (BitVec 8) :=
  let p' := if 16#32 ≤ p then p else 16#32
  formatHexSpec (fl ||| FLAG_ALT_FORM) w p' xp 0x78#8 argVal

/-- Pure formatting for `%o`. -/
@[expose] def formatOctSpec (fl w p : BitVec 32) (xp : Bool) (argVal : BitVec 64) : List (BitVec 8) :=
  let bodyBs := fmtOctDigits argVal
  let p' :=
    if (fl &&& FLAG_ALT_FORM) != 0#32 && !(Int.ofNat bodyBs.length < p.toInt) then
      BitVec.ofNat 32 (bodyBs.length + 1)
    else p
  formatIntCommon fl w p' xp argVal [] bodyBs

/-- Pure formatting for `%d` / `%i`. -/
@[expose] def formatSignedDecSpec (fl w p : BitVec 32) (xp : Bool)
    (argVal : BitVec 64) : List (BitVec 8) :=
  let isNeg := argVal.getLsbD 63
  let absVal := if isNeg then -argVal else argVal
  let prefixBs :=
    if isNeg then [0x2d#8]
    else if (fl &&& FLAG_MARK_POS) != 0#32 then [0x2b#8]
    else if (fl &&& FLAG_PAD_POS) != 0#32 then [0x20#8]
    else []
  formatIntCommon fl w p xp absVal prefixBs (fmtDecDigits absVal)

/-- Pure formatting for `%u`. -/
@[expose] def formatUnsignedDecSpec (fl w p : BitVec 32) (xp : Bool)
    (argVal : BitVec 64) : List (BitVec 8) :=
  formatIntCommon fl w p xp argVal [] (fmtDecDigits argVal)

/-- Pure formatting for `%c`. -/
@[expose] def formatCharSpec (fl w : BitVec 32) (argVal : BitVec 64) : List (BitVec 8) :=
  formatPaddedOutput (fl &&& ~~~FLAG_ZERO_PAD) w 1#32 [] [argVal.truncate 8]

/-- Pure formatting for `%s` given resolved string slice `strBs` (already truncated to `strLen`). -/
@[expose] def formatStrSpec (fl w : BitVec 32) (strBs : List (BitVec 8)) : List (BitVec 8) :=
  formatPaddedOutput (fl &&& ~~~FLAG_ZERO_PAD) w (BitVec.ofNat 32 strBs.length) [] strBs

/-! ## 5. Structured Conversion Plan & `va_list` Argument Stream -/

/-- Parsed non-positional conversion specifier metadata (after `states` DFA, before `pop_arg`). -/
structure ParsedConvSpec where
  fl       : BitVec 32
  w        : BitVec 32
  p        : BitVec 32
  xp       : Bool
  ps       : Nat
  argType  : BitVec 32
  convChar : BitVec 8
  deriving DecidableEq

/-- Effective flags after clearing `FLAG_ZERO_PAD` whenever `FLAG_LEFT_ADJ` is set (`+045c..+0468`). -/
@[expose] def normalizeFlags (fl : BitVec 32) : BitVec 32 :=
  if (fl &&& FLAG_LEFT_ADJ) != 0#32 then fl &&& ~~~FLAG_ZERO_PAD else fl

theorem normalizeFlags_noBoth (fl : BitVec 32) :
    (normalizeFlags fl &&& FLAG_LEFT_ADJ) = 0#32 ∨
    (normalizeFlags fl &&& FLAG_ZERO_PAD) = 0#32 := by
  unfold normalizeFlags FLAG_LEFT_ADJ FLAG_ZERO_PAD
  by_cases h : (fl &&& 0x2000#32) = 0#32
  · left; simp [h]
  · right
    have hne : ((fl &&& 0x2000#32) != 0#32) = true := by simp [h]
    rw [hne]; simp; bv_solve

/-! ## 6. Bounded Output Sinks & Callees (`outBoundOk`, `PrintfOutSinkBounded`, `PrintfCoreCalleesBounded`) -/

/-- Optional upper bound on total bytes emitted to a `PrintfOutSinkBounded`:
    `none` means unbounded (e.g. `FILE *` streams or full-capacity `snprintf`);
    `some M` restricts every write so `acc.length + chunk.length ≤ M` (e.g. finite-buffer `sprintf`). -/
@[expose] def outBoundOk (outBound : Option Nat) (n : Nat) : Prop :=
  ∀ M, outBound = some M → n ≤ M

theorem outBoundOk_none (n : Nat) : outBoundOk none n :=
  fun _ h => by cases h

theorem outBoundOk_mono {b : Option Nat} {m n : Nat} (hle : m ≤ n) (h : outBoundOk b n) :
    outBoundOk b m :=
  fun M hM => Nat.le_trans hle (h M hM)

/-- Exact length of `formatPaddedOutput` whenever `FLAG_LEFT_ADJ` and `FLAG_ZERO_PAD` are not both set
    (as guaranteed by `normalizeFlags_noBoth`) and `bodyBs.length ≤ p.toNat`. -/
theorem formatPaddedOutput_length_eq (fl w p : BitVec 32) (prefixBs bodyBs : List (BitVec 8))
    (hnoBoth : (fl &&& FLAG_LEFT_ADJ) = 0#32 ∨ (fl &&& FLAG_ZERO_PAD) = 0#32)
    (hbodyLe : bodyBs.length ≤ p.toNat) :
    (formatPaddedOutput fl w p prefixBs bodyBs).length = max w.toNat (prefixBs.length + p.toNat) := by
  unfold formatPaddedOutput
  dsimp only
  have hdisj :
      let padFl := fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)
      ((padFl == 0#32) = true ∧ (padFl == FLAG_ZERO_PAD) = false ∧ (padFl == FLAG_LEFT_ADJ) = false) ∨
      ((padFl == 0#32) = false ∧ (padFl == FLAG_ZERO_PAD) = true ∧ (padFl == FLAG_LEFT_ADJ) = false) ∨
      ((padFl == 0#32) = false ∧ (padFl == FLAG_ZERO_PAD) = false ∧ (padFl == FLAG_LEFT_ADJ) = true) := by
    dsimp only [FLAG_LEFT_ADJ, FLAG_ZERO_PAD] at hnoBoth ⊢
    rcases hnoBoth with hL | hZ
    · by_cases hZ0 : (fl &&& 65536#32) = 0#32
      · left
        have heq : fl &&& (8192#32 ||| 65536#32) = 0#32 := by bv_solve
        rw [heq]; decide
      · right; left
        have heq : fl &&& (8192#32 ||| 65536#32) = 65536#32 := by bv_solve
        rw [heq]; decide
    · by_cases hL0 : (fl &&& 8192#32) = 0#32
      · left
        have heq : fl &&& (8192#32 ||| 65536#32) = 0#32 := by bv_solve
        rw [heq]; decide
      · right; right
        have heq : fl &&& (8192#32 ||| 65536#32) = 8192#32 := by bv_solve
        rw [heq]; decide
  dsimp only at hdisj
  simp only [List.length_append]
  rcases hdisj with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    (simp only [h0, h1, h2, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.length_nil, decide_eq_true_eq]
     split <;> split <;> simp only [List.length_nil, List.length_replicate] <;> omega)

/-- Abstract output stream bundle for `printf_core` Pass 2 with an optional byte-count cap `outBound`. -/
structure PrintfOutSinkBounded (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement) (ctx : SepProp) (padAddr : BitVec 64) (f : BitVec 64) where
  rest : List (BitVec 8) → SepProp
  outBound : Option Nat
  fwritexStk : Nat
  padStk : Nat
  fwritex_ok : ∀ (s : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (flags : BitVec 32)
      (acc : List (BitVec 8)),
      outBoundOk outBound (acc.length + bs.length) →
      AbiCallOk onExit (pl.symAddr "__fwritex") ctx
        (fwritexSinkSpec f s dq bs flags acc rest fwritexStk)
  pad_ok : ∀ (c : BitVec 8) (w l flags : BitVec 32) (acc : List (BitVec 8)),
      outBoundOk outBound (acc.length + (w.toInt - l.toInt).toNat) →
      AbiCallOk onExit padAddr ctx
        (padSinkSpec f c w l flags acc rest padStk)

/-- Lift an unbounded `PrintfOutSink` to a `PrintfOutSinkBounded` with `outBound := none`. -/
@[expose] def PrintfOutSink.toBounded {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : AtomSep.ObjLink.LinkPlacement} {ctx : SepProp} {padAddr f : BitVec 64}
    (s : PrintfOutSink onExit pl ctx padAddr f) :
    PrintfOutSinkBounded onExit pl ctx padAddr f where
  rest := s.rest
  outBound := none
  fwritexStk := s.fwritexStk
  padStk := s.padStk
  fwritex_ok x dq bs fl acc _ := s.fwritex_ok x dq bs fl acc
  pad_ok c w l fl acc _ := s.pad_ok c w l fl acc

/-- Abstract callee bundle for `printf_core` Pass 2 backed by a `PrintfOutSinkBounded`. -/
structure PrintfCoreCalleesBounded (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement) (ctx : SepProp)
    (padAddr popArgAddr fmtFpAddr : BitVec 64) (f : BitVec 64) where
  sink : PrintfOutSinkBounded onExit pl ctx padAddr f
  f64ToF128 : BitVec 64 → BitVec 128
  fmtFpOut : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 8)
  fmtFpPred : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Prop
  fmtFpStk : Nat
  strnlenStk : Nat
  popArg_ok : ∀ (argPtr ap stackPtr grTop vrTop : BitVec 64)
      (ty grOffs vrOffs : BitVec 32) (dqSrc : Dfrac) (oldArg rawBs : List (BitVec 8)),
      AbiCallOk onExit popArgAddr ctx
        (popArgCallSpec f64ToF128 argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs)
  strnlen_ok : ∀ (s maxLen : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (resLen : Nat),
      ((bs.length = maxLen.toNat ∧ resLen = (bytesFindIdx bs 0#8).getD bs.length) ∨
       (resLen < bs.length ∧ bs[resLen]? = some 0#8 ∧
        (∀ i < resLen, bs[i]? ≠ some 0#8) ∧ resLen ≤ maxLen.toNat ∧
        (((s.toNat + resLen) / 8 + 1) * 8 ≤ s.toNat + bs.length ∨ maxLen.toNat ≤ bs.length))) →
      AbiCallOk onExit (pl.symAddr "strnlen") ctx
        (strnlenCallSpec s maxLen dq bs resLen strnlenStk)
  fmtFp_ok : ∀ (y : BitVec 128) (w p fl t flags : BitVec 32) (acc : List (BitVec 8)),
      fmtFpPred y w p fl t →
      outBoundOk sink.outBound (acc.length + (fmtFpOut y w p fl t).length) →
      AbiCallOk onExit fmtFpAddr ctx
        (fmtFpSinkSpec f y w p fl t flags acc (fmtFpOut y w p fl t) sink.rest fmtFpStk)

/-- Lift an unbounded `PrintfCoreCallees` to `PrintfCoreCalleesBounded` with `outBound := none`. -/
@[expose] def PrintfCoreCallees.toBounded {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : AtomSep.ObjLink.LinkPlacement} {ctx : SepProp} {padAddr popArgAddr fmtFpAddr f : BitVec 64}
    (c : PrintfCoreCallees onExit pl ctx padAddr popArgAddr fmtFpAddr f) :
    PrintfCoreCalleesBounded onExit pl ctx padAddr popArgAddr fmtFpAddr f where
  sink := c.sink.toBounded
  f64ToF128 := c.f64ToF128
  fmtFpOut := c.fmtFpOut
  fmtFpPred := c.fmtFpPred
  fmtFpStk := c.fmtFpStk
  strnlenStk := c.strnlenStk
  popArg_ok := c.popArg_ok
  strnlen_ok := c.strnlen_ok
  fmtFp_ok y w p fl t flags acc hp _ := c.fmtFp_ok y w p fl t flags acc hp

end VerifiedLibraries.MuslRust.PrintfEngine
