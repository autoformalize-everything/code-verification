/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralSigned
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.StrDebugV4

/-!
# `<str as core::fmt::Debug>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.StrDebug`)

ProofLib V4 verification of `<str as core::fmt::Debug>::fmt`
(`rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom`) for arbitrary valid UTF-8 strings
(including empty strings, printable ASCII fast-path strings, escaped ASCII characters, and
multi-byte UTF-8 sequences), parameterized by an abstract callee contract
`EscapeDebugExtContract` for `core::char::methods::<impl char>::escape_debug_ext`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Pure UTF-8 & Debug-Escaping Model -/

/-- Bytes accepted on the unescaped printable-ASCII fast path of `<str as Debug>::fmt`:
    `0x20 ≤ b < 0x7f` excluding `'"'` (`0x22`) and `'\\'` (`0x5c`). -/
@[expose] def isPlainDebugAscii (b : BitVec 8) : Bool :=
  0x20 ≤ b.toNat && b.toNat < 0x7f && b != 0x22#8 && b != 0x5c#8

/-- Two-byte UTF-8 scalar value decoder. -/
@[expose] def decodeUtf8_2 (b0 b1 : BitVec 8) : BitVec 32 :=
  (((BitVec.zeroExtend 32 b0 &&& 0x1f#32) <<< 6) ||| (BitVec.zeroExtend 32 b1 &&& 0x3f#32))

/-- Three-byte UTF-8 scalar value decoder. -/
@[expose] def decodeUtf8_3 (b0 b1 b2 : BitVec 8) : BitVec 32 :=
  (((BitVec.zeroExtend 32 b0 &&& 0x0f#32) <<< 12) |||
   ((BitVec.zeroExtend 32 b1 &&& 0x3f#32) <<< 6) |||
   (BitVec.zeroExtend 32 b2 &&& 0x3f#32))

/-- Four-byte UTF-8 scalar value decoder. -/
@[expose] def decodeUtf8_4 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  (((BitVec.zeroExtend 32 b0 &&& 0x07#32) <<< 18) |||
   ((BitVec.zeroExtend 32 b1 &&& 0x3f#32) <<< 12) |||
   ((BitVec.zeroExtend 32 b2 &&& 0x3f#32) <<< 6) |||
   (BitVec.zeroExtend 32 b3 &&& 0x3f#32))

/-- Inductive UTF-8 well-formedness for a byte list: every codepoint has canonical byte width
    (`1..4`) and non-continuation lead byte. -/
inductive ValidUtf8 : List (BitVec 8) → Prop where
  | nil : ValidUtf8 []
  | cons1 (b : BitVec 8) (rest : List (BitVec 8)) :
      b.toNat < 0x80 → ValidUtf8 rest → ValidUtf8 (b :: rest)
  | cons2 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
      0xc2 ≤ b0.toNat → b0.toNat < 0xe0 →
      0x80 ≤ b1.toNat → b1.toNat < 0xc0 →
      ValidUtf8 rest → ValidUtf8 (b0 :: b1 :: rest)
  | cons3 (b0 b1 b2 : BitVec 8) (rest : List (BitVec 8)) :
      0xe0 ≤ b0.toNat → b0.toNat < 0xf0 →
      0x80 ≤ b1.toNat → b1.toNat < 0xc0 →
      0x80 ≤ b2.toNat → b2.toNat < 0xc0 →
      0x800 ≤ (decodeUtf8_3 b0 b1 b2).toNat →
      ValidUtf8 rest → ValidUtf8 (b0 :: b1 :: b2 :: rest)
  | cons4 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
      0xf0 ≤ b0.toNat → b0.toNat < 0xf8 →
      0x80 ≤ b1.toNat → b1.toNat < 0xc0 →
      0x80 ≤ b2.toNat → b2.toNat < 0xc0 →
      0x80 ≤ b3.toNat → b3.toNat < 0xc0 →
      0x10000 ≤ (decodeUtf8_4 b0 b1 b2 b3).toNat →
      ValidUtf8 rest → ValidUtf8 (b0 :: b1 :: b2 :: b3 :: rest)

/-- Every pure-ASCII byte list (`b < 0x80`) is valid UTF-8. -/
theorem ValidUtf8.of_ascii : ∀ {bs : List (BitVec 8)}, (∀ b ∈ bs, b.toNat < 0x80) → ValidUtf8 bs
  | [], _ => .nil
  | b :: rest, h =>
    .cons1 b rest (h b (List.mem_cons_self ..))
      (ValidUtf8.of_ascii fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Abstract result of `core::char::methods::<impl char>::escape_debug_ext(c, 0x10001)` as
    observed by `<str as core::fmt::Debug>::fmt`. -/
inductive EscapeDebugResult where
  /-- Unescaped single character (`(back - front) & 0xff = 1`): stays in the current unescaped
      slice without flushing. -/
  | unescaped
  /-- Escaped byte-slice variant (`front + buf.length ≤ 12`, `back = front + buf.length < 0x81`,
      `buf.length ≠ 1`). -/
  | bytes (front : Nat) (buf : List (BitVec 8))
      (hfront : front + buf.length ≤ 12) (hlen : buf.length ≠ 1)
  /-- Single ASCII char fallback variant (`back ≥ 0x81`, `(back - front) & 0xff ≠ 1`). -/
  | singleChar (ch : BitVec 32) (hch : ch.toNat < 0x80)

/-- Layout invariant connecting the 16-byte `EscapeDebug` stack buffer written by
    `escape_debug_ext` to an abstract `EscapeDebugResult`. -/
@[expose] def EscapeBufMatches (raw : List (BitVec 8)) (res : EscapeDebugResult) : Prop :=
  raw.length = 16 ∧
  match res with
  | .unescaped =>
      raw.getD 13 0#8 - raw.getD 12 0#8 = 1#8
  | .bytes front buf _ _ =>
      (raw.getD 12 0#8).toNat = front ∧
      (raw.getD 13 0#8).toNat = front + buf.length ∧
      List.take buf.length (List.drop front raw) = buf
  | .singleChar ch _ =>
      0x81 ≤ (raw.getD 13 0#8).toNat ∧
      raw.getD 13 0#8 - raw.getD 12 0#8 ≠ 1#8 ∧
      word32OfBytesLE raw 0 = ch

/-- Abstract callee contract for `core::char::methods::<impl char>::escape_debug_ext`
    (`rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtomId`), decoupling
    `<str as Debug>::fmt` from the verification of `escape_debug_ext`. -/
structure EscapeDebugExtContract (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) where
  stackNeed : Nat
  escapeFn : BitVec 32 → EscapeDebugResult
  hok : ∀ (outPtr : BitVec 64) (c : BitVec 32),
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtomId)
      ctx
      { stackNeed := stackNeed
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧
            rb.x1.truncate 32 = c ∧
            rb.x2.truncate 32 = 0x10001#32 ∧
            outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 16
        post := fun _ _ =>
          ∃ₛ raw : List (BitVec 8),
            ⌜EscapeBufMatches raw (escapeFn c)⌝ ∗
            ptsTo outPtr .full raw }

/-- Sequential short-circuiting composition of a list of `fmt::Write` chunks. -/
@[expose] def WriteSeqRel {σ : Type} (onWrite : σ → List (BitVec 8) → σ → Bool → Prop) :
    List (List (BitVec 8)) → σ → σ → Bool → Prop
  | [], s, s', failed => s' = s ∧ failed = false
  | c :: cs, s, s', failed =>
      ∃ s1 f1, onWrite s c s1 f1 ∧
        if f1 then s' = s1 ∧ failed = true else WriteSeqRel onWrite cs s1 s' failed

/-- Chunk sequence emitted by the body loop of `<str as Debug>::fmt` for `bs` with pending
    unescaped prefix `run`. -/
@[expose] def strDebugBodyChunks (escFn : BitVec 32 → EscapeDebugResult)
    (run : List (BitVec 8)) : List (BitVec 8) → List (List (BitVec 8))
  | [] => [run]
  | b0 :: rest =>
      if b0.toNat < 0x80 then
        if isPlainDebugAscii b0 then
          strDebugBodyChunks escFn (run ++ [b0]) rest
        else
          match escFn (BitVec.zeroExtend 32 b0) with
          | .unescaped => strDebugBodyChunks escFn (run ++ [b0]) rest
          | .bytes _ buf _ _ => run :: buf :: strDebugBodyChunks escFn [] rest
          | .singleChar ch _ => run :: [ch.truncate 8] :: strDebugBodyChunks escFn [] rest
      else if b0.toNat < 0xe0 then
        match rest with
        | b1 :: rest' =>
            match escFn (decodeUtf8_2 b0 b1) with
            | .unescaped => strDebugBodyChunks escFn (run ++ [b0, b1]) rest'
            | .bytes _ buf _ _ => run :: buf :: strDebugBodyChunks escFn [] rest'
            | .singleChar ch _ => run :: [ch.truncate 8] :: strDebugBodyChunks escFn [] rest'
        | [] => [run]
      else if b0.toNat < 0xf0 then
        match rest with
        | b1 :: b2 :: rest' =>
            match escFn (decodeUtf8_3 b0 b1 b2) with
            | .unescaped => strDebugBodyChunks escFn (run ++ [b0, b1, b2]) rest'
            | .bytes _ buf _ _ => run :: buf :: strDebugBodyChunks escFn [] rest'
            | .singleChar ch _ => run :: [ch.truncate 8] :: strDebugBodyChunks escFn [] rest'
        | _ => [run]
      else
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
            match escFn (decodeUtf8_4 b0 b1 b2 b3) with
            | .unescaped => strDebugBodyChunks escFn (run ++ [b0, b1, b2, b3]) rest'
            | .bytes _ buf _ _ => run :: buf :: strDebugBodyChunks escFn [] rest'
            | .singleChar ch _ => run :: [ch.truncate 8] :: strDebugBodyChunks escFn [] rest'
        | _ => [run]

/-- Complete chunk sequence emitted by `<str as Debug>::fmt`: opening `'"'`, body chunks, and
    closing `'"'`. -/
@[expose] def strDebugChunks (escFn : BitVec 32 → EscapeDebugResult)
    (bs : List (BitVec 8)) : List (List (BitVec 8)) :=
  [0x22#8] :: strDebugBodyChunks escFn [] bs ++ [[0x22#8]]

/-- For plain printable ASCII strings (no `'"'`, `'\\'`, or control/non-ASCII bytes),
    `strDebugChunks` emits `[[0x22], bs, [0x22]]` independent of `escFn`. -/
theorem strDebugChunks_plain_ascii (escFn : BitVec 32 → EscapeDebugResult)
    (bs : List (BitVec 8)) (h : ∀ b ∈ bs, isPlainDebugAscii b = true) :
    strDebugChunks escFn bs = [[0x22#8], bs, [0x22#8]] := by
  suffices ∀ (run rest : List (BitVec 8)), (∀ b ∈ rest, isPlainDebugAscii b = true) →
      strDebugBodyChunks escFn run rest = [run ++ rest] by
    simp [strDebugChunks, this [] bs h]
  intro run rest
  induction rest generalizing run with
  | nil => intro _; simp [strDebugBodyChunks]
  | cons b tl ih =>
    intro hall
    have hb : isPlainDebugAscii b = true := hall b (List.mem_cons_self ..)
    have hlt : b.toNat < 0x80 := by
      simp only [isPlainDebugAscii, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
    rw [strDebugBodyChunks.eq_def]
    simp only [hlt, ite_true, hb]
    rw [ih (run ++ [b]) (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    simp

/-! ## 2. Specification -/

/-- AAPCS64 contract for `<str as core::fmt::Debug>::fmt` over any valid UTF-8 slice and
    any `Formatter` backed by `FmtWriteStrCharVtable` and an abstract `escape_debug_ext` contract. -/
@[expose] def strDebugSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := 144 + Nat.max esc.stackNeed (Nat.max vt.stackNeed vt.writeCharStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = fmtPtr ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 64 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ValidUtf8 bs⌝ ∗
    ptsTo strPtr sdq bs ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo strPtr sdq bs ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames strDebugSpec

/-! ## 3. Private Pure, Bitvector, & Spatial Helpers -/

private theorem writeSeqRel_cons_fail {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {c : List (BitVec 8)} {cs : List (List (BitVec 8))} {s s1 : σ}
    (h : onWrite s c s1 true) :
    WriteSeqRel onWrite (c :: cs) s s1 true :=
  ⟨s1, true, h, rfl, rfl⟩

private theorem writeSeqRel_cons_ok {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {c : List (BitVec 8)} {cs : List (List (BitVec 8))} {s s1 s' : σ} {failed : Bool}
    (h1 : onWrite s c s1 false) (hrest : WriteSeqRel onWrite cs s1 s' failed) :
    WriteSeqRel onWrite (c :: cs) s s' failed :=
  ⟨s1, false, h1, hrest⟩

private theorem writeSeqRel_singleton {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {c : List (BitVec 8)} {s s' : σ} {failed : Bool}
    (h : onWrite s c s' failed) :
    WriteSeqRel onWrite [c] s s' failed := by
  refine ⟨s', failed, h, ?_⟩
  cases failed <;> simp [WriteSeqRel]

private theorem writeSeqRel_append_fail {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {cs1 cs2 : List (List (BitVec 8))} {s s' : σ}
    (h : WriteSeqRel onWrite cs1 s s' true) :
    WriteSeqRel onWrite (cs1 ++ cs2) s s' true := by
  induction cs1 generalizing s with
  | nil => simp [WriteSeqRel] at h
  | cons c tl ih =>
    rcases h with ⟨s1, f1, hw, hrest⟩
    refine ⟨s1, f1, hw, ?_⟩
    cases f1 with
    | true => exact hrest
    | false => exact ih hrest

private theorem writeSeqRel_append_ok {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {cs1 cs2 : List (List (BitVec 8))} {s s1 s' : σ} {failed : Bool}
    (h1 : WriteSeqRel onWrite cs1 s s1 false)
    (h2 : WriteSeqRel onWrite cs2 s1 s' failed) :
    WriteSeqRel onWrite (cs1 ++ cs2) s s' failed := by
  induction cs1 generalizing s with
  | nil =>
    rcases h1 with ⟨rfl, _⟩
    exact h2
  | cons c tl ih =>
    rcases h1 with ⟨sm, fm, hw, hrest⟩
    cases fm with
    | true => simp at hrest
    | false => exact ⟨sm, false, hw, ih hrest⟩

private theorem ptsTo_fmt24_eq {p : BitVec 64} {dq : Dfrac}
    {dataPtr vtablePtr : BitVec 64} {flags : BitVec 32} {width prec : BitVec 16}
    (hbnd : p.toNat + 24 ≤ 2 ^ 64) :
    ptsTo p dq (formatterBytes dataPtr vtablePtr flags width prec) =
      (ptsTo p dq (leBytes64 dataPtr) ∗
       ptsTo (p + 8#64) dq (leBytes64 vtablePtr) ∗
       ptsTo (p + 16#64) dq (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec)) := by
  have hlen8 : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => rfl
  have hlen16 : (leBytes64 vtablePtr ++ (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec)).length = 16 := by
    simp [leBytes64, leBytes32, leBytes16]
  have h1 : ptsTo p dq (formatterBytes dataPtr vtablePtr flags width prec) =
      (ptsTo p dq (leBytes64 dataPtr) ∗
       ptsTo (p + 8#64) dq (leBytes64 vtablePtr ++ (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec))) := by
    have h := ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes64 dataPtr)
      (bs2 := leBytes64 vtablePtr ++ (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec))
      (by rw [hlen8, hlen16]; omega)
    simpa [formatterBytes, List.append_assoc, hlen8] using h
  have h2 : ptsTo (p + 8#64) dq (leBytes64 vtablePtr ++ (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec)) =
      (ptsTo (p + 8#64) dq (leBytes64 vtablePtr) ∗
       ptsTo (p + 16#64) dq (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec)) := by
    have hp8 : (p + 8#64).toNat + 16 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega : p.toNat + 8 < 2 ^ 64)]; omega
    have h := ptsTo_append (addr := p + 8#64) (dq := dq) (bs1 := leBytes64 vtablePtr)
      (bs2 := leBytes32 flags ++ leBytes16 width ++ leBytes16 prec)
      (by simp only [List.length_append, hlen8, leBytes32, leBytes16, List.length_cons,
            List.length_nil]; omega)
    rwa [show p + 8#64 + BitVec.ofNat 64 (leBytes64 vtablePtr).length = p + 16#64 by
      rw [hlen8, BitVec.add_assoc]; rfl] at h
  exact h1.trans (congrArg (ptsTo p dq (leBytes64 dataPtr) ∗ ·) h2)

private theorem ptsToUninit_48_split (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  have h3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  have h4 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  have ha16 : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : (p + 16#64) + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha32 : (p + 24#64) + 8#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha16] at h2; rw [ha24] at h3; rw [ha32] at h4
  rw [h1, h2, h3, h4]

private def strDebugStackSlots (ab0 writeCharFn vtablePtr dataPtr lenBv : BitVec 64) : SepProp :=
  ptsTo ab0 .full (leBytes64 writeCharFn) ∗
  ptsTo (ab0 + 8#64) .full (leBytes64 vtablePtr) ∗
  ptsTo (ab0 + 16#64) .full (leBytes64 dataPtr) ∗
  ptsTo (ab0 + 24#64) .full (leBytes64 lenBv) ∗
  (|==> ptsToUninit (ab0 + 32#64) 16)

private theorem strDebugStackSlots_reclaim (ab0 wc vt data len : BitVec 64) :
    strDebugStackSlots ab0 wc vt data len ⊢ |==> ptsToUninit ab0 48 := by
  dsimp only [strDebugStackSlots]
  have h0 : ptsTo ab0 .full (leBytes64 wc) ⊢ |==> ptsToUninit ab0 8 := ptsTo_uninit_of_full ab0 _
  have h1 : ptsTo (ab0 + 8#64) .full (leBytes64 vt) ⊢ |==> ptsToUninit (ab0 + 8#64) 8 :=
    ptsTo_uninit_of_full (ab0 + 8#64) _
  have h2 : ptsTo (ab0 + 16#64) .full (leBytes64 data) ⊢ |==> ptsToUninit (ab0 + 16#64) 8 :=
    ptsTo_uninit_of_full (ab0 + 16#64) _
  have h3 : ptsTo (ab0 + 24#64) .full (leBytes64 len) ⊢ |==> ptsToUninit (ab0 + 24#64) 8 :=
    ptsTo_uninit_of_full (ab0 + 24#64) _
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (Entails.refl _))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [ptsToUninit_48_split ab0]
  exact Entails.refl _

private theorem stackSlot16_reclaim (ab0 data : BitVec 64) :
    (ptsTo (ab0 + 16#64) .full (leBytes64 data) ∗
      (ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 8#64) 8 ∗
       ptsToUninit (ab0 + 24#64) 8 ∗ ptsToUninit (ab0 + 32#64) 16)) ⊢
    |==> ptsToUninit ab0 48 := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (ab0 + 16#64) (leBytes64 data))) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [ptsToUninit_48_split ab0]
  sep_perm

private theorem getElem_drop_eq {bs : List (BitVec 8)} {fromIdx i : Nat} {b : BitVec 8}
    (hfrom : fromIdx ≤ i) (hi : i < bs.length) (hb : bs[i] = b) :
    (List.drop fromIdx bs)[i - fromIdx]'(by simp; omega) = b := by
  have h0 : (List.drop fromIdx bs)[i - fromIdx]? = some b := by
    rw [List.getElem?_drop, show fromIdx + (i - fromIdx) = i by omega,
      List.getElem?_eq_getElem hi, hb]
  rw [List.getElem?_eq_getElem (by simp; omega)] at h0
  exact Option.some.inj h0

private theorem readSlice_one_getElem {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    AtomSep.Pure.readSlice bs i 1 = [bs[i]] := by
  rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

private theorem readSlice_take_drop {bs : List (BitVec 8)} {off len : Nat} :
    AtomSep.Pure.readSlice bs off len = List.take len (List.drop off bs) := rfl

private theorem validUtf8_head_non_cont {xs : List (BitVec 8)} {b : BitVec 8} {tl : List (BitVec 8)}
    (hv : ValidUtf8 xs) (heq : xs = b :: tl) : b.toNat < 0x80 ∨ 0xc0 ≤ b.toNat := by
  cases hv with
  | nil => cases heq
  | cons1 b' _ hlt _ => cases heq; exact Or.inl hlt
  | cons2 b0 _ _ hlo _ _ _ _ => cases heq; exact Or.inr (by omega)
  | cons3 b0 _ _ _ hlo _ _ _ _ _ _ _ => cases heq; exact Or.inr (by omega)
  | cons4 b0 _ _ _ _ hlo _ _ _ _ _ _ _ _ _ => cases heq; exact Or.inr (by omega)

private theorem validUtf8_append {xs ys : List (BitVec 8)} (hx : ValidUtf8 xs) (hy : ValidUtf8 ys) :
    ValidUtf8 (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons1 b r h1 _ ih => exact .cons1 b (r ++ ys) h1 ih
  | cons2 b0 b1 r h1 h2 h3 h4 _ ih => exact .cons2 b0 b1 (r ++ ys) h1 h2 h3 h4 ih
  | cons3 b0 b1 b2 r h1 h2 h3 h4 h5 h6 h7 _ ih =>
    exact .cons3 b0 b1 b2 (r ++ ys) h1 h2 h3 h4 h5 h6 h7 ih
  | cons4 b0 b1 b2 b3 r h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih =>
    exact .cons4 b0 b1 b2 b3 (r ++ ys) h1 h2 h3 h4 h5 h6 h7 h8 h9 ih

private theorem bit0_and_ne_zero_of_trunc32 {rv : BitVec 64} {failed : Bool}
    (h : rv.truncate 32 = if failed then 1#32 else 0#32) :
    ((rv &&& 1#64) != 0#64) = failed := by
  have h1 : (rv &&& 1#64).toNat = rv.toNat % 2 := by
    rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
  have hmod : rv.toNat % 2 = (rv.truncate 32).toNat % 2 := by
    simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]
  rw [h] at hmod
  cases failed with
  | true =>
    simp only [↓reduceIte, BitVec.toNat_ofNat] at hmod
    simp only [bne_iff_ne, ne_eq]
    intro hz; have := congrArg BitVec.toNat hz; rw [h1] at this; simp at this; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] at hmod
    simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [h1, hmod]; rfl

private theorem bit0_and_eq_zero_of_trunc32 {rv : BitVec 64} {failed : Bool}
    (h : rv.truncate 32 = if failed then 1#32 else 0#32) :
    ((rv &&& 1#64) == 0#64) = !failed := by
  have hne := bit0_and_ne_zero_of_trunc32 h
  cases failed with
  | true => simp [bne_iff_ne] at hne; exact beq_false_of_ne hne
  | false => simp [bne_eq_false_iff_eq] at hne; simp [hne]

open ProofLib.V4 in
private theorem ovf_addU_plain_v4 (b : BitVec 8) :
    evalOvfPred .addU .w32 (BitVec.zeroExtend 32 b - 0x7f#32) 0x5f#32 =
      decide (0x20 ≤ b.toNat ∧ b.toNat < 0x7f) := by
  revert b; decide +kernel

open ProofLib.V4 in
private theorem non_cont_v4_cond (b : BitVec 8) :
    let s := BitVec.signExtend 32 b
    let a := s + 0x41#32
    ((a != 0#32) && !((evalCmpPred .slt .w32 a 0#32) ^^ evalOvfPred .addS .w32 s 0x41#32)) =
      decide (b.toNat < 0x80 ∨ 0xc0 ≤ b.toNat) := by
  dsimp only
  revert b; decide +kernel

private theorem sext32_bit31_ne_zero (b : BitVec 8) :
    ((BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 0x80000000#64) != 0#64) =
      decide (0x80 ≤ b.toNat) := by
  revert b; decide +kernel

private theorem sext32_and_ff_eq_zext (b : BitVec 8) :
    BitVec.signExtend 32 b &&& 0xff#32 = BitVec.zeroExtend 32 b := by
  revert b; decide +kernel

open ProofLib.V4 in
private theorem insertBits_utf8_2 (b0 b1 : BitVec 8) :
    bvInsertBits 6 5 (BitVec.zeroExtend 32 b1 &&& 0x3f#32) (BitVec.zeroExtend 32 b0) =
      decodeUtf8_2 b0 b1 := by
  unfold bvInsertBits decodeUtf8_2; bv_solve

private theorem decodeUtf8_3_v4 {b0 b1 b2 : BitVec 8}
    (hlo : 0xe0 ≤ b0.toNat) (hhi : b0.toNat < 0xf0) :
    (((BitVec.zeroExtend 32 b2 &&& 0x3f#32) |||
        ((BitVec.zeroExtend 32 b1 &&& 0x3f#32) <<< 6)) |||
      ((BitVec.zeroExtend 32 b0 &&& 0x1f#32) <<< 12)) =
    decodeUtf8_3 b0 b1 b2 := by
  have hb0_mask : BitVec.zeroExtend 32 b0 &&& 0x1f#32 = BitVec.zeroExtend 32 b0 &&& 0x0f#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
      show (0x1f : Nat) % 2 ^ 32 = 2 ^ 5 - 1 by decide,
      show (0x0f : Nat) % 2 ^ 32 = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [hb0_mask]
  unfold decodeUtf8_3
  bv_solve

open ProofLib.V4 in
private theorem insertBits_utf8_4 (b0 b1 b2 b3 : BitVec 8) :
    bvInsertBits 18 3
      ((BitVec.zeroExtend 32 b3 &&& 0x3f#32) |||
        (((BitVec.zeroExtend 32 b2 &&& 0x3f#32) |||
          ((BitVec.zeroExtend 32 b1 &&& 0x3f#32) <<< 6)) <<< 6))
      (BitVec.zeroExtend 32 b0 &&& 0x1f#32) =
    decodeUtf8_4 b0 b1 b2 b3 := by
  unfold bvInsertBits decodeUtf8_4; bv_solve

private theorem decodeUtf8_2_bounds {b0 b1 : BitVec 8}
    (hlo : 0xc2 ≤ b0.toNat) (hhi : b0.toNat < 0xe0) :
    0x80 ≤ (decodeUtf8_2 b0 b1).toNat ∧ (decodeUtf8_2 b0 b1).toNat < 0x800 := by
  have hb1 := b1.isLt
  unfold decodeUtf8_2
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
    show (0x1f : Nat) % 2 ^ 32 = 2 ^ 5 - 1 by decide,
    show (0x3f : Nat) % 2 ^ 32 = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : b0.toNat % 2 ^ 5 * 2 ^ 6 < 2 ^ 32),
    Nat.mul_comm (b0.toNat % 2 ^ 5) (2 ^ 6),
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide) : b1.toNat % 2 ^ 6 < 2 ^ 6)]
  omega

private theorem decodeUtf8_3_lt {b0 b1 b2 : BitVec 8} :
    (decodeUtf8_3 b0 b1 b2).toNat < 0x10000 := by
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
  unfold decodeUtf8_3
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32),
    show (0x0f : Nat) % 2 ^ 32 = 2 ^ 4 - 1 by decide,
    show (0x3f : Nat) % 2 ^ 32 = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : b0.toNat % 2 ^ 4 * 2 ^ 12 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat % 2 ^ 6 * 2 ^ 6 < 2 ^ 32)]
  exact Nat.or_lt_two_pow (n := 16) (Nat.or_lt_two_pow (n := 16) (by omega) (by omega)) (by omega)

private theorem diff_mask_eq1_iff (b13 b12 : BitVec 8) :
    (((BitVec.zeroExtend 32 b13 - BitVec.zeroExtend 32 b12) &&& 0xff#32) == 1#32) =
      (b13 - b12 == 1#8) := by
  have h13 := b13.isLt; have h12 := b12.isLt
  have hL : ((BitVec.zeroExtend 32 b13 - BitVec.zeroExtend 32 b12) &&& 0xff#32).toNat =
      (b13 - b12).toNat := by
    simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b13.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b12.toNat < 2 ^ 32),
      show (0xff : Nat) % 2 ^ 32 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  by_cases h : b13 - b12 = 1#8
  · simp only [h, beq_self_eq_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [hL, h]; rfl
  · simp only [beq_false_of_ne h, beq_eq_false_iff_ne]
    intro heq; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat heq; rw [hL] at this; exact this

private theorem bv8_sub_ne_one_of_nat {b13 b12 : BitVec 8} {front len : Nat}
    (h12 : b12.toNat = front) (h13 : b13.toNat = front + len)
    (hf : front + len ≤ 12) (hlen : len ≠ 1) :
    b13 - b12 ≠ 1#8 := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_sub, h12, h13] at hnat
  simp at hnat; omega

private theorem getD_eq_getElem_of_lt {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    bs.getD i 0#8 = bs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem word32OfBytesLE_take4 {raw : List (BitVec 8)} (h : 4 ≤ raw.length) :
    word32OfBytesLE (List.take 4 raw) 0 = word32OfBytesLE raw 0 := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tl⟩⟩⟩⟩ <;> simp at h
  simp [word32OfBytesLE]

private theorem utf8_charLen_range (c : BitVec 32) :
    let n := if c.toNat < 0x80 then 1 else if c.toNat < 0x800 then 2 else if c.toNat < 0x10000 then 3 else 4
    1 ≤ n ∧ n ≤ 4 := by
  dsimp only
  by_cases h1 : c.toNat < 0x80
  · simp [h1]
  · by_cases h2 : c.toNat < 0x800
    · simp [h1, h2]
    · by_cases h3 : c.toNat < 0x10000 <;> simp [h1, h2, h3]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have : BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [← this, BitVec.add_sub_cancel]

private theorem bv64_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ule_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

private theorem bv64_ne_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

private theorem trunc32_zext64 (c : BitVec 32) :
    (BitVec.zeroExtend 64 c).truncate 32 = c :=
  BitVec.setWidth_setWidth_of_le c (by decide)

/-! ## 4. ProofLib V4 Pure-Block & WP Helpers -/

section StrDebugV4Proof
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges AtomSep.ABI.V2

/-- Shared V4 `envCtx` contract bundle for `<str as core::fmt::Debug>::fmt`. -/
private structure StrDebugEnvCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (dataPtr : BitVec 64) (envCtx : Arm64EnvCtx) : Prop where
  hEsc : ∀ (outPtr : BitVec 64) (c : BitVec 32),
    envCtx.calls 0 (ccId_gpr 3 0)
      { cc := ccId_gpr 3 0
        pre := fun cargs =>
          ⌜cargs = [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 c), .int .w64 0x10001#64] ∧
            outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          (|==> ptsToUninit outPtr 16)
        post := fun _ rets =>
          ⌜rets = []⌝ ∗
          ∃ₛ raw : List (BitVec 8),
            ⌜EscapeBufMatches raw (esc.escapeFn c)⌝ ∗
            ptsTo outPtr .full raw }
  hWC : ∀ (ch : BitVec 32) (sIn : σ), ch.toNat < 0x80 →
    envCtx.callsInd vt.writeCharFn (ccId_gpr 2 1)
      { cc := ccId_gpr 2 1
        pre := fun cargs =>
          ⌜cargs = [.int .w64 dataPtr, .int .w64 (BitVec.zeroExtend 64 ch)]⌝ ∗
          vt.recv dataPtr sIn false
        post := fun _ rets =>
          ∃ₛ failed : Bool, ∃ₛ sOut : σ, ∃ₛ rv : BitVec 64,
            ⌜vt.onWrite sIn [ch.truncate 8] sOut failed ∧
              rets = [.int .w64 rv] ∧
              rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr sOut failed }
  hWS : ∀ (bufPtr : BitVec 64) (bdq : Dfrac) (chunk : List (BitVec 8)) (sIn : σ),
    envCtx.callsInd vt.writeStrFn (ccId_gpr 3 1)
      { cc := ccId_gpr 3 1
        pre := fun cargs =>
          ⌜cargs = [.int .w64 dataPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 chunk.length)] ∧
            bufPtr.toNat + chunk.length ≤ 2 ^ 64⌝ ∗
          ptsTo bufPtr bdq chunk ∗
          vt.recv dataPtr sIn false
        post := fun _ rets =>
          ptsTo bufPtr bdq chunk ∗
          ∃ₛ failed : Bool, ∃ₛ sOut : σ, ∃ₛ rv : BitVec 64,
            ⌜vt.onWrite sIn chunk sOut failed ∧
              rets = [.int .w64 rv] ∧
              rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr sOut failed }

/-- Canonical V4 postcondition for `strDebug_l2`. -/
private def strDebugV4Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes strDebug_l2.allocas ab ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ rv : BitVec 64,
        ⌜WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed ∧
          rets = [.int .w64 rv] ∧
          rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed)

/-- Block 51 -> Block 53: error exit returning `1#64`. -/
private theorem str_debug_blk51
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s s' : σ)
    (stackRes : SepProp) (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hReclaim : stackRes ⊢ |==> ptsToUninit (ab 0) 48)
    (hfail : WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' true) :
    (ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr s' true ∗
      stackRes) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 51 [] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, Option.getD]
  wp_erased_enter
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, Option.getD,
    strDebugV4Post]
  have halloc_eq : strDebug_l2.allocas = [{ size := 48, align := 8 }] := rfl
  rw [halloc_eq]; dsimp only [allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm : _ ⊢
      stackRes ∗ (ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr s' true)) ?_
  refine Entails.trans (sepConj_mono_left _ hReclaim) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans ?_
    (sepConj_mono_left _ (by rw [sepConj_emp]; exact pure_sepConj_intro_left hab_bnd (Entails.refl _)))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ true)
  refine Entails.trans ?_ (sepExists_intro _ s')
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  exact pure_sepConj_intro_left ⟨hfail, rfl, rfl⟩ (Entails.refl _)

/-- Block 52 -> Block 53: emit closing `'"'` via `vt.writeCharFn` and return its result. -/
private theorem str_debug_blk52
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (stackRes : SepProp) (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hReclaim : stackRes ⊢ |==> ptsToUninit (ab 0) 48)
    (hdone : ∀ s' failed, vt.onWrite sCur [0x22#8] s' failed →
      WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed) :
    (ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      stackRes) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 52
      [.int .w64 dataPtr, .int .w64 vt.writeCharFn] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
    (F := ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      stackRes)
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      exact ec.hWC 0x22#32 sCur (by decide)) ?_ fun retVals => ?_
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    simp only [BitVec.zero_or]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl (Entails.refl _)))
    sep_perm
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun failed => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rv => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
    rintro ⟨hw, rfl, hrv⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, Option.getD]
    wp_erased_enter
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, Option.getD,
      strDebugV4Post]
    have halloc_eq : strDebug_l2.allocas = [{ size := 48, align := 8 }] := rfl
    rw [halloc_eq]; dsimp only [allocaRes, allocaResAux]
    refine Entails.trans (by sep_perm : _ ⊢
        stackRes ∗ (ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr s' failed)) ?_
    refine Entails.trans (sepConj_mono_left _ hReclaim) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_
      (sepConj_mono_left _ (by rw [sepConj_emp]; exact pure_sepConj_intro_left hab_bnd (Entails.refl _)))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ failed)
    refine Entails.trans ?_ (sepExists_intro _ s')
    refine Entails.trans ?_ (sepExists_intro _ rv)
    exact pure_sepConj_intro_left ⟨hdone s' failed hw, rfl, hrv⟩ (Entails.refl _)

/-- Block 50: flush trailing slice `bs.drop fromIdx` via `vt.writeStrFn`, then Block 52 or Block 51. -/
private theorem str_debug_blk50
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (stackRest : SepProp) (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hReclaim : (ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗ stackRest) ⊢ |==> ptsToUninit (ab 0) 48)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (fromIdx : Nat) (hfrom : fromIdx ≤ bs.length)
    (hdone : ∀ s' failed,
      WriteSeqRel vt.onWrite [List.drop fromIdx bs, [0x22#8]] sCur s' failed →
      WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
      stackRest) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 50
      [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 vt.writeCharFn,
       .int .w64 (BitVec.ofNat 64 fromIdx), .int .w64 vt.vtablePtr,
       .int .w64 strPtr] := by
  wp_erased_enter; wp_erased_pure
  -- Load dataPtr from ab 0 + 16
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗ stackRest)) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
    (a := ab 0 + 16#64) (dq := .full) (bs := leBytes64 dataPtr) rfl (by simp [MemW.bytes]) ?_
  have hdec_dp : Val.decodeLE .w64 (leBytes64 dataPtr) = .int .w64 dataPtr := by
    simp [Val.decodeLE, word64OfBytesLE_leBytes64]
  rw [hdec_dp]
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  wp_erased_pure
  -- Load writeStrFn from vt.vtablePtr + 0x18
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      (ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗ stackRest)) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
    (a := vt.vtablePtr + 0x18#64) (dq := .discarded) (bs := leBytes64 vt.writeStrFn)
    rfl (by simp [MemW.bytes]) ?_
  have hdec_ws : Val.decodeLE .w64 (leBytes64 vt.writeStrFn) = .int .w64 vt.writeStrFn := by
    simp [Val.decodeLE, word64OfBytesLE_leBytes64]
  rw [hdec_ws]
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  wp_erased_pure
  have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 fromIdx =
      BitVec.ofNat 64 (List.drop fromIdx bs).length := by
    rw [List.length_drop, bv64_ofNat_sub hfrom]
  have hslice_eq : AtomSep.Pure.readSlice bs fromIdx (bs.length - fromIdx) = List.drop fromIdx bs := by
    simp [AtomSep.Pure.readSlice]
    exact List.take_of_length_le (by simp)
  have hfocus := ptsTo_focus_eq_simplified (base := strPtr)
    (addr := strPtr + BitVec.ofNat 64 fromIdx) (dq := sdq) (fullBs := bs)
    (off := fromIdx) (len := bs.length - fromIdx) (sliceBs := List.drop fromIdx bs)
    rfl (by omega) hslice_eq
  have hptr_bnd : (strPtr + BitVec.ofNat 64 fromIdx).toNat + (List.drop fromIdx bs).length ≤ 2 ^ 64 := by
    rw [List.length_drop]
    by_cases hfe : fromIdx = bs.length
    · rw [hfe, Nat.sub_self, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : fromIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : strPtr.toNat + fromIdx < 2 ^ 64)]
      omega
  refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
    (F := PtsToFocusedRest strPtr sdq bs fromIdx (bs.length - fromIdx) ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗ stackRest)
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      exact ec.hWS (strPtr + BitVec.ofNat 64 fromIdx) sdq (List.drop fromIdx bs) sCur)
    ?_ fun retVals => ?_
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [hsub, hfocus]
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hptr_bnd⟩ (Entails.refl _)))
    sep_perm
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ failed1 : Bool, ∃ₛ s1 : σ, ∃ₛ rv1 : BitVec 64,
          ⌜vt.onWrite sCur (List.drop fromIdx bs) s1 failed1 ∧
            retVals = [.int .w64 rv1] ∧
            rv1.truncate 32 = (if failed1 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s1 failed1) ∗
        ((ptsTo (strPtr + BitVec.ofNat 64 fromIdx) sdq (List.drop fromIdx bs) ∗
          PtsToFocusedRest strPtr sdq bs fromIdx (bs.length - fromIdx)) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗ stackRest)) ?_
    rw [← hfocus]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun failed1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rv1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
    rintro ⟨hw1, rfl, hrv1⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases failed1 with
    | true =>
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_eq_zero_of_trunc32 hrv1) ?_
      dsimp only [envGetList, List.map]
      refine Entails.trans ?_ (str_debug_blk51 vt esc envCtx ab strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s s1 (ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗ stackRest)
        hab_bnd hReclaim (hdone s1 true (writeSeqRel_cons_fail hw1)))
      sep_perm
    | false =>
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_eq_zero_of_trunc32 hrv1) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_ (str_debug_blk52 vt esc strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s s1 envCtx ec ab
        (ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗ stackRest) hab_bnd hReclaim
        (fun s' f' hw2 => hdone s' f' (writeSeqRel_cons_ok hw1 (writeSeqRel_singleton hw2))))
      sep_perm

/-- Block 42 -> 43 -> (44/45 -> 46) -> 50: UTF-8 char-boundary checks for final slice `bs.drop fromIdx`. -/
private theorem str_debug_blk42
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (fromIdx : Nat) (hfrom : fromIdx ≤ bs.length) (hv_from : ValidUtf8 (List.drop fromIdx bs))
    (hdone : ∀ s' failed,
      WriteSeqRel vt.onWrite [List.drop fromIdx bs, [0x22#8]] sCur s' failed →
      WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 42
      [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 vt.writeCharFn, .int .w64 (BitVec.ofNat 64 fromIdx),
       .int .w64 vt.vtablePtr, .int .w64 strPtr] := by
  have hReclaim50 :
      (ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        (ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
         ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
         (|==> ptsToUninit (ab 0 + 32#64) 16))) ⊢ |==> ptsToUninit (ab 0) 48 := by
    refine Entails.trans (by dsimp only [strDebugStackSlots]; sep_perm : _ ⊢
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length))
      (strDebugStackSlots_reclaim _ _ _ _ _)
  have hTo50 := str_debug_blk50 vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
    envCtx ec ab _ hab_bnd hReclaim50 hstr_bnd fromIdx hfrom hdone
  -- Block 42: bs.length > bs.length is false -> Block 43
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
        bv64_ult_ofNat hstr_bnd.2 hstr_bnd.2]
      simp) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  -- Block 43: check fromIdx == bs.length
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  by_cases hfeq : fromIdx = bs.length
  · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp [envGet, hfeq]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans ?_ hTo50
    dsimp only [strDebugStackSlots]; sep_perm
  · -- Block 44 -> (Block 45 if fromIdx ≠ 0) -> Block 46 -> Block 50
    have hflt : fromIdx < bs.length := by omega
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          bv64_eq_ofNat (by omega : fromIdx < 2 ^ 64) hstr_bnd.2, hfeq, decide_false]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hBlk46 :
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strDebug_l2 ab
          (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
          (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
          (fun out _ => onExit out) 46
          [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 vt.writeCharFn, .int .w64 (BitVec.ofNat 64 fromIdx),
           .int .w64 vt.vtablePtr, .int .w64 strPtr] := by
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, beq_self_eq_true]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_ hTo50
      dsimp only [strDebugStackSlots]; sep_perm
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    by_cases hf0 : fromIdx = 0
    · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp [envGet, hf0]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      exact hBlk46
    · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            bv64_eq_ofNat (by omega : fromIdx < 2 ^ 64) (by decide : 0 < 2 ^ 64), hf0, decide_false]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Block 45: load bs[fromIdx] via Shallow MemState, verify non-continuation -> Block 46
      let stStr := memStateSingleImmut sdq strPtr bs
      have hStrNw : (⟨strPtr, bs.length⟩ : Extent).NoWrap := hstr_bnd.1
      have hStrWs : stStr.WellSized := memStateSingleImmut_wellSized sdq strPtr bs
      refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
           vt.recv dataPtr sCur false ∗
           strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)))
        (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
      wp_erased_enter; wp_erased_pure
      refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := fromIdx) rfl hStrNw hStrWs
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
        (by change fromIdx + 1 ≤ bs.length; omega) ?_
      let bf := bs[fromIdx]
      have hLbf : stStr.readSlice ⟨0, fromIdx, MemW.w8.bytes⟩ = [bf] := readSlice_one_getElem hflt
      rw [loadVal_w8_eq hLbf]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      have hnc : bf.toNat < 0x80 ∨ 0xc0 ≤ bf.toNat :=
        validUtf8_head_non_cont hv_from (List.drop_eq_getElem_cons hflt)
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          have h := non_cont_v4_cond bf
          simp only [hnc, decide_true] at h
          exact h) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm) hBlk46

/-- Block 37 -> (3 / 38 / 39 / 40) -> Block 4 -> (Block 54 -> Block 42) or (Block 5 -> Block 6). -/
private theorem str_debug_blk37_step
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (c : BitVec 32) (runBase scanOff charLen fromIdx : Nat)
    (rest' : List (BitVec 8))
    (hcl : charLen =
      if c.toNat < 0x80 then 1 else if c.toNat < 0x800 then 2 else if c.toNat < 0x10000 then 3 else 4)
    (hfrom : fromIdx ≤ runBase + scanOff + charLen)
    (hsum : runBase + scanOff + charLen ≤ bs.length)
    (hdrop' : List.drop (runBase + scanOff + charLen) bs = rest')
    (hv_from : ValidUtf8 (List.drop fromIdx bs))
    (hdone_end : rest' = [] → ∀ s' failed,
      WriteSeqRel vt.onWrite [List.drop fromIdx bs, [0x22#8]] sCur s' failed →
      WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed)
    (hcont : runBase + scanOff + charLen < bs.length →
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 6
        [.int .w64 (BitVec.ofNat 64 (bs.length - (runBase + scanOff + charLen))),
         .int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + charLen)),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 fromIdx),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 (runBase + scanOff + charLen)),
         .int .w64 0#64, .int .w64 (ab 0 + 48#64)]) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 37
      [.int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + charLen)),
       .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 fromIdx),
       .int .w64 (BitVec.zeroExtend 64 c),
       .int .w64 strPtr,
       .int .w64 (BitVec.ofNat 64 runBase),
       .int .w64 (BitVec.ofNat 64 scanOff),
       .int .w64 (ab 0 + 48#64)] := by
  let nextIdx := runBase + scanOff + charLen
  have hBlk4 :
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 4
        [.int .w64 (BitVec.ofNat 64 charLen),
         .int .w64 (strPtr + BitVec.ofNat 64 nextIdx),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 fromIdx),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 runBase),
         .int .w64 (BitVec.ofNat 64 scanOff),
         .int .w64 (ab 0 + 48#64)] := by
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hrem : (strPtr + BitVec.ofNat 64 bs.length) - (strPtr + BitVec.ofNat 64 nextIdx) =
        BitVec.ofNat 64 (bs.length - nextIdx) := by
      have : (strPtr + BitVec.ofNat 64 nextIdx) + BitVec.ofNat 64 (bs.length - nextIdx) =
          strPtr + BitVec.ofNat 64 bs.length := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hsum]
      rw [← this, BitVec.add_comm (strPtr + BitVec.ofNat 64 nextIdx), BitVec.add_sub_cancel]
    have hnext_add : BitVec.ofNat 64 charLen + (BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff) =
        BitVec.ofNat 64 nextIdx := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
    by_cases hend : nextIdx = bs.length
    · -- Block 54 -> Block 42
      have hrest_nil : rest' = [] := by
        rw [← hdrop', show runBase + scanOff + charLen = bs.length from hend]; simp
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp [envGet, hend]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      wp_erased_enter
      wp_erased_pure
      have hend_add : BitVec.ofNat 64 charLen + BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff =
          BitVec.ofNat 64 bs.length := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
      -- Load writeCharFn from ab 0
      dsimp only [strDebugStackSlots]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
            ptsTo strPtr sdq bs ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr sCur false ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
            ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
            (|==> ptsToUninit (ab 0 + 32#64) 16))) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0) (dq := .full)
        (bs := leBytes64 vt.writeCharFn) (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hdec_wc : Val.decodeLE .w64 (leBytes64 vt.writeCharFn) = .int .w64 vt.writeCharFn := by
        simp [Val.decodeLE, word64OfBytesLE_leBytes64]
      rw [hdec_wc]
      simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
      -- Load vtablePtr from ab 0 + 8
      wp_erased_pure
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
            ptsTo strPtr sdq bs ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr sCur false ∗
            ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
            ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
            (|==> ptsToUninit (ab 0 + 32#64) 16))) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 8#64) (dq := .full)
        (bs := leBytes64 vt.vtablePtr) (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hdec_vt : Val.decodeLE .w64 (leBytes64 vt.vtablePtr) = .int .w64 vt.vtablePtr := by
        simp [Val.decodeLE, word64OfBytesLE_leBytes64]
      rw [hdec_vt]
      simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
      -- Load bs.length from ab 0 + 24
      wp_erased_pure
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
            ptsTo strPtr sdq bs ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr sCur false ∗
            ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
            (|==> ptsToUninit (ab 0 + 32#64) 16))) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 24#64) (dq := .full)
        (bs := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hdec_len : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 bs.length)) =
          .int .w64 (BitVec.ofNat 64 bs.length) := by
        simp [Val.decodeLE, word64OfBytesLE_leBytes64]
      rw [hdec_len]
      simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            hend_add, bv64_ule_ofNat (by omega : fromIdx < 2 ^ 64) hstr_bnd.2]
          simp [show fromIdx ≤ bs.length by omega]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hend_add]
      refine Entails.trans ?_ (str_debug_blk42 vt esc strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s sCur envCtx ec ab hab_bnd hstr_bnd fromIdx (by omega) hv_from (hdone_end hrest_nil))
      dsimp only [strDebugStackSlots]; sep_perm
    · -- Block 5 -> Block 6 (hcont)
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD, Val.asBool, beq_eq_false_iff_ne]
          intro h
          have hsub : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 nextIdx := by
            have := congrArg (· - strPtr) h
            simpa only [BitVec.add_comm strPtr, BitVec.add_sub_cancel] using this
          have htn := congrArg BitVec.toNat hsub
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hstr_bnd.2, Nat.mod_eq_of_lt (by omega : nextIdx < 2 ^ 64)] at htn
          exact hend htn.symm) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hrem, hnext_add]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hend_ptr : strPtr + BitVec.ofNat 64 nextIdx + BitVec.ofNat 64 (bs.length - nextIdx) =
          strPtr + BitVec.ofNat 64 bs.length := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hsum]
      simp only [BitVec.zero_or, hend_ptr]
      exact hcont (by omega)
  -- Block 37: dispatch on c.toNat (< 0x80 -> 3; < 0x800 -> 39; < 0x10000 / ≥ 0x10000 -> 40)
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  by_cases h1 : c.toNat < 0x80
  · have hcl1 : charLen = 1 := by simpa [h1] using hcl
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          trunc32_zext64, BitVec.ult]
        simpa using h1) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [show Val.int .w64 1#64 = Val.int .w64 (BitVec.ofNat 64 charLen) by rw [hcl1]]
    exact hBlk4
  · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          trunc32_zext64, BitVec.ult]
        simpa using h1) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    by_cases h2 : c.toNat < 0x800
    · have hcl2 : charLen = 2 := by simpa [h1, h2] using hcl
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            trunc32_zext64, BitVec.ule]
          have : ¬ 0x800 ≤ c.toNat := by omega
          simpa using this) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [show Val.int .w64 2#64 = Val.int .w64 (BitVec.ofNat 64 charLen) by rw [hcl2]]
      exact hBlk4
    · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            trunc32_zext64, BitVec.ule]
          have : 0x800 ≤ c.toNat := by omega
          simpa using this) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      by_cases h3 : c.toNat < 0x10000
      · have hcl3 : charLen = 3 := by simpa [h1, h2, h3] using hcl
        have hsel : (if ((BitVec.truncate 32 (BitVec.zeroExtend 64 c)).ult 0x10000#32) = true
            then (3#64 : BitVec 64) else 4#64) = BitVec.ofNat 64 charLen := by
          simp only [trunc32_zext64, BitVec.ult, show (0x10000#32 : BitVec 32).toNat = 0x10000 from rfl,
            h3, decide_true, ↓reduceIte, hcl3]
        rw [hsel]; exact hBlk4
      · have hcl4 : charLen = 4 := by simpa [h1, h2, h3] using hcl
        have hsel : (if ((BitVec.truncate 32 (BitVec.zeroExtend 64 c)).ult 0x10000#32) = true
            then (3#64 : BitVec 64) else 4#64) = BitVec.ofNat 64 charLen := by
          simp only [trunc32_zext64, BitVec.ult, show (0x10000#32 : BitVec 32).toNat = 0x10000 from rfl,
            h3, decide_false, Bool.false_eq_true, ↓reduceIte, hcl4]
        rw [hsel]; exact hBlk4

/-- Block 31 -> (32 / 33 -> 34 / 35) -> Block 36 -> Block 37: advance `fromIdx` past escaped char. -/
private theorem str_debug_blk31_step
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (c : BitVec 32) (runBase scanOff charLen : Nat)
    (rest' : List (BitVec 8))
    (hcl : charLen =
      if c.toNat < 0x80 then 1 else if c.toNat < 0x800 then 2 else if c.toNat < 0x10000 then 3 else 4)
    (hsum : runBase + scanOff + charLen ≤ bs.length)
    (hdrop' : List.drop (runBase + scanOff + charLen) bs = rest')
    (hv_rest' : ValidUtf8 rest')
    (hdone_end : rest' = [] → ∀ s' failed,
      WriteSeqRel vt.onWrite [List.drop (runBase + scanOff + charLen) bs, [0x22#8]] sCur s' failed →
      WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed)
    (hcont : runBase + scanOff + charLen < bs.length →
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 6
        [.int .w64 (BitVec.ofNat 64 (bs.length - (runBase + scanOff + charLen))),
         .int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + charLen)),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 (runBase + scanOff + charLen)),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 (runBase + scanOff + charLen)),
         .int .w64 0#64, .int .w64 (ab 0 + 48#64)]) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 31
      [.int .w64 strPtr,
       .int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + charLen)),
       .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.zeroExtend 64 c),
       .int .w64 (BitVec.ofNat 64 runBase),
       .int .w64 (BitVec.ofNat 64 scanOff),
       .int .w64 (ab 0 + 48#64)] := by
  let nextIdx := runBase + scanOff + charLen
  have hBlk36 :
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 36
        [.int .w64 (BitVec.ofNat 64 charLen),
         .int .w64 (strPtr + BitVec.ofNat 64 nextIdx),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.zeroExtend 64 c),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 runBase),
         .int .w64 (BitVec.ofNat 64 scanOff),
         .int .w64 (ab 0 + 48#64)] := by
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hadd : BitVec.ofNat 64 charLen + (BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff) =
        BitVec.ofNat 64 nextIdx := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
    rw [hadd]
    exact str_debug_blk37_step vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
      envCtx ec ab hab_bnd hstr_bnd c runBase scanOff charLen nextIdx rest' hcl
      (Nat.le_refl _) hsum hdrop' (hdrop'.symm ▸ hv_rest') hdone_end hcont
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  by_cases h1 : c.toNat < 0x80
  · have hcl1 : charLen = 1 := by simpa [h1] using hcl
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          trunc32_zext64, BitVec.ule]
        have : ¬ 0x80 ≤ c.toNat := by omega
        simpa using this) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    simp only [BitVec.zero_or]
    rw [show Val.int .w64 1#64 = Val.int .w64 (BitVec.ofNat 64 charLen) by rw [hcl1]]
    exact hBlk36
  · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          trunc32_zext64, BitVec.ule]
        have : 0x80 ≤ c.toNat := by omega
        simpa using this) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    by_cases h2 : c.toNat < 0x800
    · have hcl2 : charLen = 2 := by simpa [h1, h2] using hcl
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD, Val.asBool, trunc32_zext64, BitVec.ule]
          have : ¬ 0x800 ≤ c.toNat := by omega
          simpa using this) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      simp only [BitVec.zero_or]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [show Val.int .w64 2#64 = Val.int .w64 (BitVec.ofNat 64 charLen) by rw [hcl2]]
      exact hBlk36
    · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD, Val.asBool, trunc32_zext64, BitVec.ule]
          have : 0x800 ≤ c.toNat := by omega
          simpa using this) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      simp only [BitVec.zero_or]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      by_cases h3 : c.toNat < 0x10000
      · have hcl3 : charLen = 3 := by simpa [h1, h2, h3] using hcl
        have hsel : (if ((BitVec.truncate 32 (BitVec.zeroExtend 64 c)).ult 0x10000#32) = true
            then (3#64 : BitVec 64) else 4#64) = BitVec.ofNat 64 charLen := by
          simp only [trunc32_zext64, BitVec.ult, show (0x10000#32 : BitVec 32).toNat = 0x10000 from rfl,
            h3, decide_true, ↓reduceIte, hcl3]
        rw [hsel]; exact hBlk36
      · have hcl4 : charLen = 4 := by simpa [h1, h2, h3] using hcl
        have hsel : (if ((BitVec.truncate 32 (BitVec.zeroExtend 64 c)).ult 0x10000#32) = true
            then (3#64 : BitVec 64) else 4#64) = BitVec.ofNat 64 charLen := by
          simp only [trunc32_zext64, BitVec.ult, show (0x10000#32 : BitVec 32).toNat = 0x10000 from rfl,
            h3, decide_false, Bool.false_eq_true, ↓reduceIte, hcl4]
        rw [hsel]; exact hBlk36

/-- Decoding the first 4 bytes of a 16-byte buffer as `.w32` matches `word32OfBytesLE raw 0`. -/
private theorem decodeLE_w32_take4 {raw : List (BitVec 8)} (hraw : raw.length = 16) :
    Val.decodeLE .w32 (raw.take 4) = .int .w32 (word32OfBytesLE raw 0) := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp at hraw
  simp [Val.decodeLE, word32OfBytesLE]

/-- Shared Blocks 19 -> 20 -> 21 -> (22/23) -> 24 -> 25 -> 26 -> (51 on fail, or Block 27 on ok),
    flushing the preceding unescaped run `bs[fromIdx..runBase + scanOff]` via `writeStrFn`. -/
private theorem str_debug_blk19_to_27
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (c : BitVec 32) (runBase scanOff charLen fromIdx : Nat)
    (raw : List (BitVec 8)) (hraw_len : raw.length = 16)
    (b12 b13 : BitVec 8)
    (hfrom : fromIdx ≤ runBase + scanOff)
    (hcur_lt : runBase + scanOff < bs.length)
    (hv_from : ValidUtf8 (List.drop fromIdx bs))
    (hv_i : ValidUtf8 (List.drop (runBase + scanOff) bs))
    (hfail1 : ∀ s1 : σ,
      vt.onWrite sCur (List.take (runBase + scanOff - fromIdx) (List.drop fromIdx bs)) s1 true →
      WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s1 true)
    (hBlk27 : ∀ s1 : σ,
      vt.onWrite sCur (List.take (runBase + scanOff - fromIdx) (List.drop fromIdx bs)) s1 false →
      (ptsTo (ab 0 + 32#64) .full raw ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr s1 false ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 27
        [.int .w64 strPtr,
         .int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + charLen)),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length), .int .w64 dataPtr,
         .int .w64 (BitVec.zeroExtend 64 c), .int .w64 (BitVec.zeroExtend 64 b12),
         .int .w64 vt.writeStrFn, .int .w64 (BitVec.ofNat 64 runBase),
         .int .w64 (BitVec.zeroExtend 64 b13), .int .w64 (BitVec.ofNat 64 scanOff),
         .int .w64 (ab 0 + 48#64)]) :
    (ptsTo (ab 0 + 32#64) .full raw ∗
      ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
      ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 19
      [.int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + charLen)),
       .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 fromIdx), .int .w64 (BitVec.zeroExtend 64 c),
       .int .w64 (BitVec.zeroExtend 64 b12), .int .w64 strPtr,
       .int .w64 (BitVec.ofNat 64 runBase), .int .w64 (BitVec.zeroExtend 64 b13),
       .int .w64 (BitVec.ofNat 64 scanOff), .int .w64 (ab 0 + 48#64)] := by
  let curIdx := runBase + scanOff
  let nextIdx := runBase + scanOff + charLen
  have hraw_reclaim : ptsTo (ab 0 + 32#64) .full raw ⊢ |==> ptsToUninit (ab 0 + 32#64) 16 := by
    have h := ptsTo_uninit_of_full (ab 0 + 32#64) raw
    rwa [hraw_len] at h
  have hdec_len : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 bs.length)) =
      .int .w64 (BitVec.ofNat 64 bs.length) := by simp [Val.decodeLE, word64OfBytesLE_leBytes64]
  let stStr := memStateSingleImmut sdq strPtr bs
  have hStrNw : (⟨strPtr, bs.length⟩ : Extent).NoWrap := hstr_bnd.1
  have hStrWs : stStr.WellSized := memStateSingleImmut_wellSized sdq strPtr bs
  -- Block 19: fromIdx > curIdx is false -> Block 20
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  have hcur_add : BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff = BitVec.ofNat 64 curIdx :=
    (BitVec.ofNat_add _ _).symm
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcur_add,
        bv64_ult_ofNat (by omega : curIdx < 2 ^ 64) (by omega : fromIdx < 2 ^ 64)]
      simp [show ¬ curIdx < fromIdx by omega]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  rw [hcur_add]
  -- Block 20: curIdx > bs.length is false -> Block 21
  wp_erased_enter
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (ptsTo (ab 0 + 32#64) .full raw ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr))) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 24#64) (dq := .full)
    (bs := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp [envGet]) (by simp [MemW.bytes]) ?_
  rw [hdec_len]
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
        bv64_ult_ofNat hstr_bnd.2 (by omega : curIdx < 2 ^ 64)]
      simp [show ¬ bs.length < curIdx by omega]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  -- Block 21: fromIdx == bs.length is false -> Block 22
  wp_erased_enter
  wp_erased_pure
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 24#64) (dq := .full)
    (bs := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp [envGet]) (by simp [MemW.bytes]) ?_
  rw [hdec_len]
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
        bv64_eq_ofNat (by omega : fromIdx < 2 ^ 64) hstr_bnd.2]
      simp [show fromIdx ≠ bs.length by omega]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  -- Shared Block 24 -> Block 25 -> Block 26 -> (51 or Block 27)
  have hBlk24 :
      (ptsTo (ab 0 + 32#64) .full raw ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 24
        [.int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 (strPtr + BitVec.ofNat 64 nextIdx),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 fromIdx), .int .w64 (BitVec.zeroExtend 64 c),
         .int .w64 (BitVec.zeroExtend 64 b12), .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 runBase), .int .w64 (BitVec.zeroExtend 64 b13),
         .int .w64 (BitVec.ofNat 64 scanOff), .int .w64 (ab 0 + 48#64)] := by
    wp_erased_enter
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr))) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 24#64) (dq := .full)
      (bs := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    rw [hdec_len]
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          BitVec.zero_sub, ← BitVec.sub_eq_add_neg, beq_eq_false_iff_ne]
        intro hsub
        have heq : BitVec.ofNat 64 curIdx = BitVec.ofNat 64 bs.length := by
          have := congrArg (· + BitVec.ofNat 64 bs.length) hsub
          simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this
        have htn := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : curIdx < 2 ^ 64), Nat.mod_eq_of_lt hstr_bnd.2] at htn
        omega) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 25: load bs[curIdx] via Shallow MemState, check non-continuation -> Block 26
    refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
        (ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr)))
      (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    wp_erased_enter
    wp_erased_pure
    have hcur_ptr : strPtr + BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff =
        strPtr + BitVec.ofNat 64 curIdx := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hcur_ptr])
      (by change curIdx + 1 ≤ bs.length; omega) ?_
    let bi := bs[curIdx]
    have hLbi : stStr.readSlice ⟨0, curIdx, MemW.w8.bytes⟩ = [bi] := readSlice_one_getElem hcur_lt
    rw [loadVal_w8_eq hLbi]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hnc_i : bi.toNat < 0x80 ∨ 0xc0 ≤ bi.toNat :=
      validUtf8_head_non_cont hv_i (List.drop_eq_getElem_cons hcur_lt)
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
        have h := non_cont_v4_cond bi
        simp only [hnc_i, decide_true] at h
        exact h) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 26: flush run = bs[fromIdx..curIdx] via writeStrFn
    wp_erased_enter
    wp_erased_pure
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm : _ ⊢
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        (ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 8#64) (dq := .full)
      (bs := leBytes64 vt.vtablePtr) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    have hdec_vt : Val.decodeLE .w64 (leBytes64 vt.vtablePtr) = .int .w64 vt.vtablePtr := by
      simp [Val.decodeLE, word64OfBytesLE_leBytes64]
    rw [hdec_vt]
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        (ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := vt.vtablePtr + 0x18#64) (dq := .discarded)
      (bs := leBytes64 vt.writeStrFn) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    have hdec_ws : Val.decodeLE .w64 (leBytes64 vt.writeStrFn) = .int .w64 vt.writeStrFn := by
      simp [Val.decodeLE, word64OfBytesLE_leBytes64]
    rw [hdec_ws]
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        (ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 16#64) (dq := .full)
      (bs := leBytes64 dataPtr) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    have hdec_dp : Val.decodeLE .w64 (leBytes64 dataPtr) = .int .w64 dataPtr := by
      simp [Val.decodeLE, word64OfBytesLE_leBytes64]
    rw [hdec_dp]
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    wp_erased_pure
    let runChunk := List.take (curIdx - fromIdx) (List.drop fromIdx bs)
    have hrun_len : runChunk.length = curIdx - fromIdx := by simp [runChunk]; omega
    have hsub_run : (BitVec.ofNat 64 runBase - BitVec.ofNat 64 fromIdx) + BitVec.ofNat 64 scanOff =
        BitVec.ofNat 64 runChunk.length := by
      rw [hrun_len, BitVec.sub_add_comm, ← BitVec.ofNat_add, bv64_ofNat_sub hfrom]
    have hfocus_run := ptsTo_focus_eq_simplified (base := strPtr)
      (addr := strPtr + BitVec.ofNat 64 fromIdx) (dq := sdq) (fullBs := bs)
      (off := fromIdx) (len := curIdx - fromIdx) (sliceBs := runChunk)
      rfl (by omega) rfl
    have hrun_bnd : (strPtr + BitVec.ofNat 64 fromIdx).toNat + runChunk.length ≤ 2 ^ 64 := by
      rw [hrun_len, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : fromIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : strPtr.toNat + fromIdx < 2 ^ 64)]
      omega
    refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab
      (fun out _ => onExit out)
      (F := PtsToFocusedRest strPtr sdq bs fromIdx (curIdx - fromIdx) ∗
        ptsTo (ab 0 + 32#64) .full raw ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, Val.as64]
        exact ec.hWS (strPtr + BitVec.ofNat 64 fromIdx) sdq runChunk sCur) ?_ fun retRun => ?_
    · rw [hfocus_run]
      simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj,
        envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, BitVec.zero_or, hsub_run]
      refine Entails.trans ?_
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hrun_bnd⟩ (Entails.refl _)))
      sep_perm
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ failed1 : Bool, ∃ₛ s1 : σ, ∃ₛ rv1 : BitVec 64,
          ⌜vt.onWrite sCur runChunk s1 failed1 ∧
            retRun = [.int .w64 rv1] ∧
            rv1.truncate 32 = (if failed1 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s1 failed1) ∗
        ((ptsTo (strPtr + BitVec.ofNat 64 fromIdx) sdq runChunk ∗
          PtsToFocusedRest strPtr sdq bs fromIdx (curIdx - fromIdx)) ∗
          ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    rw [← hfocus_run]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun failed1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rv1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
    rintro ⟨hw1, rfl, hrv1⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases failed1 with
    | true =>
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_ne_zero_of_trunc32 hrv1) ?_
      dsimp only [envGetList, List.map]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (ab 0 + 32#64) .full raw ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
            ptsTo strPtr sdq bs ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s1 true ∗
            ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
            ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
      refine Entails.trans (sepConj_mono_left _ hraw_reclaim) ?_
      refine Entails.trans ?_ (str_debug_blk51 vt esc envCtx ab strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s s1
        (strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length))
        hab_bnd (strDebugStackSlots_reclaim _ _ _ _ _) (hfail1 s1 hw1))
      dsimp only [strDebugStackSlots]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ _)
        (sepConj_elim_right _ _)
    | false =>
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_ne_zero_of_trunc32 hrv1) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      simp only [BitVec.zero_or]
      exact Entails.trans (by sep_perm) (hBlk27 s1 hw1)
  -- Block 22 -> (Block 23 if fromIdx ≠ 0) -> Block 24
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  by_cases hf0 : fromIdx = 0
  · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp [envGet, hf0]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm) hBlk24
  · have hflt : fromIdx < bs.length := by omega
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          bv64_eq_ofNat (by omega : fromIdx < 2 ^ 64) (by decide : 0 < 2 ^ 64), hf0, decide_false]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 23: load bs[fromIdx] via Shallow MemState, verify non-continuation -> Block 24
    refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
        (ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr)))
      (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    wp_erased_enter
    wp_erased_pure
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := fromIdx) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
      (by change fromIdx + 1 ≤ bs.length; omega) ?_
    let bf := bs[fromIdx]
    have hLbf : stStr.readSlice ⟨0, fromIdx, MemW.w8.bytes⟩ = [bf] := readSlice_one_getElem hflt
    rw [loadVal_w8_eq hLbf]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hnc_f : bf.toNat < 0x80 ∨ 0xc0 ≤ bf.toNat :=
      validUtf8_head_non_cont hv_from (List.drop_eq_getElem_cons hflt)
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
        have h := non_cont_v4_cond bf
        simp only [hnc_f, decide_true] at h
        exact h) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm) hBlk24

/-- Block 18 -> (Block 37 if `.unescaped`, else Blocks 19–27 -> 28/30 -> Block 31 -> Block 37). -/
private theorem str_debug_blk18_step
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (c : BitVec 32) (runBase scanOff charLen fromIdx : Nat)
    (rest rest' : List (BitVec 8))
    (hcl : charLen =
      if c.toNat < 0x80 then 1 else if c.toNat < 0x800 then 2 else if c.toNat < 0x10000 then 3 else 4)
    (hfrom : fromIdx ≤ runBase + scanOff)
    (hsum : runBase + scanOff + charLen ≤ bs.length)
    (hdrop' : List.drop (runBase + scanOff + charLen) bs = rest')
    (hv_from : ValidUtf8 (List.drop fromIdx bs))
    (hv_i : ValidUtf8 (List.drop (runBase + scanOff) bs))
    (hv_rest' : ValidUtf8 rest')
    (hdone : ∀ s' failed,
      WriteSeqRel vt.onWrite
        (strDebugBodyChunks esc.escapeFn
          (List.take (runBase + scanOff - fromIdx) (List.drop fromIdx bs)) rest ++ [[0x22#8]])
        sCur s' failed →
      WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed)
    (hbody_eq :
      strDebugBodyChunks esc.escapeFn
        (List.take (runBase + scanOff - fromIdx) (List.drop fromIdx bs)) rest =
      match esc.escapeFn c with
      | .unescaped =>
          strDebugBodyChunks esc.escapeFn
            (List.take (runBase + scanOff + charLen - fromIdx) (List.drop fromIdx bs)) rest'
      | .bytes _ buf _ _ =>
          List.take (runBase + scanOff - fromIdx) (List.drop fromIdx bs) :: buf ::
            strDebugBodyChunks esc.escapeFn [] rest'
      | .singleChar ch _ =>
          List.take (runBase + scanOff - fromIdx) (List.drop fromIdx bs) :: [ch.truncate 8] ::
            strDebugBodyChunks esc.escapeFn [] rest')
    (ih : ∀ (runBase' scanOff' fromIdx' : Nat) (sCur' : σ),
      fromIdx' ≤ runBase' + scanOff' →
      runBase' + scanOff' < bs.length →
      List.drop (runBase' + scanOff') bs = rest' →
      ValidUtf8 (List.drop fromIdx' bs) →
      (∀ s' failed,
        WriteSeqRel vt.onWrite
          (strDebugBodyChunks esc.escapeFn
            (List.take (runBase' + scanOff' - fromIdx') (List.drop fromIdx' bs)) rest' ++ [[0x22#8]])
          sCur' s' failed →
        WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed) →
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur' false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 6
        [.int .w64 (BitVec.ofNat 64 (bs.length - runBase')),
         .int .w64 (strPtr + BitVec.ofNat 64 runBase'),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 fromIdx'),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 runBase'),
         .int .w64 (BitVec.ofNat 64 scanOff'),
         .int .w64 (ab 0 + 48#64)]) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 18
      [.int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + charLen)),
       .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 fromIdx),
       .int .w64 (BitVec.zeroExtend 64 c),
       .int .w64 strPtr,
       .int .w64 (BitVec.ofNat 64 runBase),
       .int .w64 (BitVec.ofNat 64 scanOff),
       .int .w64 (ab 0 + 48#64)] := by
  let curIdx := runBase + scanOff
  let nextIdx := runBase + scanOff + charLen
  have hcl_ge1 : 1 ≤ charLen := by rw [hcl]; exact (utf8_charLen_range c).1
  have hcur_lt : curIdx < bs.length := by omega
  have hab32 : (ab 0 + 48#64) - 16#64 = ab 0 + 32#64 := by
    rw [show (48#64 : BitVec 64) = 32#64 + 16#64 from rfl, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hab32_bnd : (ab 0 + 32#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 32 < 2 ^ 64)]
    omega
  have hab45 : (ab 0 + 48#64) + 0xfffffffffffffffd#64 = (ab 0 + 32#64) + BitVec.ofNat 64 13 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hab44 : (ab 0 + 48#64) + 0xfffffffffffffffc#64 = (ab 0 + 32#64) + BitVec.ofNat 64 12 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  -- Block 18: call escape_debug_ext(ab 0 + 32, c, 0x10001)
  wp_erased_enter
  wp_erased_pure
  dsimp only [strDebugStackSlots]
  refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab
    (fun out _ => onExit out)
    (F := ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
      ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))
    (ec.hEsc (ab 0 + 32#64) c) ?_ fun retEsc => ?_
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj,
      envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD, hab32, trunc32_zext64, BitVec.zero_or]
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hab32_bnd⟩ (Entails.refl _)))
    sep_perm
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜retEsc = []⌝ ∗
      (∃ₛ raw : List (BitVec 8),
        ⌜EscapeBufMatches raw (esc.escapeFn c)⌝ ∗
        ptsTo (ab 0 + 32#64) .full raw) ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
  refine pure_sepConj_elim_left fun hretEsc => ?_
  rw [hretEsc]; simp only [List.reverse_nil, List.nil_append]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun raw => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hraw => ?_
  have hraw_len : raw.length = 16 := hraw.1
  let b13 := raw.getD 13 0#8
  let b12 := raw.getD 12 0#8
  have hb13_eq : raw[13]'(by omega) = b13 := (getD_eq_getElem_of_lt (by omega)).symm
  have hb12_eq : raw[12]'(by omega) = b12 := (getD_eq_getElem_of_lt (by omega)).symm
  -- Load raw[13] at ab 0 + 45 and raw[12] at ab 0 + 44 via Shallow MemState
  let stRaw := memStateSingleImmut .full (ab 0 + 32#64) raw
  have hRawNw : (⟨ab 0 + 32#64, raw.length⟩ : Extent).NoWrap := by rw [hraw_len]; exact hab32_bnd
  have hRawWs : stRaw.WellSized := memStateSingleImmut_wellSized .full (ab 0 + 32#64) raw
  refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stRaw ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))))
    (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := 13) rfl hRawNw hRawWs
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hab45])
    (by change 13 + 1 ≤ raw.length; omega) ?_
  have hLb13 : stRaw.readSlice ⟨0, 13, MemW.w8.bytes⟩ = [b13] := by
    change AtomSep.Pure.readSlice raw 13 1 = [b13]
    rw [readSlice_one_getElem (by omega), hb13_eq]
  rw [loadVal_w8_eq hLb13]
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := 12) rfl hRawNw hRawWs
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hab44])
    (by change 12 + 1 ≤ raw.length; omega) ?_
  have hLb12 : stRaw.readSlice ⟨0, 12, MemW.w8.bytes⟩ = [b12] := by
    change AtomSep.Pure.readSlice raw 12 1 = [b12]
    rw [readSlice_one_getElem (by omega), hb12_eq]
  rw [loadVal_w8_eq hLb12]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  have hraw_reclaim : ptsTo (ab 0 + 32#64) .full raw ⊢ |==> ptsToUninit (ab 0 + 32#64) 16 := by
    have h := ptsTo_uninit_of_full (ab 0 + 32#64) raw
    rwa [hraw_len] at h
  cases hesc : esc.escapeFn c with
  | unescaped =>
    have hbdiff : b13 - b12 = 1#8 := by
      dsimp only [b13, b12]
      have h := hraw.2; simp only [hesc] at h; exact h
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
        rw [diff_mask_eq1_iff b13 b12, hbdiff]; rfl) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [hesc] at hbody_eq
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm : _ ⊢
        ptsTo (ab 0 + 32#64) .full raw ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hraw_reclaim) ?_
    refine Entails.trans ?_ (str_debug_blk37_step vt esc strPtr sdq bs fmtPtr dataPtr fdq
      flags width prec s sCur envCtx ec ab hab_bnd hstr_bnd c runBase scanOff charLen fromIdx rest'
      hcl (by omega) hsum hdrop' hv_from
      (fun hnil s' failed hw => by
        apply hdone; rw [hbody_eq, hnil, strDebugBodyChunks]
        have hlen_eq : nextIdx = bs.length := by
          have := congrArg List.length hdrop'; rw [hnil, List.length_drop] at this; simp at this; omega
        have htake : List.take (nextIdx - fromIdx) (List.drop fromIdx bs) = List.drop fromIdx bs := by
          rw [hlen_eq]; exact List.take_of_length_le (by simp)
        dsimp only [nextIdx] at htake
        simpa [htake] using hw)
      (fun hlt => ih nextIdx 0 fromIdx sCur (by omega) hlt (by simpa [nextIdx] using hdrop') hv_from
        (fun s' failed hw => hdone s' failed (by simpa [hbody_eq, nextIdx] using hw))))
    dsimp only [strDebugStackSlots]; sep_perm
  | bytes front buf hfront hlen =>
    have hb_match := hraw.2; simp only [hesc] at hb_match
    rcases hb_match with ⟨h12_nat, h13_nat, hbuf_take⟩
    change b12.toNat = front at h12_nat
    change b13.toNat = front + buf.length at h13_nat
    have hbne : b13 - b12 ≠ 1#8 := bv8_sub_ne_one_of_nat h12_nat h13_nat hfront hlen
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
        rw [diff_mask_eq1_iff b13 b12, beq_false_of_ne hbne]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [hesc] at hbody_eq
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    refine str_debug_blk19_to_27 vt esc strPtr sdq bs fmtPtr dataPtr fdq
      flags width prec s sCur envCtx ec ab hab_bnd hstr_bnd c runBase scanOff charLen fromIdx
      raw hraw_len b12 b13 hfrom hcur_lt hv_from hv_i
      (fun s1 hw1 => hdone s1 true (by rw [hbody_eq]; exact writeSeqRel_cons_fail hw1))
      fun s1 hw1 => ?_
    -- Block 27: b13 < 0x81 is true -> Block 30: writeStrFn(dataPtr, ab 0 + 32 + front, buf.length)
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          BitVec.ult, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
        have : b13.toNat < 0x81 := by omega
        simp [Nat.mod_eq_of_lt (by omega : b13.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : b13.toNat < 2 ^ 32), this]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 30: emit buf via writeStrFn
    wp_erased_enter
    wp_erased_pure
    have h12_bv : BitVec.zeroExtend 64 b12 = BitVec.ofNat 64 front := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, h12_nat]
    have h13_bv : BitVec.zeroExtend 64 b13 = BitVec.ofNat 64 (front + buf.length) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, h13_nat]
    have hbuf_sub : BitVec.zeroExtend 64 b13 - BitVec.zeroExtend 64 b12 =
        BitVec.ofNat 64 buf.length := by
      rw [h13_bv, h12_bv, bv64_ofNat_sub (by omega : front ≤ front + buf.length),
        Nat.add_sub_cancel_left]
    have hfocus_buf := ptsTo_focus_eq_simplified (base := ab 0 + 32#64)
      (addr := (ab 0 + 32#64) + BitVec.ofNat 64 front) (dq := .full) (fullBs := raw)
      (off := front) (len := buf.length) (sliceBs := buf) rfl (by omega) hbuf_take
    have hbuf_ptr_bnd : ((ab 0 + 32#64) + BitVec.ofNat 64 front).toNat + buf.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : front < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (ab 0 + 32#64).toNat + front < 2 ^ 64)]
      omega
    refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab
      (fun out _ => onExit out)
      (F := PtsToFocusedRest (ab 0 + 32#64) .full raw front buf.length ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, Val.as64]
        exact ec.hWS ((ab 0 + 32#64) + BitVec.ofNat 64 front) .full buf s1) ?_ fun retBuf => ?_
    · rw [hfocus_buf]
      simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj,
        envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, hab32, BitVec.zero_or]
      rw [hbuf_sub, h12_bv]
      refine Entails.trans ?_
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hbuf_ptr_bnd⟩ (Entails.refl _)))
      sep_perm
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ failed2 : Bool, ∃ₛ s2 : σ, ∃ₛ rv2 : BitVec 64,
          ⌜vt.onWrite s1 buf s2 failed2 ∧
            retBuf = [.int .w64 rv2] ∧
            rv2.truncate 32 = (if failed2 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s2 failed2) ∗
        ((ptsTo ((ab 0 + 32#64) + BitVec.ofNat 64 front) .full buf ∗
          PtsToFocusedRest (ab 0 + 32#64) .full raw front buf.length) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    rw [← hfocus_buf]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun failed2 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s2 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rv2 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
    rintro ⟨hw2, rfl, hrv2⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (ab 0 + 32#64) .full raw ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr s2 failed2 ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    refine Entails.trans (sepConj_mono_left _ hraw_reclaim) ?_
    cases failed2 with
    | true =>
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_ne_zero_of_trunc32 hrv2) ?_
      dsimp only [envGetList, List.map]
      refine Entails.trans ?_ (str_debug_blk51 vt esc envCtx ab strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s s2
        (strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length))
        hab_bnd (strDebugStackSlots_reclaim _ _ _ _ _)
        (hdone s2 true (by rw [hbody_eq]; exact writeSeqRel_cons_ok hw1 (writeSeqRel_cons_fail hw2))))
      dsimp only [strDebugStackSlots]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ _)
        (sepConj_elim_right _ _)
    | false =>
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_ne_zero_of_trunc32 hrv2) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_ (str_debug_blk31_step vt esc strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s s2 envCtx ec ab hab_bnd hstr_bnd c runBase scanOff charLen rest'
        hcl hsum hdrop' hv_rest'
        (fun hnil s' failed hw => hdone s' failed (by
          rw [hbody_eq, hnil]
          simp only [strDebugBodyChunks, List.cons_append, List.nil_append]
          have hdrop_nil : List.drop nextIdx bs = [] := hdrop'.trans hnil
          dsimp only [nextIdx] at hdrop_nil
          exact writeSeqRel_cons_ok hw1 (writeSeqRel_cons_ok hw2 (by simpa [hdrop_nil] using hw))))
        (fun hlt => ih nextIdx 0 nextIdx s2 (Nat.le_refl _) hlt (by simpa [nextIdx] using hdrop')
          (hdrop'.symm ▸ hv_rest')
          (fun s' failed hw => hdone s' failed (by
            rw [hbody_eq]
            exact writeSeqRel_cons_ok hw1 (writeSeqRel_cons_ok hw2 (by simpa [nextIdx] using hw))))))
      dsimp only [strDebugStackSlots]; sep_perm
  | singleChar ch hch =>
    have hsc_match := hraw.2; simp only [hesc] at hsc_match
    rcases hsc_match with ⟨h13_ge, hbne, hch_eq⟩
    change 0x81 ≤ b13.toNat at h13_ge
    change b13 - b12 ≠ 1#8 at hbne
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
        rw [diff_mask_eq1_iff b13 b12, beq_false_of_ne hbne]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [hesc] at hbody_eq
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    refine str_debug_blk19_to_27 vt esc strPtr sdq bs fmtPtr dataPtr fdq
      flags width prec s sCur envCtx ec ab hab_bnd hstr_bnd c runBase scanOff charLen fromIdx
      raw hraw_len b12 b13 hfrom hcur_lt hv_from hv_i
      (fun s1 hw1 => hdone s1 true (by rw [hbody_eq]; exact writeSeqRel_cons_fail hw1))
      fun s1 hw1 => ?_
    -- Block 27: b13 < 0x81 is false -> Block 28: load ch from ab 0 + 32, call writeCharFn(dataPtr, ch)
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          BitVec.ult, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
        have : ¬ b13.toNat < 0x81 := by omega
        simp [Nat.mod_eq_of_lt (by omega : b13.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : b13.toNat < 2 ^ 32), this]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 28: load w32 ch at (ab 0 + 48) + (-16) = ab 0 + 32 via Shallow MemState, load writeCharFn at ab 0, call writeCharFn
    refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stRaw ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr s1 false ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))))
      (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    wp_erased_enter
    wp_erased_pure
    have hab32_add : (ab 0 + 48#64) + 0xfffffffffffffff0#64 = ab 0 + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := 0) rfl hRawNw hRawWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hab32_add,
        BitVec.add_zero])
      (by change 0 + 4 ≤ raw.length; omega) ?_
    have hLch : stRaw.loadVal .w32 ⟨0, 0, MemW.w32.bytes⟩ = .int .w32 ch := by
      change Val.decodeLE .w32 (AtomSep.Pure.readSlice raw 0 4) = .int .w32 ch
      rw [show AtomSep.Pure.readSlice raw 0 4 = raw.take 4 from rfl,
        decodeLE_w32_take4 hraw_len, hch_eq]
    rw [hLch]
    wp_erased_pure
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm : _ ⊢
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        (ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr s1 false ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0) (dq := .full)
      (bs := leBytes64 vt.writeCharFn) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    have hdec_wc : Val.decodeLE .w64 (leBytes64 vt.writeCharFn) = .int .w64 vt.writeCharFn := by
      simp [Val.decodeLE, word64OfBytesLE_leBytes64]
    rw [hdec_wc]
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    wp_erased_pure
    refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab
      (fun out _ => onExit out)
      (F := ptsTo (ab 0 + 32#64) .full raw ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, Val.as64]
        exact ec.hWC ch s1 hch) ?_ fun retCh => ?_
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj,
        envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, BitVec.zero_or]
      refine Entails.trans ?_
        (sepConj_mono_left _ (pure_sepConj_intro_left trivial (Entails.refl _)))
      sep_perm
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ failed2 : Bool, ∃ₛ s2 : σ, ∃ₛ rv2 : BitVec 64,
          ⌜vt.onWrite s1 [ch.truncate 8] s2 failed2 ∧
            retCh = [.int .w64 rv2] ∧
            rv2.truncate 32 = (if failed2 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s2 failed2) ∗
        (ptsTo (ab 0 + 32#64) .full raw ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun failed2 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s2 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rv2 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
    rintro ⟨hw2, rfl, hrv2⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (ab 0 + 32#64) .full raw ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr s2 failed2 ∗
          ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
    refine Entails.trans (sepConj_mono_left _ hraw_reclaim) ?_
    cases failed2 with
    | true =>
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_eq_zero_of_trunc32 hrv2) ?_
      dsimp only [envGetList, List.map]
      -- Block 29 -> Block 51
      wp_erased_enter
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map]
      refine Entails.trans ?_ (str_debug_blk51 vt esc envCtx ab strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s s2
        (strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length))
        hab_bnd (strDebugStackSlots_reclaim _ _ _ _ _)
        (hdone s2 true (by rw [hbody_eq]; exact writeSeqRel_cons_ok hw1 (writeSeqRel_cons_fail hw2))))
      dsimp only [strDebugStackSlots]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ _)
        (sepConj_elim_right _ _)
    | false =>
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_eq_zero_of_trunc32 hrv2) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_ (str_debug_blk31_step vt esc strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s s2 envCtx ec ab hab_bnd hstr_bnd c runBase scanOff charLen rest'
        hcl hsum hdrop' hv_rest'
        (fun hnil s' failed hw => hdone s' failed (by
          rw [hbody_eq, hnil]
          simp only [strDebugBodyChunks, List.cons_append, List.nil_append]
          have hdrop_nil : List.drop nextIdx bs = [] := hdrop'.trans hnil
          dsimp only [nextIdx] at hdrop_nil
          exact writeSeqRel_cons_ok hw1 (writeSeqRel_cons_ok hw2 (by simpa [hdrop_nil] using hw))))
        (fun hlt => ih nextIdx 0 nextIdx s2 (Nat.le_refl _) hlt (by simpa [nextIdx] using hdrop')
          (hdrop'.symm ▸ hv_rest')
          (fun s' failed hw => hdone s' failed (by
            rw [hbody_eq]
            exact writeSeqRel_cons_ok hw1 (writeSeqRel_cons_ok hw2 (by simpa [nextIdx] using hw))))))
      dsimp only [strDebugStackSlots]; sep_perm

/-- Block 10 -> Block 41 -> Block 42 -> Block 50 (end of string after plain ASCII fast path). -/
private theorem str_debug_blk10_to_42
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (runBase fromIdx : Nat)
    (hrun : runBase ≤ bs.length) (hfrom : fromIdx ≤ bs.length)
    (hv_from : ValidUtf8 (List.drop fromIdx bs))
    (hdone : ∀ s' failed,
      WriteSeqRel vt.onWrite [List.drop fromIdx bs, [0x22#8]] sCur s' failed →
      WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 10
      [.int .w64 (BitVec.ofNat 64 (bs.length - runBase)),
       .int .w64 (BitVec.ofNat 64 fromIdx),
       .int .w64 strPtr,
       .int .w64 (BitVec.ofNat 64 runBase)] := by
  wp_erased_enter
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  -- Block 41: endIdx = runBase + (bs.length - runBase) = bs.length; load wc, vt, len; fromIdx > endIdx false -> Block 42
  wp_erased_enter
  wp_erased_pure
  have hend_eq : BitVec.ofNat 64 runBase + BitVec.ofNat 64 (bs.length - runBase) =
      BitVec.ofNat 64 bs.length := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le hrun]
  dsimp only [strDebugStackSlots]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (|==> ptsToUninit (ab 0 + 32#64) 16))) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0) (dq := .full)
    (bs := leBytes64 vt.writeCharFn) (by simp [envGet]) (by simp [MemW.bytes]) ?_
  have hdec_wc : Val.decodeLE .w64 (leBytes64 vt.writeCharFn) = .int .w64 vt.writeCharFn := by
    simp [Val.decodeLE, word64OfBytesLE_leBytes64]
  rw [hdec_wc]
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (|==> ptsToUninit (ab 0 + 32#64) 16))) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 8#64) (dq := .full)
    (bs := leBytes64 vt.vtablePtr) (by simp [envGet]) (by simp [MemW.bytes]) ?_
  have hdec_vt : Val.decodeLE .w64 (leBytes64 vt.vtablePtr) = .int .w64 vt.vtablePtr := by
    simp [Val.decodeLE, word64OfBytesLE_leBytes64]
  rw [hdec_vt]
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
        (|==> ptsToUninit (ab 0 + 32#64) 16))) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := ab 0 + 24#64) (dq := .full)
    (bs := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp [envGet]) (by simp [MemW.bytes]) ?_
  have hdec_len : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 bs.length)) =
      .int .w64 (BitVec.ofNat 64 bs.length) := by simp [Val.decodeLE, word64OfBytesLE_leBytes64]
  rw [hdec_len]
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
        hend_eq, bv64_ult_ofNat hstr_bnd.2 (by omega : fromIdx < 2 ^ 64)]
      simp [show ¬ bs.length < fromIdx by omega]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  rw [hend_eq]
  refine Entails.trans ?_ (str_debug_blk42 vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
    envCtx ec ab hab_bnd hstr_bnd fromIdx hfrom hv_from hdone)
  dsimp only [strDebugStackSlots]; sep_perm

/-- Block 11 entry helper: loads `bs[curIdx] = b0` and dispatches on `0x80 ≤ b0.toNat`
    (true -> Block 13 with `[nextPtr1, curPtr, runPtr, endPtr, fromIdx, zext64 b0, ...]`;
     false -> Block 12 -> Block 18 with `[nextPtr1, endPtr, fromIdx, zext64 b0, ...]`). -/
private theorem str_debug_blk11_step
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (runBase scanOff fromIdx : Nat) (b0 : BitVec 8)
    (hcur_lt : runBase + scanOff < bs.length)
    (hb0 : bs[runBase + scanOff] = b0)
    (hTrue : 0x80 ≤ b0.toNat →
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 13
        [.int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + 1)),
         .int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff)),
         .int .w64 (strPtr + BitVec.ofNat 64 runBase),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 fromIdx),
         .int .w64 (BitVec.zeroExtend 64 b0),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 runBase),
         .int .w64 (BitVec.ofNat 64 scanOff),
         .int .w64 (ab 0 + 48#64)])
    (hFalse : b0.toNat < 0x80 →
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 18
        [.int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + 1)),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 fromIdx),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0)),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 runBase),
         .int .w64 (BitVec.ofNat 64 scanOff),
         .int .w64 (ab 0 + 48#64)]) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 11
      [.int .w64 (strPtr + BitVec.ofNat 64 runBase),
       .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 fromIdx),
       .int .w64 strPtr,
       .int .w64 (BitVec.ofNat 64 runBase),
       .int .w64 (BitVec.ofNat 64 scanOff),
       .int .w64 (ab 0 + 48#64)] := by
  let curIdx := runBase + scanOff
  have hcur_ptr : strPtr + BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff =
      strPtr + BitVec.ofNat 64 curIdx := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hnext1 : strPtr + BitVec.ofNat 64 curIdx + 1#64 = strPtr + BitVec.ofNat 64 (curIdx + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let stStr := memStateSingleImmut sdq strPtr bs
  have hStrNw : (⟨strPtr, bs.length⟩ : Extent).NoWrap := hstr_bnd.1
  have hStrWs : stStr.WellSized := memStateSingleImmut_wellSized sdq strPtr bs
  refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)))
    (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx) rfl hStrNw hStrWs
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD, Val.as64, hcur_ptr])
    (by change curIdx + 1 ≤ bs.length; omega) ?_
  have hLb0 : stStr.readSlice ⟨0, curIdx, MemW.w8.bytes⟩ = [b0] := by
    change AtomSep.Pure.readSlice bs curIdx 1 = [b0]
    rw [readSlice_one_getElem hcur_lt, hb0]
  rw [loadVal_w8_eq hLb0]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  by_cases hhi : 0x80 ≤ b0.toNat
  · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          sext32_bit31_ne_zero b0, hhi, decide_true]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hz : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0) = BitVec.zeroExtend 64 b0 := by
      apply BitVec.eq_of_toNat_eq; have := b0.isLt; simp [BitVec.zeroExtend]
    simp only [hcur_ptr, hnext1, sext32_and_ff_eq_zext, hz]
    exact Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm) (hTrue hhi)
  · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          sext32_bit31_ne_zero b0, hhi, decide_false]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 12 -> Block 18
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    simp only [hcur_ptr, hnext1, sext32_and_ff_eq_zext, BitVec.zero_or]
    exact Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm) (hFalse (by omega))

/-- Shared Block 6 -> Block 11 -> Block 13 entry for multibyte UTF-8 characters (`0x80 ≤ b0.toNat`),
    loading `b0 = bs[curIdx]` and `b1 = bs[curIdx + 1]` via Shallow `MemState`. -/
private theorem str_debug_blk6_multibyte
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s sCur : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (runBase scanOff fromIdx : Nat) (b0 : BitVec 8)
    (hcur_lt : runBase + scanOff < bs.length)
    (hb0 : bs[runBase + scanOff] = b0) (hhi : 0x80 ≤ b0.toNat)
    (hBlk13 :
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 13
        [.int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff + 1)),
         .int .w64 (strPtr + BitVec.ofNat 64 (runBase + scanOff)),
         .int .w64 (strPtr + BitVec.ofNat 64 runBase),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 fromIdx),
         .int .w64 (BitVec.zeroExtend 64 b0),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 runBase),
         .int .w64 (BitVec.ofNat 64 scanOff),
         .int .w64 (ab 0 + 48#64)]) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr sCur false ∗
      strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (fun out _ => onExit out) 6
      [.int .w64 (BitVec.ofNat 64 (bs.length - runBase)),
       .int .w64 (strPtr + BitVec.ofNat 64 runBase),
       .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 fromIdx),
       .int .w64 strPtr,
       .int .w64 (BitVec.ofNat 64 runBase),
       .int .w64 (BitVec.ofNat 64 scanOff),
       .int .w64 (ab 0 + 48#64)] := by
  let curIdx := runBase + scanOff
  have hcur_ptr : strPtr + BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff =
      strPtr + BitVec.ofNat 64 curIdx := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let stStr := memStateSingleImmut sdq strPtr bs
  have hStrNw : (⟨strPtr, bs.length⟩ : Extent).NoWrap := hstr_bnd.1
  have hStrWs : stStr.WellSized := memStateSingleImmut_wellSized sdq strPtr bs
  refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)))
    (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx) rfl hStrNw hStrWs
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hcur_ptr])
    (by change curIdx + 1 ≤ bs.length; omega) ?_
  have hLb0 : stStr.readSlice ⟨0, curIdx, MemW.w8.bytes⟩ = [b0] := by
    change AtomSep.Pure.readSlice bs curIdx 1 = [b0]
    rw [readSlice_one_getElem hcur_lt, hb0]
  rw [loadVal_w8_eq hLb0]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
        ovf_addU_plain_v4 b0]
      simp [show ¬ (0x20 ≤ b0.toNat ∧ b0.toNat < 0x7f) by omega]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
    (str_debug_blk11_step vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
      envCtx ab hstr_bnd runBase scanOff fromIdx b0 hcur_lt hb0 (fun _ => hBlk13)
      (fun hlt80 => absurd hlt80 (by omega)))

/-- Main scan loop (Block 6) by structural induction on `ValidUtf8 rest`. -/
private theorem str_debug_loop
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx) (ec : StrDebugEnvCalls vt esc dataPtr envCtx) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (rest : List (BitVec 8)) (hv : ValidUtf8 rest) :
    ∀ (runBase scanOff fromIdx : Nat) (sCur : σ),
      fromIdx ≤ runBase + scanOff →
      runBase + scanOff < bs.length →
      List.drop (runBase + scanOff) bs = rest →
      ValidUtf8 (List.drop fromIdx bs) →
      (∀ s' failed,
        WriteSeqRel vt.onWrite
          (strDebugBodyChunks esc.escapeFn
            (List.take (runBase + scanOff - fromIdx) (List.drop fromIdx bs)) rest ++ [[0x22#8]])
          sCur s' failed →
        WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed) →
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr sCur false ∗
        strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
        (fun out _ => onExit out) 6
        [.int .w64 (BitVec.ofNat 64 (bs.length - runBase)),
         .int .w64 (strPtr + BitVec.ofNat 64 runBase),
         .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 fromIdx),
         .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 runBase),
         .int .w64 (BitVec.ofNat 64 scanOff),
         .int .w64 (ab 0 + 48#64)] := by
  induction hv with
  | nil =>
    intro runBase scanOff fromIdx sCur _ hlt hdrop _ _
    exfalso
    have hlen := congrArg List.length hdrop
    simp at hlen; omega
  | cons1 b0 rest' hb0_lt hv_rest ih =>
    intro runBase scanOff fromIdx sCur hfrom hlt hdrop hv_from hdone
    let curIdx := runBase + scanOff
    have hcur_lt : curIdx < bs.length := hlt
    have hbs0 : bs[curIdx] = b0 := by
      have h := List.drop_eq_getElem_cons hcur_lt; rw [hdrop] at h; exact (List.cons.inj h).1.symm
    have hdrop' : List.drop (curIdx + 1) bs = rest' := by
      have h := List.drop_eq_getElem_cons hcur_lt; rw [hdrop] at h; exact (List.cons.inj h).2.symm
    have hcur_ptr : strPtr + BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff =
        strPtr + BitVec.ofNat 64 curIdx := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hblk11_nonplain (hnp : isPlainDebugAscii b0 = false) :
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx {} strDebug_l2 ab
          (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
          (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
          (fun out _ => onExit out) 11
          [.int .w64 (strPtr + BitVec.ofNat 64 runBase),
           .int .w64 (strPtr + BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 fromIdx),
           .int .w64 strPtr,
           .int .w64 (BitVec.ofNat 64 runBase),
           .int .w64 (BitVec.ofNat 64 scanOff),
           .int .w64 (ab 0 + 48#64)] := by
      refine str_debug_blk11_step vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
        envCtx ab hstr_bnd runBase scanOff fromIdx b0 hcur_lt hbs0
        (fun hge => absurd hge (by omega)) (fun _ => ?_)
      have hcl1 : (1 : Nat) =
          if (BitVec.zeroExtend 32 b0).toNat < 0x80 then 1
          else if (BitVec.zeroExtend 32 b0).toNat < 0x800 then 2
          else if (BitVec.zeroExtend 32 b0).toNat < 0x10000 then 3 else 4 := by
        have hlt32 : (BitVec.zeroExtend 32 b0).toNat < 0x80 := by
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32)]
          exact hb0_lt
        simp only [hlt32, ↓reduceIte]
      have htake_step : List.take (curIdx - fromIdx) (List.drop fromIdx bs) ++ [b0] =
          List.take (curIdx + 1 - fromIdx) (List.drop fromIdx bs) := by
        rw [show curIdx + 1 - fromIdx = (curIdx - fromIdx) + 1 by omega,
          List.take_succ_eq_append_getElem (by simp; omega), getElem_drop_eq hfrom hcur_lt hbs0]
      have hbody_eq :
          strDebugBodyChunks esc.escapeFn
            (List.take (curIdx - fromIdx) (List.drop fromIdx bs)) (b0 :: rest') =
          match esc.escapeFn (BitVec.zeroExtend 32 b0) with
          | .unescaped =>
              strDebugBodyChunks esc.escapeFn
                (List.take (curIdx + 1 - fromIdx) (List.drop fromIdx bs)) rest'
          | .bytes _ buf _ _ =>
              List.take (curIdx - fromIdx) (List.drop fromIdx bs) :: buf ::
                strDebugBodyChunks esc.escapeFn [] rest'
          | .singleChar ch _ =>
              List.take (curIdx - fromIdx) (List.drop fromIdx bs) :: [ch.truncate 8] ::
                strDebugBodyChunks esc.escapeFn [] rest' := by
        rw [strDebugBodyChunks.eq_def]
        simp only [hb0_lt, ↓reduceIte, hnp, Bool.false_eq_true, htake_step]
      exact str_debug_blk18_step vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
        envCtx ec ab hab_bnd hstr_bnd (BitVec.zeroExtend 32 b0) runBase scanOff 1 fromIdx
        (b0 :: rest') rest' hcl1 hfrom (by omega) hdrop' hv_from
        (hdrop.symm ▸ ValidUtf8.cons1 b0 rest' hb0_lt hv_rest) hv_rest hdone hbody_eq ih
    -- Block 6: load b0 via Shallow MemState, test 0x20 ≤ b0 < 0x7f
    let stStr := memStateSingleImmut sdq strPtr bs
    have hStrNw : (⟨strPtr, bs.length⟩ : Extent).NoWrap := hstr_bnd.1
    have hStrWs : stStr.WellSized := memStateSingleImmut_wellSized sdq strPtr bs
    refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)))
      (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    wp_erased_enter
    wp_erased_pure
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hcur_ptr])
      (by change curIdx + 1 ≤ bs.length; omega) ?_
    have hLb0 : stStr.readSlice ⟨0, curIdx, MemW.w8.bytes⟩ = [b0] := by
      change AtomSep.Pure.readSlice bs curIdx 1 = [b0]
      rw [readSlice_one_getElem hcur_lt, hbs0]
    rw [loadVal_w8_eq hLb0]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    by_cases hrange : 0x20 ≤ b0.toNat ∧ b0.toNat < 0x7f
    · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            ovf_addU_plain_v4 b0, hrange, and_self, decide_true]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Block 7: check b0 == 0x22
      wp_erased_enter
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      by_cases hq : b0 = 0x22#8
      · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by subst hq; rfl) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        exact Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
          (hblk11_nonplain (by simp [isPlainDebugAscii, hq]))
      · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
              beq_eq_false_iff_ne]
            intro heq; apply hq; apply BitVec.eq_of_toNat_eq
            have := congrArg BitVec.toNat heq
            simp [BitVec.truncate, BitVec.zeroExtend,
              Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32)] at this
            exact this) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        -- Block 8: check b0 == 0x5c
        wp_erased_enter
        wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        by_cases hbsl : b0 = 0x5c#8
        · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
            (by subst hbsl; rfl) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          exact Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
            (hblk11_nonplain (by simp [isPlainDebugAscii, hbsl]))
        · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
            (by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
                beq_eq_false_iff_ne]
              intro heq; apply hbsl; apply BitVec.eq_of_toNat_eq
              have := congrArg BitVec.toNat heq
              simp [BitVec.truncate, BitVec.zeroExtend,
                Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32)] at this
              exact this) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          -- Block 9: plain ASCII! scanOff' = scanOff + 1; remLen != scanOff' -> Block 6 else Block 10
          have hplain : isPlainDebugAscii b0 = true := by
            simp [isPlainDebugAscii, hrange.1, hrange.2, hq, hbsl]
          have htake_step : List.take (curIdx - fromIdx) (List.drop fromIdx bs) ++ [b0] =
              List.take (curIdx + 1 - fromIdx) (List.drop fromIdx bs) := by
            rw [show curIdx + 1 - fromIdx = (curIdx - fromIdx) + 1 by omega,
              List.take_succ_eq_append_getElem (by simp; omega), getElem_drop_eq hfrom hcur_lt hbs0]
          have hbody_plain :
              strDebugBodyChunks esc.escapeFn
                (List.take (curIdx - fromIdx) (List.drop fromIdx bs)) (b0 :: rest') =
              strDebugBodyChunks esc.escapeFn
                (List.take (curIdx + 1 - fromIdx) (List.drop fromIdx bs)) rest' := by
            rw [strDebugBodyChunks.eq_def]
            simp only [hb0_lt, ↓reduceIte, hplain, htake_step]
          wp_erased_enter
          wp_erased_pure
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          have hscan_add : BitVec.ofNat 64 scanOff + 1#64 = BitVec.ofNat 64 (scanOff + 1) :=
            (BitVec.ofNat_add _ _).symm
          by_cases hmore : runBase + (scanOff + 1) < bs.length
          · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
                  hscan_add, bv64_ne_ofNat (by omega : bs.length - runBase < 2 ^ 64)
                    (by omega : scanOff + 1 < 2 ^ 64)]
                simp [show bs.length - runBase ≠ scanOff + 1 by omega]) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            rw [hscan_add]
            refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
              (ih runBase (scanOff + 1) fromIdx sCur (by omega) hmore
                (by simpa [curIdx, Nat.add_assoc] using hdrop') hv_from
                (fun s' failed hw => hdone s' failed (by
                  rw [hbody_plain]
                  simpa [curIdx, Nat.add_assoc] using hw)))
          · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
                  hscan_add, bv64_ne_ofNat (by omega : bs.length - runBase < 2 ^ 64)
                    (by omega : scanOff + 1 < 2 ^ 64)]
                simp [show bs.length - runBase = scanOff + 1 by omega]) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            have hend_len : curIdx + 1 = bs.length := by omega
            have hrest_nil : rest' = [] := by
              rw [← hdrop', hend_len, List.drop_length]
            refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
              (str_debug_blk10_to_42 vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
                envCtx ec ab hab_bnd hstr_bnd runBase fromIdx (by omega) (by omega) hv_from
                (fun s' failed hw => hdone s' failed (by
                  rw [hbody_plain, hrest_nil, strDebugBodyChunks]
                  have htake_all : List.take (curIdx + 1 - fromIdx) (List.drop fromIdx bs) =
                      List.drop fromIdx bs := by
                    rw [hend_len]; exact List.take_of_length_le (by simp)
                  simpa [htake_all] using hw)))
    · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            ovf_addU_plain_v4 b0, hrange, decide_false]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      exact Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
        (hblk11_nonplain (by
          simp only [isPlainDebugAscii, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inl (Or.inl (by
            by_cases h1 : 0x20 ≤ b0.toNat
            · exact Or.inr (by omega)
            · exact Or.inl h1))))
  | cons2 b0 b1 rest' hlo hhi hb1_lo hb1_hi hv_rest ih =>
    intro runBase scanOff fromIdx sCur hfrom hlt hdrop hv_from hdone
    let curIdx := runBase + scanOff
    have hcur_lt : curIdx < bs.length := hlt
    have hlen_ge2 : curIdx + 2 ≤ bs.length := by
      have h := congrArg List.length hdrop; simp at h; omega
    have hbs0 : bs[curIdx] = b0 := by
      have h := List.drop_eq_getElem_cons hcur_lt; rw [hdrop] at h; exact (List.cons.inj h).1.symm
    have hdrop1 : List.drop (curIdx + 1) bs = b1 :: rest' := by
      have h := List.drop_eq_getElem_cons hcur_lt; rw [hdrop] at h; exact (List.cons.inj h).2.symm
    have hbs1 : bs[curIdx + 1]'(by omega) = b1 := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 1 < bs.length)
      rw [hdrop1] at h; exact (List.cons.inj h).1.symm
    have hdrop2 : List.drop (curIdx + 2) bs = rest' := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 1 < bs.length)
      rw [hdrop1] at h; exact (List.cons.inj h).2.symm
    -- Block 6 -> Block 11 -> Block 13
    refine str_debug_blk6_multibyte vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
      envCtx ab hstr_bnd runBase scanOff fromIdx b0 hcur_lt hbs0 (by omega) ?_
    -- Block 13: load b1 via Shallow MemState, b0 < 0xe0 is true -> Block 16 -> Block 18
    let stStr := memStateSingleImmut sdq strPtr bs
    have hStrNw : (⟨strPtr, bs.length⟩ : Extent).NoWrap := hstr_bnd.1
    have hStrWs : stStr.WellSized := memStateSingleImmut_wellSized sdq strPtr bs
    refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)))
      (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    wp_erased_enter
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx + 1) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, Val.as64, curIdx])
      (by change curIdx + 1 + 1 ≤ bs.length; omega) ?_
    have hLb1 : stStr.readSlice ⟨0, curIdx + 1, MemW.w8.bytes⟩ = [b1] := by
      change AtomSep.Pure.readSlice bs (curIdx + 1) 1 = [b1]
      rw [readSlice_one_getElem (by omega), hbs1]
    rw [loadVal_w8_eq hLb1]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hnext2 : strPtr + BitVec.ofNat 64 curIdx + 2#64 = strPtr + BitVec.ofNat 64 (curIdx + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have htrunc_b0 : BitVec.truncate 32 (BitVec.zeroExtend 64 b0) = BitVec.zeroExtend 32 b0 := by
      apply BitVec.eq_of_toNat_eq; have := b0.isLt; simp [BitVec.truncate, BitVec.zeroExtend]
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          htrunc_b0, BitVec.ult]
        have := b0.isLt
        simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32), hhi]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 16 -> Block 18 with decodeUtf8_2 b0 b1
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    simp only [htrunc_b0, trunc32_zext64, insertBits_utf8_2, BitVec.zero_or, curIdx, hnext2]
    have hbd2 := decodeUtf8_2_bounds (b1 := b1) hlo hhi
    have hcl2 : (2 : Nat) =
        if (decodeUtf8_2 b0 b1).toNat < 0x80 then 1
        else if (decodeUtf8_2 b0 b1).toNat < 0x800 then 2
        else if (decodeUtf8_2 b0 b1).toNat < 0x10000 then 3 else 4 := by
      simp [show ¬ (decodeUtf8_2 b0 b1).toNat < 0x80 by omega, hbd2.2]
    have htake_step : List.take (curIdx - fromIdx) (List.drop fromIdx bs) ++ [b0, b1] =
        List.take (curIdx + 2 - fromIdx) (List.drop fromIdx bs) := by
      rw [show curIdx + 2 - fromIdx = (curIdx - fromIdx) + 1 + 1 by omega,
        List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega),
        getElem_drop_eq hfrom hcur_lt hbs0,
        show (List.drop fromIdx bs)[curIdx - fromIdx + 1]'(by simp; omega) = b1 from by
          have := getElem_drop_eq (by omega : fromIdx ≤ curIdx + 1) (by omega) hbs1
          simpa [show curIdx + 1 - fromIdx = curIdx - fromIdx + 1 by omega] using this,
        List.append_assoc]; rfl
    have hbody_eq :
        strDebugBodyChunks esc.escapeFn
          (List.take (curIdx - fromIdx) (List.drop fromIdx bs)) (b0 :: b1 :: rest') =
        match esc.escapeFn (decodeUtf8_2 b0 b1) with
        | .unescaped =>
            strDebugBodyChunks esc.escapeFn
              (List.take (curIdx + 2 - fromIdx) (List.drop fromIdx bs)) rest'
        | .bytes _ buf _ _ =>
            List.take (curIdx - fromIdx) (List.drop fromIdx bs) :: buf ::
              strDebugBodyChunks esc.escapeFn [] rest'
        | .singleChar ch _ =>
            List.take (curIdx - fromIdx) (List.drop fromIdx bs) :: [ch.truncate 8] ::
              strDebugBodyChunks esc.escapeFn [] rest' := by
      rw [strDebugBodyChunks.eq_def]
      simp only [show ¬ b0.toNat < 0x80 by omega, hhi, ↓reduceIte, htake_step]
    exact Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
      (str_debug_blk18_step vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
        envCtx ec ab hab_bnd hstr_bnd (decodeUtf8_2 b0 b1) runBase scanOff 2 fromIdx
        (b0 :: b1 :: rest') rest' hcl2 hfrom hlen_ge2 hdrop2 hv_from
        (hdrop.symm ▸ ValidUtf8.cons2 b0 b1 rest' hlo hhi hb1_lo hb1_hi hv_rest) hv_rest hdone hbody_eq ih)
  | cons3 b0 b1 b2 rest' hlo hhi hb1_lo hb1_hi hb2_lo hb2_hi hc_lo hv_rest ih =>
    intro runBase scanOff fromIdx sCur hfrom hlt hdrop hv_from hdone
    let curIdx := runBase + scanOff
    have hcur_lt : curIdx < bs.length := hlt
    have hlen_ge3 : curIdx + 3 ≤ bs.length := by
      have h := congrArg List.length hdrop; simp at h; omega
    have hcur_ptr : strPtr + BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff =
        strPtr + BitVec.ofNat 64 curIdx := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hbs0 : bs[curIdx] = b0 := by
      have h := List.drop_eq_getElem_cons hcur_lt; rw [hdrop] at h; exact (List.cons.inj h).1.symm
    have hdrop1 : List.drop (curIdx + 1) bs = b1 :: b2 :: rest' := by
      have h := List.drop_eq_getElem_cons hcur_lt; rw [hdrop] at h; exact (List.cons.inj h).2.symm
    have hbs1 : bs[curIdx + 1]'(by omega) = b1 := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 1 < bs.length)
      rw [hdrop1] at h; exact (List.cons.inj h).1.symm
    have hdrop2 : List.drop (curIdx + 2) bs = b2 :: rest' := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 1 < bs.length)
      rw [hdrop1] at h; exact (List.cons.inj h).2.symm
    have hbs2 : bs[curIdx + 2]'(by omega) = b2 := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 2 < bs.length)
      rw [hdrop2] at h; exact (List.cons.inj h).1.symm
    have hdrop3 : List.drop (curIdx + 3) bs = rest' := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 2 < bs.length)
      rw [hdrop2] at h; exact (List.cons.inj h).2.symm
    -- Block 6 -> Block 11 -> Block 13
    refine str_debug_blk6_multibyte vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
      envCtx ab hstr_bnd runBase scanOff fromIdx b0 hcur_lt hbs0 (by omega) ?_
    -- Block 13 -> Block 14 -> Block 17 -> Block 18 (all loads via Shallow MemState)
    let stStr := memStateSingleImmut sdq strPtr bs
    have hStrNw : (⟨strPtr, bs.length⟩ : Extent).NoWrap := hstr_bnd.1
    have hStrWs : stStr.WellSized := memStateSingleImmut_wellSized sdq strPtr bs
    refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)))
      (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    wp_erased_enter
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx + 1) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, Val.as64, curIdx])
      (by change curIdx + 1 + 1 ≤ bs.length; omega) ?_
    have hLb1 : stStr.readSlice ⟨0, curIdx + 1, MemW.w8.bytes⟩ = [b1] := by
      change AtomSep.Pure.readSlice bs (curIdx + 1) 1 = [b1]
      rw [readSlice_one_getElem (by omega), hbs1]
    rw [loadVal_w8_eq hLb1]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have htrunc_b0 : BitVec.truncate 32 (BitVec.zeroExtend 64 b0) = BitVec.zeroExtend 32 b0 := by
      apply BitVec.eq_of_toNat_eq; have := b0.isLt; simp [BitVec.truncate, BitVec.zeroExtend]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          htrunc_b0, BitVec.ult]
        have := b0.isLt
        simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
          show ¬ b0.toNat < 0xe0 by omega]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 14: load b2 at curPtr + 2, b0 < 0xf0 is true -> Block 17 -> Block 18
    wp_erased_enter
    have hnext2 : strPtr + BitVec.ofNat 64 curIdx + 2#64 = strPtr + BitVec.ofNat 64 (curIdx + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx + 2) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, Val.as64, curIdx, hnext2])
      (by change curIdx + 2 + 1 ≤ bs.length; omega) ?_
    have hLb2 : stStr.readSlice ⟨0, curIdx + 2, MemW.w8.bytes⟩ = [b2] := by
      change AtomSep.Pure.readSlice bs (curIdx + 2) 1 = [b2]
      rw [readSlice_one_getElem (by omega), hbs2]
    rw [loadVal_w8_eq hLb2]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          htrunc_b0, BitVec.ult]
        have := b0.isLt
        simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32), hhi]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 17 -> Block 18 with decodeUtf8_3 b0 b1 b2
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hnext3 : strPtr + BitVec.ofNat 64 curIdx + 3#64 = strPtr + BitVec.ofNat 64 (curIdx + 3) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [hcur_ptr, htrunc_b0, trunc32_zext64, hnext3, decodeUtf8_3_v4 hlo hhi]
    have hc_hi : (decodeUtf8_3 b0 b1 b2).toNat < 0x10000 := decodeUtf8_3_lt
    have hcl3 : (3 : Nat) =
        if (decodeUtf8_3 b0 b1 b2).toNat < 0x80 then 1
        else if (decodeUtf8_3 b0 b1 b2).toNat < 0x800 then 2
        else if (decodeUtf8_3 b0 b1 b2).toNat < 0x10000 then 3 else 4 := by
      simp [show ¬ (decodeUtf8_3 b0 b1 b2).toNat < 0x80 by omega,
        show ¬ (decodeUtf8_3 b0 b1 b2).toNat < 0x800 by omega, hc_hi]
    have htake_step : List.take (curIdx - fromIdx) (List.drop fromIdx bs) ++ [b0, b1, b2] =
        List.take (curIdx + 3 - fromIdx) (List.drop fromIdx bs) := by
      rw [show curIdx + 3 - fromIdx = (curIdx - fromIdx) + 1 + 1 + 1 by omega,
        List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega),
        getElem_drop_eq hfrom hcur_lt hbs0,
        show (List.drop fromIdx bs)[curIdx - fromIdx + 1]'(by simp; omega) = b1 from by
          have := getElem_drop_eq (by omega : fromIdx ≤ curIdx + 1) (by omega) hbs1
          simpa [show curIdx + 1 - fromIdx = curIdx - fromIdx + 1 by omega] using this,
        show (List.drop fromIdx bs)[curIdx - fromIdx + 1 + 1]'(by simp; omega) = b2 from by
          have := getElem_drop_eq (by omega : fromIdx ≤ curIdx + 2) (by omega) hbs2
          simpa [show curIdx + 2 - fromIdx = curIdx - fromIdx + 1 + 1 by omega] using this,
        List.append_assoc, List.append_assoc]; rfl
    have hbody_eq :
        strDebugBodyChunks esc.escapeFn
          (List.take (curIdx - fromIdx) (List.drop fromIdx bs)) (b0 :: b1 :: b2 :: rest') =
        match esc.escapeFn (decodeUtf8_3 b0 b1 b2) with
        | .unescaped =>
            strDebugBodyChunks esc.escapeFn
              (List.take (curIdx + 3 - fromIdx) (List.drop fromIdx bs)) rest'
        | .bytes _ buf _ _ =>
            List.take (curIdx - fromIdx) (List.drop fromIdx bs) :: buf ::
              strDebugBodyChunks esc.escapeFn [] rest'
        | .singleChar ch _ =>
            List.take (curIdx - fromIdx) (List.drop fromIdx bs) :: [ch.truncate 8] ::
              strDebugBodyChunks esc.escapeFn [] rest' := by
      rw [strDebugBodyChunks.eq_def]
      simp only [show ¬ b0.toNat < 0x80 by omega, show ¬ b0.toNat < 0xe0 by omega, hhi,
        ↓reduceIte, htake_step]
    exact Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
      (str_debug_blk18_step vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
        envCtx ec ab hab_bnd hstr_bnd (decodeUtf8_3 b0 b1 b2) runBase scanOff 3 fromIdx
        (b0 :: b1 :: b2 :: rest') rest' hcl3 hfrom hlen_ge3 hdrop3 hv_from
        (hdrop.symm ▸ ValidUtf8.cons3 b0 b1 b2 rest' hlo hhi hb1_lo hb1_hi hb2_lo hb2_hi hc_lo hv_rest)
        hv_rest hdone hbody_eq ih)
  | cons4 b0 b1 b2 b3 rest' hlo hhi hb1_lo hb1_hi hb2_lo hb2_hi hb3_lo hb3_hi hc_lo hv_rest ih =>
    intro runBase scanOff fromIdx sCur hfrom hlt hdrop hv_from hdone
    let curIdx := runBase + scanOff
    have hcur_lt : curIdx < bs.length := hlt
    have hlen_ge4 : curIdx + 4 ≤ bs.length := by
      have h := congrArg List.length hdrop; simp at h; omega
    have hcur_ptr : strPtr + BitVec.ofNat 64 runBase + BitVec.ofNat 64 scanOff =
        strPtr + BitVec.ofNat 64 curIdx := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hbs0 : bs[curIdx] = b0 := by
      have h := List.drop_eq_getElem_cons hcur_lt; rw [hdrop] at h; exact (List.cons.inj h).1.symm
    have hdrop1 : List.drop (curIdx + 1) bs = b1 :: b2 :: b3 :: rest' := by
      have h := List.drop_eq_getElem_cons hcur_lt; rw [hdrop] at h; exact (List.cons.inj h).2.symm
    have hbs1 : bs[curIdx + 1]'(by omega) = b1 := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 1 < bs.length)
      rw [hdrop1] at h; exact (List.cons.inj h).1.symm
    have hdrop2 : List.drop (curIdx + 2) bs = b2 :: b3 :: rest' := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 1 < bs.length)
      rw [hdrop1] at h; exact (List.cons.inj h).2.symm
    have hbs2 : bs[curIdx + 2]'(by omega) = b2 := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 2 < bs.length)
      rw [hdrop2] at h; exact (List.cons.inj h).1.symm
    have hdrop3 : List.drop (curIdx + 3) bs = b3 :: rest' := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 2 < bs.length)
      rw [hdrop2] at h; exact (List.cons.inj h).2.symm
    have hbs3 : bs[curIdx + 3]'(by omega) = b3 := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 3 < bs.length)
      rw [hdrop3] at h; exact (List.cons.inj h).1.symm
    have hdrop4 : List.drop (curIdx + 4) bs = rest' := by
      have h := List.drop_eq_getElem_cons (by omega : curIdx + 3 < bs.length)
      rw [hdrop3] at h; exact (List.cons.inj h).2.symm
    -- Block 6 -> Block 11 -> Block 13
    refine str_debug_blk6_multibyte vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
      envCtx ab hstr_bnd runBase scanOff fromIdx b0 hcur_lt hbs0 (by omega) ?_
    -- Block 13 -> Block 14 -> Block 15 -> Block 18 (all loads via Shallow MemState)
    let stStr := memStateSingleImmut sdq strPtr bs
    have hStrNw : (⟨strPtr, bs.length⟩ : Extent).NoWrap := hstr_bnd.1
    have hStrWs : stStr.WellSized := memStateSingleImmut_wellSized sdq strPtr bs
    refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stStr ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr sCur false ∗
          strDebugStackSlots (ab 0) vt.writeCharFn vt.vtablePtr dataPtr (BitVec.ofNat 64 bs.length)))
      (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
    wp_erased_enter
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx + 1) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, Val.as64, curIdx])
      (by change curIdx + 1 + 1 ≤ bs.length; omega) ?_
    have hLb1 : stStr.readSlice ⟨0, curIdx + 1, MemW.w8.bytes⟩ = [b1] := by
      change AtomSep.Pure.readSlice bs (curIdx + 1) 1 = [b1]
      rw [readSlice_one_getElem (by omega), hbs1]
    rw [loadVal_w8_eq hLb1]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have htrunc_b0 : BitVec.truncate 32 (BitVec.zeroExtend 64 b0) = BitVec.zeroExtend 32 b0 := by
      apply BitVec.eq_of_toNat_eq; have := b0.isLt; simp [BitVec.truncate, BitVec.zeroExtend]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          htrunc_b0, BitVec.ult]
        have := b0.isLt
        simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
          show ¬ b0.toNat < 0xe0 by omega]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 14: load b2 at curPtr + 2, b0 < 0xf0 is false -> Block 15
    wp_erased_enter
    have hnext2 : strPtr + BitVec.ofNat 64 curIdx + 2#64 = strPtr + BitVec.ofNat 64 (curIdx + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx + 2) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, Val.as64, curIdx, hnext2])
      (by change curIdx + 2 + 1 ≤ bs.length; omega) ?_
    have hLb2 : stStr.readSlice ⟨0, curIdx + 2, MemW.w8.bytes⟩ = [b2] := by
      change AtomSep.Pure.readSlice bs (curIdx + 2) 1 = [b2]
      rw [readSlice_one_getElem (by omega), hbs2]
    rw [loadVal_w8_eq hLb2]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          htrunc_b0, BitVec.ult]
        have := b0.isLt
        simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
          show ¬ b0.toNat < 0xf0 by omega]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 15: load b3 at curPtr + 3 -> Block 18 with decodeUtf8_4 b0 b1 b2 b3
    wp_erased_enter
    have hnext3 : strPtr + BitVec.ofNat 64 curIdx + 3#64 = strPtr + BitVec.ofNat 64 (curIdx + 3) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := curIdx + 3) rfl hStrNw hStrWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, Val.as64, hcur_ptr, hnext3])
      (by change curIdx + 3 + 1 ≤ bs.length; omega) ?_
    have hLb3 : stStr.readSlice ⟨0, curIdx + 3, MemW.w8.bytes⟩ = [b3] := by
      change AtomSep.Pure.readSlice bs (curIdx + 3) 1 = [b3]
      rw [readSlice_one_getElem (by omega), hbs3]
    rw [loadVal_w8_eq hLb3]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hnext4 : strPtr + BitVec.ofNat 64 curIdx + 4#64 = strPtr + BitVec.ofNat 64 (curIdx + 4) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [hcur_ptr, htrunc_b0, trunc32_zext64, hnext4, insertBits_utf8_4]
    have hcl4 : (4 : Nat) =
        if (decodeUtf8_4 b0 b1 b2 b3).toNat < 0x80 then 1
        else if (decodeUtf8_4 b0 b1 b2 b3).toNat < 0x800 then 2
        else if (decodeUtf8_4 b0 b1 b2 b3).toNat < 0x10000 then 3 else 4 := by
      simp [show ¬ (decodeUtf8_4 b0 b1 b2 b3).toNat < 0x80 by omega,
        show ¬ (decodeUtf8_4 b0 b1 b2 b3).toNat < 0x800 by omega,
        show ¬ (decodeUtf8_4 b0 b1 b2 b3).toNat < 0x10000 by omega]
    have htake_step : List.take (curIdx - fromIdx) (List.drop fromIdx bs) ++ [b0, b1, b2, b3] =
        List.take (curIdx + 4 - fromIdx) (List.drop fromIdx bs) := by
      rw [show curIdx + 4 - fromIdx = (curIdx - fromIdx) + 1 + 1 + 1 + 1 by omega,
        List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega),
        getElem_drop_eq hfrom hcur_lt hbs0,
        show (List.drop fromIdx bs)[curIdx - fromIdx + 1]'(by simp; omega) = b1 from by
          have := getElem_drop_eq (by omega : fromIdx ≤ curIdx + 1) (by omega) hbs1
          simpa [show curIdx + 1 - fromIdx = curIdx - fromIdx + 1 by omega] using this,
        show (List.drop fromIdx bs)[curIdx - fromIdx + 1 + 1]'(by simp; omega) = b2 from by
          have := getElem_drop_eq (by omega : fromIdx ≤ curIdx + 2) (by omega) hbs2
          simpa [show curIdx + 2 - fromIdx = curIdx - fromIdx + 1 + 1 by omega] using this,
        show (List.drop fromIdx bs)[curIdx - fromIdx + 1 + 1 + 1]'(by simp; omega) = b3 from by
          have := getElem_drop_eq (by omega : fromIdx ≤ curIdx + 3) (by omega) hbs3
          simpa [show curIdx + 3 - fromIdx = curIdx - fromIdx + 1 + 1 + 1 by omega] using this,
        List.append_assoc, List.append_assoc, List.append_assoc]; rfl
    have hbody_eq :
        strDebugBodyChunks esc.escapeFn
          (List.take (curIdx - fromIdx) (List.drop fromIdx bs)) (b0 :: b1 :: b2 :: b3 :: rest') =
        match esc.escapeFn (decodeUtf8_4 b0 b1 b2 b3) with
        | .unescaped =>
            strDebugBodyChunks esc.escapeFn
              (List.take (curIdx + 4 - fromIdx) (List.drop fromIdx bs)) rest'
        | .bytes _ buf _ _ =>
            List.take (curIdx - fromIdx) (List.drop fromIdx bs) :: buf ::
              strDebugBodyChunks esc.escapeFn [] rest'
        | .singleChar ch _ =>
            List.take (curIdx - fromIdx) (List.drop fromIdx bs) :: [ch.truncate 8] ::
              strDebugBodyChunks esc.escapeFn [] rest' := by
      rw [strDebugBodyChunks.eq_def]
      simp only [show ¬ b0.toNat < 0x80 by omega, show ¬ b0.toNat < 0xe0 by omega,
        show ¬ b0.toNat < 0xf0 by omega, ↓reduceIte, htake_step]
    exact Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm)
      (str_debug_blk18_step vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s sCur
        envCtx ec ab hab_bnd hstr_bnd (decodeUtf8_4 b0 b1 b2 b3) runBase scanOff 4 fromIdx
        (b0 :: b1 :: b2 :: b3 :: rest') rest' hcl4 hfrom hlen_ge4 hdrop4 hv_from
        (hdrop.symm ▸ ValidUtf8.cons4 b0 b1 b2 b3 rest' hlo hhi hb1_lo hb1_hi hb2_lo hb2_hi
          hb3_lo hb3_hi hc_lo hv_rest)
        hv_rest hdone hbody_eq ih)

/-- Lift a basic-update precondition into `AbiCallOk` via `Reaches.bupd_left`. -/
private theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {s1 s2 : AbiSpec}
    (hok : AbiCallOk onExit entry ctx s1)
    (hstack : s1.stackNeed ≤ s2.stackNeed)
    (hpre : ∀ rb, s2.pre rb ⊢ |==> s1.pre rb)
    (hpost : s1.post = s2.post) :
    AbiCallOk onExit entry ctx s2 := by
  intro rb cap hsp hcap
  have h1 := hok rb cap hsp (Nat.le_trans hstack hcap)
  rw [hpost] at h1
  refine Reaches.bupd_left ?_ h1
  refine Entails.trans (by sep_perm : _ ⊢ s2.pre rb ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
  refine Entails.trans (sepConj_mono_left _ (hpre rb)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

/-- Atom-level verification of `<str as core::fmt::Debug>::fmt`
    (`rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom`). -/
theorem str_debug_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom pl)
    (hven_no : ∀ off ∈ [0x13c, 0x2cc, 0x35c],
      pl.veneerAt rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.id off = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.id)
      ctx
      (strDebugSpec vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s) := by
  let escV4Spec (outPtr : BitVec 64) (c : BitVec 32) : V4CallSpec SepProp := {
    cc := ccId_gpr 3 0
    pre := fun args =>
      ⌜args = [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 c), .int .w64 0x10001#64] ∧
        outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (|==> ptsToUninit outPtr 16)
    post := fun _ rets =>
      ⌜rets = []⌝ ∗
      ∃ₛ raw : List (BitVec 8),
        ⌜EscapeBufMatches raw (esc.escapeFn c)⌝ ∗
        ptsTo outPtr .full raw
  }
  let writeCharV4Spec (ch : BitVec 32) (s0 : σ) : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1
    pre := fun args =>
      ⌜args = [.int .w64 dataPtr, .int .w64 (BitVec.zeroExtend 64 ch)]⌝ ∗
      vt.recv dataPtr s0 false
    post := fun _ rets =>
      ∃ₛ failed : Bool, ∃ₛ s1 : σ, ∃ₛ rv : BitVec 64,
        ⌜vt.onWrite s0 [ch.truncate 8] s1 failed ∧
          rets = [.int .w64 rv] ∧
          rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s1 failed
  }
  let writeStrV4Spec (ptr : BitVec 64) (dq : Dfrac) (chunk : List (BitVec 8)) (s0 : σ) :
      V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      ⌜args = [.int .w64 dataPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 chunk.length)] ∧
        ptr.toNat + chunk.length ≤ 2 ^ 64⌝ ∗
      ptsTo ptr dq chunk ∗
      vt.recv dataPtr s0 false
    post := fun _ rets =>
      ptsTo ptr dq chunk ∗
      ∃ₛ failed : Bool, ∃ₛ s1 : σ, ∃ₛ rv : BitVec 64,
        ⌜vt.onWrite s0 chunk s1 failed ∧
          rets = [.int .w64 rv] ∧
          rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s1 failed
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtomId
    calls := fun _ cc spec =>
      cc = ccId_gpr 3 0 ∧ ∃ outPtr c, spec = escV4Spec outPtr c
    callsInd := fun fnPtr cc spec =>
      (fnPtr = vt.writeCharFn ∧ cc = ccId_gpr 2 1 ∧ ∃ ch s0, ch.toNat < 0x80 ∧ spec = writeCharV4Spec ch s0) ∨
      (fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ ∃ ptr dq chunk s0, spec = writeStrV4Spec ptr dq chunk s0)
  }
  have ec : StrDebugEnvCalls vt esc dataPtr envCtx := {
    hEsc := fun outPtr c => ⟨rfl, outPtr, c, rfl⟩
    hWC := fun ch s0 hch => Or.inl ⟨rfl, rfl, ch, s0, hch, rfl⟩
    hWS := fun ptr dq chunk s0 => Or.inr ⟨rfl, rfl, ptr, dq, chunk, s0, rfl⟩
  }
  have hLower := strDebug_lower_l2 (onExit := onExit) pl ctx envCtx
    esc.stackNeed vt.stackNeed vt.writeCharStackNeed hcode
    (hven_no 0x13c (by simp))
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, outPtr, c, rfl⟩
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      let escAbiBupd : AbiSpec := {
        stackNeed := esc.stackNeed
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1.truncate 32 = c ∧ rb.x2.truncate 32 = 0x10001#32 ∧
            outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          (|==> ptsToUninit outPtr 16)
        post := fun _ _ =>
          ∃ₛ raw : List (BitVec 8),
            ⌜EscapeBufMatches raw (esc.escapeFn c)⌝ ∗
            ptsTo outPtr .full raw
      }
      have hEscBupd : AbiCallOk onExit
          (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtomId) ctx escAbiBupd :=
        abiCallOk_bupd_pre (esc.hok outPtr c) (Nat.le_refl _)
          (fun rb => by dsimp only [escAbiBupd]; exact bupd_frame_l _ _) rfl
      exact fnSpecAt_of_abiCallOk_v4 (cc := cc3_0) (stackNeed := esc.stackNeed) hSig (Nat.le_refl _)
        (fun rb => by
          dsimp only [escV4Spec, escAbiBupd, readCallConvArgs, cc3_0, aapcs64CallConv,
            List.map, Arm64Loc.readMachineRegs]
          refine sepConj_mono_left _ (pure_elim fun ⟨heq, hbnd⟩ => ?_)
          injection heq with h0 hr1; injection hr1 with h1 hr2; injection hr2 with h2 _
          injection h0 with _ h0; injection h1 with _ h1; injection h2 with _ h2
          change rb.x0 = _ at h0; change rb.x1 = _ at h1; change rb.x2 = _ at h2
          exact pure_intro ⟨h0, by rw [h1, trunc32_zext64], by rw [h2]; rfl, hbnd⟩)
        (fun rb rb' => by
          dsimp only [escV4Spec, escAbiBupd, readCallConvRets, cc3_0,
            aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          exact pure_sepConj_intro_left rfl (Entails.refl _))
        hEscBupd)
    (fun sig fnPtr spec hSig hCall => by
      rcases hCall with ⟨rfl, _, ch, s0, hch, rfl⟩ | ⟨_, hcc, _⟩
      · exact fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := vt.writeCharStackNeed) hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [writeCharV4Spec, fmtWriteCharSpec, readCallConvArgs, cc2_1, aapcs64CallConv,
              List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_left _ (pure_elim fun heq => ?_)
            injection heq with h0 hr1; injection hr1 with h1 _
            injection h0 with _ h0; injection h1 with _ h1
            change rb.x0 = _ at h0; change rb.x1 = _ at h1
            exact pure_intro ⟨h0, by rw [h1, trunc32_zext64]⟩)
          (fun rb rb' => by
            dsimp only [writeCharV4Spec, fmtWriteCharSpec, readCallConvRets, cc2_1, aapcs64CallConv,
              List.map, Arm64Loc.readMachineRegs]
            refine sepExists_elim fun failed => sepExists_elim fun s1 => ?_
            refine Entails.trans ?_ (sepExists_intro _ failed)
            refine Entails.trans ?_ (sepExists_intro _ s1)
            refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
            refine sepConj_mono_left _ (pure_elim fun ⟨hw, hr⟩ => pure_intro ⟨hw, rfl, hr⟩))
          (vt.hwrite_char dataPtr ch s0 hch)
      · simp [ccId_gpr] at hcc)
    (fun sig fnPtr spec hSig hCall => by
      rcases hCall with ⟨_, hcc, _⟩ | ⟨rfl, _, ptr, dq, chunk, s0, rfl⟩
      · simp [ccId_gpr] at hcc
      · exact fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := vt.stackNeed) hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [writeStrV4Spec, fmtWriteStrSpec, readCallConvArgs, cc3_1, aapcs64CallConv,
              List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_left _ (pure_elim fun ⟨heq, hbnd⟩ => ?_)
            injection heq with h0 hr1; injection hr1 with h1 hr2; injection hr2 with h2 _
            injection h0 with _ h0; injection h1 with _ h1; injection h2 with _ h2
            exact pure_intro ⟨h0, h1, h2, hbnd⟩)
          (fun rb rb' => by
            dsimp only [writeStrV4Spec, fmtWriteStrSpec, readCallConvRets, cc3_1, aapcs64CallConv,
              List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_right _ ?_
            refine sepExists_elim fun failed => sepExists_elim fun s1 => ?_
            refine Entails.trans ?_ (sepExists_intro _ failed)
            refine Entails.trans ?_ (sepExists_intro _ s1)
            refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
            refine sepConj_mono_left _ (pure_elim fun ⟨hw, hr⟩ => pure_intro ⟨hw, rfl, hr⟩))
          (vt.hwrite_str dataPtr ptr dq chunk s0))
  let abiSpec := strDebugSpec vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      ctx ∗
      ⌜args = [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 fmtPtr] ∧
        strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length < 2 ^ 64 ∧
        fmtPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        ValidUtf8 bs⌝ ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr s false
    post := fun _ rets =>
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ rv : BitVec 64,
        ⌜WriteSeqRel vt.onWrite (strDebugChunks esc.escapeFn bs) s s' failed ∧
          rets = [.int .w64 rv] ∧
          rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed
  }
  let abiSpecCtx : AbiSpec := {
    stackNeed := abiSpec.stackNeed
    pre := fun rb => ctx ∗ abiSpec.pre rb
    post := abiSpec.post
  }
  have hCtxOk : AbiCallOk onExit
      (pl.atomAddr rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.id) ctx abiSpecCtx := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrMod16_conseq (v4Spec := v4Spec)
      (hStack := Nat.le_refl _)
      (hPre := fun rb => by
        dsimp only [abiSpecCtx, abiSpec, v4Spec, strDebugSpec, readCallConvArgs, cc3_1,
          aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
        refine sepConj_mono_right _ (sepConj_mono_left _ (pure_elim fun
          ⟨h0, h1, h2, hsb, hbl, hfa, hfb, hvu⟩ => pure_intro ?_))
        exact ⟨by change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _; rw [h0, h1, h2],
          hsb, hbl, hfa, hfb, hvu⟩)
      (hPost := fun _ rb' => by
        dsimp only [abiSpecCtx, abiSpec, v4Spec, strDebugSpec, readCallConvRets, cc3_1,
          aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine sepExists_elim fun failed => sepExists_elim fun s' => sepExists_elim fun rv => ?_
        refine Entails.trans ?_ (sepExists_intro _ failed)
        refine Entails.trans ?_ (sepExists_intro _ s')
        refine sepConj_mono_left _ (pure_elim fun ⟨hw, hrets, htr⟩ => pure_intro ?_)
        injection hrets with h0 _; injection h0 with _ h0
        change rb'.x0 = rv at h0
        exact ⟨hw, by rw [h0, htr]⟩)
      hLower ?_
    intro args ab _
    dsimp only [v4Spec, allocaRes]
    have halloc_eq : strDebug_l2.allocas = [{ size := 48, align := 8 }] := rfl
    rw [halloc_eq]
    dsimp only [allocaResAux]
    change _ ⊢ wpBlockTerm _ _ _ _ strDebug_l2 _
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab)
      (strDebugV4Post vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s ab) _ 0 _
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜args = [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 fmtPtr] ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ ValidUtf8 bs⌝ ∗
        ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
        ctx ∗
        ptsTo strPtr sdq bs ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr s false ∗
        ptsToUninit (ab 0) 48) ?_
    refine pure_sepConj_elim_left ?_
    rintro ⟨rfl, hsb, hbl, _, hfb, hvalid⟩
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    have hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 := ⟨hsb, hbl⟩
    have hctx_slots : ctx ⊢
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo (vt.vtablePtr + 0x20#64) .discarded (leBytes64 vt.writeCharFn) :=
      Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono vt.hvtable_slot vt.hvtable_char_slot)
    refine Entails.trans (sepConj_mono_left _ hctx_slots) ?_
    -- Block 0: load dataPtr, vtPtr, writeCharFn; call writeCharFn(dataPtr, 0x22)
    wp_erased_enter
    wp_erased_pure
    have hfmt_eq := ptsTo_fmt24_eq (dq := fdq) (dataPtr := dataPtr) (vtablePtr := vt.vtablePtr)
      (flags := flags) (width := width) (prec := prec) hfb
    refine Entails.trans (by
        rw [hfmt_eq]; sep_perm : _ ⊢
        ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗
        (ptsTo (fmtPtr + 8#64) fdq (leBytes64 vt.vtablePtr) ∗
          ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo (vt.vtablePtr + 0x20#64) .discarded (leBytes64 vt.writeCharFn) ∗
          ptsTo strPtr sdq bs ∗
          vt.recv dataPtr s false ∗
          ptsToUninit (ab 0) 48)) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := fmtPtr) (dq := fdq)
      (bs := leBytes64 dataPtr) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    have hdec_dp : Val.decodeLE .w64 (leBytes64 dataPtr) = .int .w64 dataPtr := by
      simp [Val.decodeLE, word64OfBytesLE_leBytes64]
    rw [hdec_dp]
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (fmtPtr + 8#64) fdq (leBytes64 vt.vtablePtr) ∗
        (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗
          ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo (vt.vtablePtr + 0x20#64) .discarded (leBytes64 vt.writeCharFn) ∗
          ptsTo strPtr sdq bs ∗
          vt.recv dataPtr s false ∗
          ptsToUninit (ab 0) 48)) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := fmtPtr + 8#64) (dq := fdq)
      (bs := leBytes64 vt.vtablePtr) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    have hdec_vt : Val.decodeLE .w64 (leBytes64 vt.vtablePtr) = .int .w64 vt.vtablePtr := by
      simp [Val.decodeLE, word64OfBytesLE_leBytes64]
    rw [hdec_vt]
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗
          ptsTo (fmtPtr + 8#64) fdq (leBytes64 vt.vtablePtr) ∗
          ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags ++ leBytes16 width ++ leBytes16 prec)) ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo (vt.vtablePtr + 0x20#64) .discarded (leBytes64 vt.writeCharFn) ∗
          ptsTo strPtr sdq bs ∗
          vt.recv dataPtr s false ∗
          ptsToUninit (ab 0) 48)) ?_
    rw [← hfmt_eq]
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (vt.vtablePtr + 0x20#64) .discarded (leBytes64 vt.writeCharFn) ∗
        (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          vt.recv dataPtr s false ∗
          ptsToUninit (ab 0) 48)) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := vt.vtablePtr + 0x20#64) (dq := .discarded)
      (bs := leBytes64 vt.writeCharFn) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    have hdec_wc : Val.decodeLE .w64 (leBytes64 vt.writeCharFn) = .int .w64 vt.writeCharFn := by
      simp [Val.decodeLE, word64OfBytesLE_leBytes64]
    rw [hdec_wc]
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    -- Drop the discarded writeChar slot now that writeCharFn is loaded
    refine Entails.trans (sepConj_elim_right _ _) ?_
    wp_erased_pure
    refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab
      (fun out _ => onExit out)
      (F := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo strPtr sdq bs ∗
        ptsToUninit (ab 0) 48)
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD, Val.as64]
        exact ec.hWC 0x22#32 s (by decide)) ?_ fun ret0 => ?_
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj,
        envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD, BitVec.zero_or]
      refine Entails.trans ?_
        (sepConj_mono_left _ (pure_sepConj_intro_left rfl (Entails.refl _)))
      sep_perm
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ f0 : Bool, ∃ₛ s0 : σ, ∃ₛ rv0 : BitVec 64,
          ⌜vt.onWrite s [0x22#8] s0 f0 ∧
            ret0 = [.int .w64 rv0] ∧
            rv0.truncate 32 = (if f0 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s0 f0) ∗
        (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo strPtr sdq bs ∗
          ptsToUninit (ab 0) 48)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun f0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rv0 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
    rintro ⟨hw0, rfl, hrv0⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases f0 with
    | true =>
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_ne_zero_of_trunc32 hrv0) ?_
      dsimp only [envGetList, List.map]
      refine Entails.trans ?_ (str_debug_blk51 vt esc envCtx ab strPtr sdq bs fmtPtr dataPtr fdq
        flags width prec s s0 (ptsToUninit (ab 0) 48) hab_bnd (bupd_intro _)
        (writeSeqRel_cons_fail hw0))
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ _)
        (sepConj_elim_right _ _)
    | false =>
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bit0_and_ne_zero_of_trunc32 hrv0) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      simp only [BitVec.zero_or]
      -- Block 1: store dataPtr at ab 0 + 16; branch on bs.length == 0
      wp_erased_enter
      wp_erased_pure
      have hEnc64 : ∀ x : BitVec 64, Val.encodeLE .w64 (.int .w64 x) = leBytes64 x := fun _ => rfl
      refine Entails.trans (by
          rw [ptsToUninit_48_split (ab 0)]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 16#64) 8 ∗
          (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
            ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
            ptsTo strPtr sdq bs ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s0 false)) ?_
      refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0 + 16#64)
        (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
      · simp [envGet]
      simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
        envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hEnc64]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      by_cases hnil_len : bs.length = 0
      · have hnil : bs = [] := List.eq_nil_of_length_eq_zero hnil_len
        subst hnil
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by simp [envGet]) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        -- Block 49 -> Block 50
        wp_erased_enter
        wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        refine Entails.trans ?_ (str_debug_blk50 vt esc strPtr sdq [] fmtPtr dataPtr fdq flags width prec s s0
          envCtx ec ab
          (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
            ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 16)
          hab_bnd (stackSlot16_reclaim (ab 0) dataPtr) hstr_bnd 0 (Nat.le_refl 0)
          (fun s' failed hw => writeSeqRel_cons_ok hw0 (by simpa [strDebugChunks, strDebugBodyChunks] using hw)))
        sep_perm
      · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
              bv64_eq_ofNat hbl (by decide : 0 < 2 ^ 64), hnil_len, decide_false]) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        -- Block 2: store writeCharFn, vtPtr, lenBv -> Block 5 -> Block 6 (`str_debug_loop`)
        wp_erased_enter
        wp_erased_pure
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0) 8 ∗
            (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
              ptsToUninit (ab 0 + 32#64) 16 ∗
              ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
              ptsTo strPtr sdq bs ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              vt.recv dataPtr s0 false)) ?_
        refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0)
          (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
        · simp [envGet]
        simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
          envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hEnc64]
        wp_erased_pure
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 8#64) 8 ∗
            (ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
              ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
              ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
              ptsTo strPtr sdq bs ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              vt.recv dataPtr s0 false)) ?_
        refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0 + 8#64)
          (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
        · simp [envGet]
        simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
          envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hEnc64]
        wp_erased_pure
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 24#64) 8 ∗
            (ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
              ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
              ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
              ptsToUninit (ab 0 + 32#64) 16 ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
              ptsTo strPtr sdq bs ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              vt.recv dataPtr s0 false)) ?_
        refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0 + 24#64)
          (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
        · simp [envGet]
        simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
          envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hEnc64]
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        simp only [BitVec.zero_or]
        -- Block 5 -> Block 6
        wp_erased_enter
        wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        simp only [BitVec.zero_or]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 32#64) 16 ∗
            (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
              ptsTo strPtr sdq bs ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              vt.recv dataPtr s0 false ∗
              ptsTo (ab 0) .full (leBytes64 vt.writeCharFn) ∗
              ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
              ptsTo (ab 0 + 16#64) .full (leBytes64 dataPtr) ∗
              ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)))) ?_
        refine Entails.trans (sepConj_mono_left _ (bupd_intro _)) ?_
        refine Entails.trans ?_ (by
          have hloop := str_debug_loop vt esc strPtr sdq bs fmtPtr dataPtr fdq
            flags width prec s envCtx ec ab hab_bnd hstr_bnd bs hvalid 0 0 0 s0
            (Nat.le_refl 0) (by omega) rfl hvalid
            (fun s' failed hw => writeSeqRel_cons_ok hw0 (by simpa [strDebugChunks] using hw))
          simpa only [Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hloop)
        dsimp only [strDebugStackSlots]; sep_perm
  intro rb cap hsp hcap
  apply Reaches.dupl_pers (C := ctx)
  refine Reaches.mono_pre ?_ (hCtxOk rb cap hsp hcap)
  dsimp only [abiSpecCtx]
  sep_perm

end StrDebugV4Proof

@[fn_spec "_RNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmt"]
theorem str_debug_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (hsym : pl.symAddr "_RNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmt" =
      pl.atomAddr rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.id)
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (esc : EscapeDebugExtContract onExit pl ctx)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom pl)
    (hven_no : ∀ off ∈ [0x13c, 0x2cc, 0x35c],
      pl.veneerAt rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.id off = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmt")
      ctx
      (strDebugSpec vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s) := by
  rw [hsym]
  exact str_debug_atom_ok onExit pl ctx vt esc strPtr sdq bs fmtPtr dataPtr fdq flags width prec s
    hcode hven_no

end VerifiedLibraries.RustStd
end
