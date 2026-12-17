/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Core Types, Contracts, and Pure Helpers for `printf_core` (`PrintfEngine.Types`)

- **Layer / Role**: Untrusted proof support (`Role::Proof`, zero TCB cost).
- **Purpose**: Defines musl `printf_core` flag constants, pure `states` DFA and
  jump-table functions, AArch64 `va_list` and `pop_arg` contracts matching
  `PrintfPopArg`, output-sink contracts matching `OutSink` / `PrintfPadVfprintf`,
  `strnlen` / `fmt_fp` / `___errno_location` callee bundles, and the `printf_core`
  saved-register / local-frame separation predicates. Zero dependency on generated
  atom tables.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Musl `printf_core` Flag Constants & Type Codes -/

@[expose] def FLAG_PAD_POS  : BitVec 32 := 0x00000001#32  -- ' ' (bit 0)
@[expose] def FLAG_ALT_FORM : BitVec 32 := 0x00000008#32  -- '#' (bit 3)
@[expose] def FLAG_GROUPED  : BitVec 32 := 0x00000080#32  -- '\'' (bit 7)
@[expose] def FLAG_MARK_POS : BitVec 32 := 0x00000800#32  -- '+' (bit 11)
@[expose] def FLAG_LEFT_ADJ : BitVec 32 := 0x00002000#32  -- '-' (bit 13)
@[expose] def FLAG_ZERO_PAD : BitVec 32 := 0x00010000#32  -- '0' (bit 16)
@[expose] def FLAG_MASK     : BitVec 32 := 0x00012889#32  -- all musl flag bits

/-- Musl `F_ERR` flag bit (`0x20`) in `FILE.flags` (`[f + 0]`). -/
@[expose] def FILE_F_ERR : BitVec 32 := 0x00000020#32

/-- Musl `EINVAL` (`22`) and `EOVERFLOW` (`75`). -/
@[expose] def ERRNO_EINVAL    : BitVec 32 := 22#32
@[expose] def ERRNO_EOVERFLOW : BitVec 32 := 75#32

/-! ## 2. Basic BitVec, Byte, & Separation Helpers -/

theorem add_pageOf_lo12Of (x : BitVec 64) :
    Obj.pageOf x + Obj.lo12Of x = x := by
  unfold Obj.pageOf Obj.lo12Of
  bv_solve

theorem replicate_add (m n : Nat) (x : BitVec 8) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- First index of byte `c` in `bs`, matching `StrBasic.bytesFindIdx`. -/
@[expose] def bytesFindIdx (bs : List (BitVec 8)) (c : BitVec 8) : Option Nat :=
  let rec go (i : Nat) : List (BitVec 8) → Option Nat
    | [] => none
    | b :: rest => if b == c then some i else go (i + 1) rest
  go 0 bs

/-- Unsigned 64-bit division by 10 via `umulh(n, 0xcccccccccccccccd) >>> 3`. -/
theorem umulh_div10_64 (n : BitVec 64) :
    ((BitVec.ofNat 64 ((n.toNat * (0xcccccccccccccccd#64 : BitVec 64).toNat) / 2 ^ 64)) >>> 3).toNat =
      n.toNat / 10 := by
  have hn : n.toNat < 2 ^ 64 := n.isLt
  have hc : (0xcccccccccccccccd#64 : BitVec 64).toNat = 14757395258967641293 := by decide
  rw [hc]
  have hdivLt : (n.toNat * 14757395258967641293) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdivLt]
  have hshift : ((n.toNat * 14757395258967641293) / 2 ^ 64) >>> 3 =
      (n.toNat * 14757395258967641293) / 2 ^ 67 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [hshift]
  omega

/-- Extract a persistent byte slice from an `ObjDataAtom` with no relocations. -/
theorem roData_ptsTo_slice {atom : ObjDataAtom} {pl : LinkPlacement} {off len : Nat}
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size)
    (hsub : off + len ≤ atom.size) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
        ((atom.bytes.drop off).take len) :=
  RODataAtomLoaded.to_ptsTo_slice hnorel hlen hsub

/-- Merge two adjacent `ptsToUninit` blocks when addresses match. -/
theorem ptsToUninit_merge_eq {base next : BitVec 64} {m n tot : Nat}
    (hnext : base + BitVec.ofNat 64 m = next) (htot : m + n = tot) (hle : tot ≤ 2 ^ 64) :
    (ptsToUninit base m ∗ ptsToUninit next n) = ptsToUninit base tot := by
  subst hnext; subst htot
  exact (ptsToUninit_split base m n hle).symm

/-- Reclaim a `ptsTo a .full bs` block of known length `len` into `ptsToUninit a len`. -/
theorem ptsTo_reclaim_len {a : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hlen : bs.length = len) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a len := by
  subst hlen; exact ptsTo_uninit_of_full a bs

/-- Apply a basic update on a sub-resource of a `Reaches` precondition. -/
theorem reaches_bupd_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hb : P ⊢ |==> Q) (hcont : Reaches onExit pc (Q ∗ R) post) :
    Reaches onExit pc (P ∗ R) post :=
  Reaches.bupd_in_pre_left (Entails.refl _) hb hcont

/-- Strengthen the precondition of a `Reaches` goal. -/
theorem reaches_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (h : Reaches onExit pc P' post) :
    Reaches onExit pc P post :=
  Reaches.conseq hpre (fun _ => Entails.refl _) h

/-- Duplicate a persistent context and project a persistent fact from it. -/
theorem pers_extract {ctx Q : SepProp} [SepPersistent ctx] (h : ctx ⊢ Q) :
    ctx ⊢ ctx ∗ Q :=
  Entails.trans (SepPersistent.persistent (P := ctx))
    (Entails.trans (by rw [← pers_dup_box ctx]; exact Entails.refl _)
      (sepConj_mono (pers_elim ctx) (Entails.trans (pers_elim ctx) h)))

/-- Reclaim two adjacent `ptsTo` blocks via `bupd`. -/
theorem bupd_pair {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    A ∗ B ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj C D)

/-- Frame-preserving SIMD callee-saved register equality (`v8..v15`). -/
@[expose] def SimdCalleeSavedEq (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem simdCalleeSavedEq_refl (rb : MachineRegs) : SimdCalleeSavedEq rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdCalleeSavedEq_trans {a b c : MachineRegs}
    (h1 : SimdCalleeSavedEq a b) (h2 : SimdCalleeSavedEq b c) : SimdCalleeSavedEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

theorem simdCalleeSavedEq_of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    SimdCalleeSavedEq a b :=
  ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩

/-! ## 3. Pure Musl `states` DFA Table, Jump-Table Offsets, & Constant Literals -/

/-- Pure specification of musl's `states[8][58]` DFA transition table (`ps ∈ 0..7`, `ch ∈ 'A'..'z'`). -/
@[expose] def muslStateTrans (ps : Nat) (ch : BitVec 8) : BitVec 8 :=
  match ps with
  | 0 =>
    if ch == 0x41#8 || ch == 0x45#8 || ch == 0x46#8 || ch == 0x47#8 ||
       ch == 0x61#8 || ch == 0x65#8 || ch == 0x66#8 || ch == 0x67#8 then 25#8
    else if ch == 0x43#8 || ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 11#8
    else if ch == 0x4c#8 then 5#8
    else if ch == 0x53#8 || ch == 0x6e#8 || ch == 0x73#8 then 9#8
    else if ch == 0x63#8 || ch == 0x64#8 || ch == 0x69#8 then 10#8
    else if ch == 0x68#8 then 3#8
    else if ch == 0x6a#8 then 7#8
    else if ch == 0x6c#8 then 1#8
    else if ch == 0x6d#8 then 27#8
    else if ch == 0x70#8 then 24#8
    else if ch == 0x74#8 || ch == 0x7a#8 then 6#8
    else 0#8
  | 1 =>
    if ch == 0x41#8 || ch == 0x45#8 || ch == 0x46#8 || ch == 0x47#8 ||
       ch == 0x61#8 || ch == 0x65#8 || ch == 0x66#8 || ch == 0x67#8 then 25#8
    else if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 14#8
    else if ch == 0x63#8 then 11#8
    else if ch == 0x64#8 || ch == 0x69#8 then 13#8
    else if ch == 0x6c#8 then 2#8
    else if ch == 0x6e#8 || ch == 0x73#8 then 9#8
    else 0#8
  | 2 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 12#8
    else if ch == 0x64#8 || ch == 0x69#8 then 19#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 3 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 16#8
    else if ch == 0x64#8 || ch == 0x69#8 then 15#8
    else if ch == 0x68#8 then 4#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 4 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 18#8
    else if ch == 0x64#8 || ch == 0x69#8 then 17#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 5 =>
    if ch == 0x41#8 || ch == 0x45#8 || ch == 0x46#8 || ch == 0x47#8 ||
       ch == 0x61#8 || ch == 0x65#8 || ch == 0x66#8 || ch == 0x67#8 then 26#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 6 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 20#8
    else if ch == 0x64#8 || ch == 0x69#8 then 23#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 7 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 22#8
    else if ch == 0x64#8 || ch == 0x69#8 then 21#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | _ => 0#8

/-- Pure target offset (relative to `printf_coreAtom`) of the jump table for `t ∈ 'A'..'x'`. -/
@[expose] def printfCoreJumpOffset (t : BitVec 8) : BitVec 64 :=
  if t == 0x41#8 || t == 0x45#8 || t == 0x46#8 || t == 0x47#8 ||
     t == 0x61#8 || t == 0x65#8 || t == 0x66#8 || t == 0x67#8 then 0x990#64
  else if t == 0x43#8 then 0x840#64
  else if t == 0x53#8 then 0x4f8#64
  else if t == 0x58#8 || t == 0x78#8 then 0x4dc#64
  else if t == 0x63#8 then 0x4d4#64
  else if t == 0x64#8 || t == 0x69#8 then 0x614#64
  else if t == 0x6d#8 then 0x7dc#64
  else if t == 0x6e#8 then 0x508#64
  else if t == 0x6f#8 then 0x5c8#64
  else if t == 0x70#8 then 0x574#64
  else if t == 0x73#8 then 0x828#64
  else if t == 0x75#8 then 0x660#64
  else 0x9bc#64

/-- ASCII uppercase hex digit `0..9, A..F` for nibble `n < 16`. -/
@[expose] def hexDigitUpper (n : Nat) : BitVec 8 :=
  if n < 10 then BitVec.ofNat 8 (0x30 + n) else BitVec.ofNat 8 (0x41 + (n - 10))

/-- Musl `printf_core` prefix string `"-+   0X0x"` (9 bytes). -/
@[expose] def printfPrefixTable : List (BitVec 8) :=
  [0x2d#8, 0x2b#8, 0x20#8, 0x20#8, 0x20#8, 0x30#8, 0x58#8, 0x30#8, 0x78#8]

/-- Musl `"(null)\0"` string literal (7 bytes). -/
@[expose] def nullStrBytes : List (BitVec 8) :=
  [0x28#8, 0x6e#8, 0x75#8, 0x6c#8, 0x6c#8, 0x29#8, 0x00#8]

/-! ## 4. AArch64 `va_list` & `pop_arg` Contract (Matching `PrintfPopArg`) -/

/-- AArch64 `va_list` 32-byte representation (`__stack, __gr_top, __vr_top, __gr_offs, __vr_offs`).
    Definitionally identical to `PrintfWrappers.aarch64VaListPtsTo`. -/
@[expose] def vaListPtsTo (ap : BitVec 64) (dq : Dfrac)
    (stackPtr grTop vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) : SepProp :=
  ptsTo ap dq (AsmCore.leBytes64 stackPtr ++ AsmCore.leBytes64 grTop) ∗
  ptsTo (ap + 16#64) dq (AsmCore.leBytes64 vrTop ++ AsmCore.leBytes32 grOffs ++ AsmCore.leBytes32 vrOffs)

/-- Pure AArch64 `va_list` state (5 fields). -/
structure VaListState where
  stackPtr : BitVec 64
  grTop    : BitVec 64
  vrTop    : BitVec 64
  grOffs   : BitVec 32
  vrOffs   : BitVec 32
  deriving DecidableEq

/-- Number of bytes read from the `va_list` argument slot for musl printf `type`. -/
@[expose] def popArgReadSize (ty : BitVec 32) : Nat :=
  if ty == 10#32 || ty == 11#32 then 4
  else if ty == 15#32 || ty == 16#32 then 2
  else if ty == 17#32 || ty == 18#32 then 1
  else if ty == 9#32 || ty == 12#32 || ty == 13#32 || ty == 14#32 ||
      (19#32 ≤ ty && ty ≤ 24#32) || ty == 25#32 then 8
  else if ty == 26#32 then 16
  else 0

/-- Number of bytes written to `*arg` for musl printf `type`. -/
@[expose] def popArgWriteSize (ty : BitVec 32) : Nat :=
  if ty == 25#32 || ty == 26#32 then 16
  else if 9#32 ≤ ty && ty ≤ 24#32 then 8
  else 0

/-- Pure AArch64 `va_list` step for musl `pop_arg`: returns
    `(srcAddr, stackPtr', grOffs', vrOffs')`. -/
@[expose] def popArgVaStep (ty : BitVec 32) (stackPtr grTop vrTop : BitVec 64)
    (grOffs vrOffs : BitVec 32) : BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 :=
  if 9#32 ≤ ty && ty ≤ 24#32 then
    let grNext := grOffs + 8#32
    let inReg := grOffs.getLsbD 31 && !decide (0 < grNext.toInt)
    let grOut := if grOffs.getLsbD 31 then grNext else grOffs
    let adv : BitVec 64 :=
      if ty == 10#32 || ty == 11#32 || ty == 15#32 || ty == 16#32 || ty == 17#32 || ty == 18#32
      then 11#64 else 15#64
    let stkOut := if inReg then stackPtr else (stackPtr + adv) &&& 0xfffffffffffffff8#64
    let src := if inReg then grTop + grOffs.signExtend 64 else stackPtr
    (src, stkOut, grOut, vrOffs)
  else if ty == 25#32 then
    let vrNext := vrOffs + 16#32
    let inReg := vrOffs.getLsbD 31 && !decide (0 < vrNext.toInt)
    let vrOut := if vrOffs.getLsbD 31 then vrNext else vrOffs
    let stkOut := if inReg then stackPtr else (stackPtr + 15#64) &&& 0xfffffffffffffff8#64
    let src := if inReg then vrTop + vrOffs.signExtend 64 else stackPtr
    (src, stkOut, grOffs, vrOut)
  else if ty == 26#32 then
    let vrNext := vrOffs + 16#32
    let inReg := vrOffs.getLsbD 31 && !decide (0 < vrNext.toInt)
    let vrOut := if vrOffs.getLsbD 31 then vrNext else vrOffs
    let aligned := (stackPtr + 15#64) &&& 0xfffffffffffffff0#64
    let stkOut := if inReg then stackPtr else aligned + 16#64
    let src := if inReg then vrTop + vrOffs.signExtend 64 else aligned
    (src, stkOut, grOffs, vrOut)
  else
    (0#64, stackPtr, grOffs, vrOffs)

/-- Pure encoding of bytes written to `*arg` from `rawBs`, parameterized by `f64ToF128`. -/
@[expose] def popArgEncode (f64ToF128 : BitVec 64 → BitVec 128)
    (ty : BitVec 32) (rawBs : List (BitVec 8)) : List (BitVec 8) :=
  if ty == 10#32 then AsmCore.leBytes64 ((AsmCore.word32OfBytesLE rawBs 0).signExtend 64)
  else if ty == 11#32 then AsmCore.leBytes64 ((AsmCore.word32OfBytesLE rawBs 0).zeroExtend 64)
  else if ty == 15#32 then AsmCore.leBytes64 ((AsmCore.word16OfBytesLE rawBs 0).signExtend 64)
  else if ty == 16#32 then AsmCore.leBytes64 ((AsmCore.word16OfBytesLE rawBs 0).zeroExtend 64)
  else if ty == 17#32 then AsmCore.leBytes64 ((rawBs.getD 0 0#8).signExtend 64)
  else if ty == 18#32 then AsmCore.leBytes64 ((rawBs.getD 0 0#8).zeroExtend 64)
  else if ty == 9#32 || ty == 12#32 || ty == 13#32 || ty == 14#32 ||
      (19#32 ≤ ty && ty ≤ 24#32) then AsmCore.leBytes64 (AsmCore.word64OfBytesLE rawBs 0)
  else if ty == 25#32 then AsmCore.leBytes128 (f64ToF128 (AsmCore.word64OfBytesLE rawBs 0))
  else if ty == 26#32 then AsmCore.leBytes128 (AsmCore.word128OfBytesLE rawBs 0)
  else []

/-- `AbiSpec` for `pop_arg(argPtr, ty, ap)` matching `PrintfPopArg.popArgSpec`. -/
@[expose] def popArgCallSpec (f64ToF128 : BitVec 64 → BitVec 128)
    (argPtr ap stackPtr grTop vrTop : BitVec 64)
    (ty grOffs vrOffs : BitVec 32) (dqSrc : Dfrac)
    (oldArg rawBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre rb :=
    let step := popArgVaStep ty stackPtr grTop vrTop grOffs vrOffs
    ⌜rb.x0 = argPtr ∧ rb.x1.truncate 32 = ty ∧ rb.x2 = ap ∧
      oldArg.length = popArgWriteSize ty ∧ rawBs.length = popArgReadSize ty⌝ ∗
    vaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
    (if popArgWriteSize ty = 0 then emp else ptsTo argPtr .full oldArg) ∗
    (if popArgReadSize ty = 0 then emp else ptsTo step.1 dqSrc rawBs)
  post _ _ :=
    let step := popArgVaStep ty stackPtr grTop vrTop grOffs vrOffs
    vaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
    (if popArgWriteSize ty = 0 then emp else ptsTo argPtr .full (popArgEncode f64ToF128 ty rawBs)) ∗
    (if popArgReadSize ty = 0 then emp else ptsTo step.1 dqSrc rawBs)

/-! ## 5. Output Sink & Callee Contracts -/

/-- Contract for `__fwritex(s, bs.length, f)` on a non-error `FILE *f`. -/
@[expose] def fwritexSinkSpec (f s : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (flags : BitVec 32) (acc : List (BitVec 8)) (rest : List (BitVec 8) → SepProp)
    (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre rb :=
    ⌜rb.x0 = s ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = f ∧
      (flags &&& 0x20#32) = 0#32 ∧ bs.length < 2 ^ 64⌝ ∗
    ptsTo s dq bs ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest acc
  post _ _ :=
    ptsTo s dq bs ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest (acc ++ bs)

/-- Contract for `pad.part.0(f, c, w, l)` on a non-error `FILE *f` with `0 ≤ l < w`. -/
@[expose] def padSinkSpec (f : BitVec 64) (c : BitVec 8) (w l flags : BitVec 32)
    (acc : List (BitVec 8)) (rest : List (BitVec 8) → SepProp) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre rb :=
    ⌜rb.x0 = f ∧ rb.x1.truncate 32 = c.zeroExtend 32 ∧
      rb.x2.truncate 32 = w ∧ rb.x3.truncate 32 = l ∧
      (flags &&& 0x20#32) = 0#32 ∧ 0 ≤ l.toInt ∧ l.toInt < w.toInt⌝ ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest acc
  post _ _ :=
    ptsTo f .full (AsmCore.leBytes32 flags) ∗
    rest (acc ++ List.replicate (w.toInt - l.toInt).toNat c)

/-- Contract for `fmt_fp(f, y : q0, w, p, fl, t)` appending `outBs` to `rest acc`
    and returning `outBs.length` (when `< 2^31`). -/
@[expose] def fmtFpSinkSpec (f : BitVec 64) (y : BitVec 128) (w p fl t flags : BitVec 32)
    (acc outBs : List (BitVec 8)) (rest : List (BitVec 8) → SepProp)
    (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre rb :=
    ⌜rb.x0 = f ∧ rb.simd.v0 = y ∧ rb.x1.truncate 32 = w ∧ rb.x2.truncate 32 = p ∧
      rb.x3.truncate 32 = fl ∧ rb.x4.truncate 32 = t ∧
      (flags &&& 0x20#32) = 0#32 ∧ outBs.length < 2 ^ 31⌝ ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest acc
  post _ rb' :=
    ⌜rb'.x0.truncate 32 = BitVec.ofNat 32 outBs.length⌝ ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest (acc ++ outBs)

/-- Contract for `strnlen(s, maxLen)` supporting both bounded slices and NUL-terminated strings. -/
@[expose] def strnlenCallSpec (s maxLen : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (resLen : Nat) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre rb :=
    ⌜rb.x0 = s ∧ rb.x1 = maxLen ∧ s.toNat + bs.length ≤ 2 ^ 64 ∧ 1 ≤ s.toNat⌝ ∗
    ptsTo s dq bs
  post _ rb' :=
    ⌜rb'.x0 = BitVec.ofNat 64 resLen⌝ ∗
    ptsTo s dq bs

/-- Contract for `___errno_location() -> int *`. -/
@[expose] def errnoLocCallSpec (errnoPtr : BitVec 64) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre _ := emp
  post _ rb' := ⌜rb'.x0 = errnoPtr⌝

/-- Abstract output stream bundle for `printf_core` Pass 2. -/
structure PrintfOutSink (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (padAddr : BitVec 64) (f : BitVec 64) where
  rest : List (BitVec 8) → SepProp
  fwritexStk : Nat
  padStk : Nat
  fwritex_ok : ∀ (s : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (flags : BitVec 32)
      (acc : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__fwritex") ctx
        (fwritexSinkSpec f s dq bs flags acc rest fwritexStk)
  pad_ok : ∀ (c : BitVec 8) (w l flags : BitVec 32) (acc : List (BitVec 8)),
      AbiCallOk onExit padAddr ctx
        (padSinkSpec f c w l flags acc rest padStk)

/-- Abstract callee bundle for `printf_core` Pass 2 (all external & internal callees). -/
structure PrintfCoreCallees (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (padAddr popArgAddr fmtFpAddr : BitVec 64) (f : BitVec 64) where
  sink : PrintfOutSink onExit pl ctx padAddr f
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
      AbiCallOk onExit fmtFpAddr ctx
        (fmtFpSinkSpec f y w p fl t flags acc (fmtFpOut y w p fl t) sink.rest fmtFpStk)

/-- Stack need upper bound for `printf_core` (`224` frame bytes + max callee stack). -/
@[expose] def printfCoreStackNeed (fwStk padStk strnlenStk fmtFpStk : Nat) : Nat :=
  224 + max 48 (max fwStk (max padStk (max strnlenStk fmtFpStk)))

/-! ## 6. Saved-Register & Local-Frame Predicates -/

/-- Callee-saved register save area `[sp .. sp + 0x60)` written by `printf_core` prologue. -/
@[expose] def printfCoreSavedRegs (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo sp .full (AsmCore.leBytes64 rb0.x29 ++ AsmCore.leBytes64 rb0.x30) ∗
  ptsTo (sp + 0x10#64) .full (AsmCore.leBytes64 rb0.x19 ++ AsmCore.leBytes64 rb0.x20) ∗
  ptsTo (sp + 0x20#64) .full (AsmCore.leBytes64 rb0.x21 ++ AsmCore.leBytes64 rb0.x22) ∗
  ptsTo (sp + 0x30#64) .full (AsmCore.leBytes64 rb0.x23 ++ AsmCore.leBytes64 rb0.x24) ∗
  ptsTo (sp + 0x40#64) .full (AsmCore.leBytes64 rb0.x25 ++ AsmCore.leBytes64 rb0.x26) ∗
  ptsTo (sp + 0x50#64) .full (AsmCore.leBytes64 rb0.x27 ++ AsmCore.leBytes64 rb0.x28)

/-- Scratch spill slots `[sp+0x70..0x78)`, `[sp+0x88..0x90)`, `[sp+0x94..0xb0)`. -/
@[expose] def printfCoreScratch (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x70#64) 8 ∗
  ptsToUninit (sp + 0x88#64) 8 ∗
  ptsToUninit (sp + 0x94#64) 0x1c

/-- Local frame slots `[sp + 0x60 .. sp + 0xe0)` maintained across the outer loop of `printf_core`. -/
@[expose] def printfCoreFrame (sp ap nlType nlArg : BitVec 64) (nlUsed : BitVec 32) : SepProp :=
  ptsTo (sp + 0x60#64) .full (AsmCore.leBytes64 ap ++ AsmCore.leBytes64 (sp + 0xa0#64)) ∗
  ptsTo (sp + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
  ptsTo (sp + 0x90#64) .full (AsmCore.leBytes32 nlUsed) ∗
  printfCoreScratch sp ∗
  ptsToUninit (sp + 0xb0#64) 0x10 ∗
  ptsToUninit (sp + 0xc0#64) 0x20

/-- Reclaim the 96-byte callee-saved area `[sp .. sp + 0x60)` into `ptsToUninit sp 0x60`. -/
theorem printfCoreSavedRegs_reclaim (sp : BitVec 64) (rb0 : MachineRegs) :
    printfCoreSavedRegs sp rb0 ⊢ |==> ptsToUninit sp 0x60 := by
  unfold printfCoreSavedRegs
  have h0 := ptsTo_reclaim_len (a := sp) (bs := AsmCore.leBytes64 rb0.x29 ++ AsmCore.leBytes64 rb0.x30) (len := 16) (by simp)
  have h1 := ptsTo_reclaim_len (a := sp + 0x10#64) (bs := AsmCore.leBytes64 rb0.x19 ++ AsmCore.leBytes64 rb0.x20) (len := 16) (by simp)
  have h2 := ptsTo_reclaim_len (a := sp + 0x20#64) (bs := AsmCore.leBytes64 rb0.x21 ++ AsmCore.leBytes64 rb0.x22) (len := 16) (by simp)
  have h3 := ptsTo_reclaim_len (a := sp + 0x30#64) (bs := AsmCore.leBytes64 rb0.x23 ++ AsmCore.leBytes64 rb0.x24) (len := 16) (by simp)
  have h4 := ptsTo_reclaim_len (a := sp + 0x40#64) (bs := AsmCore.leBytes64 rb0.x25 ++ AsmCore.leBytes64 rb0.x26) (len := 16) (by simp)
  have h5 := ptsTo_reclaim_len (a := sp + 0x50#64) (bs := AsmCore.leBytes64 rb0.x27 ++ AsmCore.leBytes64 rb0.x28) (len := 16) (by simp)
  have hall := bupd_pair h0 (bupd_pair h1 (bupd_pair h2 (bupd_pair h3 (bupd_pair h4 h5))))
  refine Entails.trans hall (bupd_mono ?_)
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  rw [ptsToUninit_merge_eq (m := 16) (n := 16) (tot := 32) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 32) (n := 16) (tot := 48) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 48) (n := 16) (tot := 64) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 64) (n := 16) (tot := 80) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 80) (n := 16) (tot := 96) (by bv_omega) rfl (by omega)]
  exact Entails.refl _

/-- Reclaim `printfCoreFrame` into `ptsToUninit (sp + 0x60#64) 0x80`. -/
theorem printfCoreFrame_reclaim (sp ap nlType nlArg : BitVec 64) (nlUsed : BitVec 32) :
    printfCoreFrame sp ap nlType nlArg nlUsed ⊢ |==> ptsToUninit (sp + 0x60#64) 0x80 := by
  unfold printfCoreFrame printfCoreScratch
  have h1 := ptsTo_reclaim_len (a := sp + 0x60#64)
    (bs := AsmCore.leBytes64 ap ++ AsmCore.leBytes64 (sp + 0xa0#64)) (len := 16) (by simp)
  have h2 : ptsToUninit (sp + 0x70#64) 8 ⊢ |==> ptsToUninit (sp + 0x70#64) 8 := bupd_intro _
  have h3 := ptsTo_reclaim_len (a := sp + 0x78#64)
    (bs := AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) (len := 16) (by simp)
  have h4 : ptsToUninit (sp + 0x88#64) 8 ⊢ |==> ptsToUninit (sp + 0x88#64) 8 := bupd_intro _
  have h5 := ptsTo_reclaim_len (a := sp + 0x90#64) (bs := AsmCore.leBytes32 nlUsed) (len := 4) (by simp)
  have h6 : ptsToUninit (sp + 0x94#64) 0x1c ⊢ |==> ptsToUninit (sp + 0x94#64) 0x1c := bupd_intro _
  have h7 : ptsToUninit (sp + 0xb0#64) 0x10 ⊢ |==> ptsToUninit (sp + 0xb0#64) 0x10 := bupd_intro _
  have h8 : ptsToUninit (sp + 0xc0#64) 0x20 ⊢ |==> ptsToUninit (sp + 0xc0#64) 0x20 := bupd_intro _
  have hall := bupd_pair h1 (bupd_pair h2 (bupd_pair h3 (bupd_pair h4 (bupd_pair h5 (bupd_pair h6 (bupd_pair h7 h8))))))
  refine Entails.trans (by sep_perm) (Entails.trans hall (bupd_mono ?_))
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  rw [ptsToUninit_merge_eq (m := 16) (n := 8) (tot := 24) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 24) (n := 16) (tot := 40) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 40) (n := 8) (tot := 48) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 48) (n := 4) (tot := 52) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 52) (n := 28) (tot := 80) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 80) (n := 16) (tot := 96) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 96) (n := 32) (tot := 128) (by bv_omega) rfl (by omega)]
  exact Entails.refl _

end VerifiedLibraries.MuslRust.PrintfEngine
