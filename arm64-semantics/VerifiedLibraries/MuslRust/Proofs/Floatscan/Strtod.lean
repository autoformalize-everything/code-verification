/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatRoundBase
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.Decfloat
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.Floatscan
public import VerifiedLibraries.MuslRust.Proofs.Stdio.FileInv
public import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncD
public import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncS
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 400000

/-!
# Concrete Musl `strtold` / `strtod` / `strtof` Machine Proofs

Composes `DecfloatIface`, `Floatscan.mkFloatscanIface`, `FileLeafIface.shlim_ok`,
`F128TruncD.trunctfdf2_sym_ok`, and `F128TruncS.trunctfsf2_sym_ok` through musl's
`strtox`, `strtold`, `strtod`, and `strtof` wrapper atoms to export concrete pure
`AbiSpec` contracts over NUL-terminated strings (`FloatStrtoIface`).
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Concrete Pure `strto*` Specifications & Placement -/

public section

/-- Number of bytes by which `strtox` advances `*endptr` relative to `s`:
    `0` when `__floatscan` reset `__shlim(f, 0)` on parse failure, else `res.consumed`. -/
@[expose] def strtoxEndOffset (res : FloatscanResult) : Nat :=
  if res.didResetShlim then 0 else res.consumed

/-- Stack budget for `__floatscan` wired with `decfloat` and zero-stack `__shlim`. -/
@[expose] def floatscanClosedStk (addStk subStk mulStk divStk fmodStk : Nat) : Nat :=
  floatscanStk addStk subStk mulStk 0 (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0)

/-- Concrete `AbiSpec` for musl's internal `strtox(s, endptr, prec)` over a NUL-terminated buffer `bs`. -/
@[expose] def strtoxPureSpec (ops : F128Ops)
    (s endptr oldEnd tp : BitVec 64) (prec : BitVec 32)
    (dqBuf : Dfrac) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (addStk subStk mulStk divStk fmodStk : Nat) : AbiSpec :=
  let res := floatscanPure ops bs prec 1#32
  { stackNeed := 288 + floatscanClosedStk addStk subStk mulStk divStk fmodStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = prec ∧
        0#8 ∈ bs ∧ s.toNat + bs.length < 2 ^ 64 ∧ bs.length < 2 ^ 62⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗
      ptsTo s dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno),
    post := fun _ rb' =>
      ⌜rb'.simd.v0 = res.retVal⌝ ∗
      (if endptr ≠ 0#64 then
        ptsTo endptr .full (leBytes64 (s + BitVec.ofNat 64 (strtoxEndOffset res)))
       else emp) ∗
      ptsTo s dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) }

/-- Concrete `AbiSpec` for musl's `strtold(s, endptr)` returning `binary128` in `v0`. -/
@[expose] def strtoldPureSpec (ops : F128Ops)
    (s endptr oldEnd tp : BitVec 64)
    (dqBuf : Dfrac) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (addStk subStk mulStk divStk fmodStk : Nat) : AbiSpec :=
  let res := floatscanPure ops bs 2#32 1#32
  { stackNeed := 288 + floatscanClosedStk addStk subStk mulStk divStk fmodStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = endptr ∧
        0#8 ∈ bs ∧ s.toNat + bs.length < 2 ^ 64 ∧ bs.length < 2 ^ 62⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗
      ptsTo s dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno),
    post := fun _ rb' =>
      ⌜rb'.simd.v0 = res.retVal⌝ ∗
      (if endptr ≠ 0#64 then
        ptsTo endptr .full (leBytes64 (s + BitVec.ofNat 64 (strtoxEndOffset res)))
       else emp) ∗
      ptsTo s dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) }

/-- Concrete `AbiSpec` for musl's `strtod(s, endptr)` returning `binary64` in `d0`/`v0`. -/
@[expose] def strtodPureSpec (ops : F128Ops)
    (s endptr oldEnd tp : BitVec 64)
    (dqBuf : Dfrac) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (addStk subStk mulStk divStk fmodStk : Nat) : AbiSpec :=
  let res := floatscanPure ops bs 1#32 1#32
  { stackNeed := 16 + (288 + floatscanClosedStk addStk subStk mulStk divStk fmodStk),
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = endptr ∧
        0#8 ∈ bs ∧ s.toNat + bs.length < 2 ^ 64 ∧ bs.length < 2 ^ 62⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗
      ptsTo s dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno),
    post := fun _ rb' =>
      ⌜rb'.simd.v0 = BitVec.zeroExtend 128 (f128ToF64 res.retVal)⌝ ∗
      (if endptr ≠ 0#64 then
        ptsTo endptr .full (leBytes64 (s + BitVec.ofNat 64 (strtoxEndOffset res)))
       else emp) ∗
      ptsTo s dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) }

/-- Concrete `AbiSpec` for musl's `strtof(s, endptr)` returning `binary32` in `s0`/`v0`. -/
@[expose] def strtofPureSpec (ops : F128Ops)
    (s endptr oldEnd tp : BitVec 64)
    (dqBuf : Dfrac) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (addStk subStk mulStk divStk fmodStk : Nat) : AbiSpec :=
  let res := floatscanPure ops bs 0#32 1#32
  { stackNeed := 16 + (288 + floatscanClosedStk addStk subStk mulStk divStk fmodStk),
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = endptr ∧
        0#8 ∈ bs ∧ s.toNat + bs.length < 2 ^ 64 ∧ bs.length < 2 ^ 62⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗
      ptsTo s dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno),
    post := fun _ rb' =>
      ⌜rb'.simd.v0 = BitVec.zeroExtend 128 (f128ToF32 res.retVal)⌝ ∗
      (if endptr ≠ 0#64 then
        ptsTo endptr .full (leBytes64 (s + BitVec.ofNat 64 (strtoxEndOffset res)))
       else emp) ∗
      ptsTo s dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) }

/-- Persistent code context for the float-parsing wrapper atoms (`strtox`, `strtold`, `strtod`, `strtof`). -/
@[expose] def floatStrtoWrapCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded strtoxAtom pl ∗
  CodeAtomLoaded strtoldAtom pl ∗
  CodeAtomLoaded strtodAtom pl ∗
  CodeAtomLoaded strtofAtom pl

instance instSepPersistentFloatStrtoWrapCodeCtx (pl : LinkPlacement) :
    SepPersistent (floatStrtoWrapCodeCtx pl) := by
  unfold floatStrtoWrapCodeCtx; infer_instance

/-- Placement obligations for `strtox`, `strtold`, `strtod`, `strtof`, `__trunctfdf2`, `__trunctfsf2`. -/
@[expose] def FloatStrtoPlacement (pl : LinkPlacement) : Prop :=
  FloatscanPlacement pl ∧
  Trunctfdf2Placement pl ∧
  Trunctfsf2Placement pl ∧
  pl.symAddr "strtod" = pl.atomAddr strtodAtom.id ∧
  pl.symAddr "strtof" = pl.atomAddr strtofAtom.id ∧
  pl.symAddr "strtold" = pl.atomAddr strtoldAtom.id ∧
  pl.veneerAt strtoxAtom.id 52 = none ∧
  pl.veneerAt strtoxAtom.id 68 = none ∧
  pl.veneerAt strtodAtom.id 12 = none ∧
  pl.veneerAt strtodAtom.id 16 = none ∧
  pl.veneerAt strtofAtom.id 12 = none ∧
  pl.veneerAt strtofAtom.id 16 = none ∧
  pl.veneerAt strtoldAtom.id 4 = none

/-- Closed existential interface bundle for `__floatscan`, `strtold`, `strtod`, and `strtof`. -/
structure FloatStrtoIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ops : F128Ops) (addStk subStk mulStk divStk fmodStk : Nat) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  floatscan_ok : ∀ {shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
      f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs oldErrno PSh QSh,
    (∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) →
    AbiCallOk onExit (pl.symAddr "__floatscan") (Ctx ∗ ctxSh)
      (floatscanSpec ops f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs
        oldErrno addStk subStk mulStk shStk
        (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0) PSh QSh)
  strtold_ok : ∀ s endptr oldEnd tp dqBuf bs oldErrno,
    AbiCallOk onExit (pl.symAddr "strtold") Ctx
      (strtoldPureSpec ops s endptr oldEnd tp dqBuf bs oldErrno addStk subStk mulStk divStk fmodStk)
  strtod_ok : ∀ s endptr oldEnd tp dqBuf bs oldErrno,
    AbiCallOk onExit (pl.symAddr "strtod") Ctx
      (strtodPureSpec ops s endptr oldEnd tp dqBuf bs oldErrno addStk subStk mulStk divStk fmodStk)
  strtof_ok : ∀ s endptr oldEnd tp dqBuf bs oldErrno,
    AbiCallOk onExit (pl.symAddr "strtof") Ctx
      (strtofPureSpec ops s endptr oldEnd tp dqBuf bs oldErrno addStk subStk mulStk divStk fmodStk)

attribute [instance] FloatStrtoIface.isPers

end

/-! ## 2. Private Pure & `struct _IO_FILE` Bridging Helpers -/

private theorem strtoxAtom_id_eq : strtoxAtomId = strtoxAtom.id := rfl

private theorem leBytes64_len_st (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem leBytes32_len_st (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem bv64_add_ofNat (f a : BitVec 64) (n : Nat) (c : BitVec 64)
    (h : a + BitVec.ofNat 64 n = c) : f + a + BitVec.ofNat 64 n = f + c := by
  rw [BitVec.add_assoc, h]

private theorem bv64_add_add_eq (f a b c : BitVec 64) (h : a + b = c) :
    f + c = f + a + b := by
  rw [BitVec.add_assoc, h]

private theorem slice4_eq_leBytes32 (xs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ xs.length) :
    (xs.drop off).take 4 = leBytes32 (word32OfBytesLE xs off) := by
  have hlen : ((xs.drop off).take 4).length = 4 := by simp [List.length_take, List.length_drop]; omega
  rcases hEq : (xs.drop off).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [hEq] at hlen
  · simp [hEq] at hlen
  · simp [hEq] at hlen
  · simp [hEq] at hlen
  · have hrest : rest = [] := by
      rw [hEq] at hlen; simp only [List.length_cons] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    have hget : ∀ (k : Nat) (hk : k < 4),
        xs[off + k]'(by omega) = [b0, b1, b2, b3][k]'(by simp; omega) := by
      intro k hk
      have h1 : ((xs.drop off).take 4)[k]'(by rw [hEq]; simp; omega) =
          [b0, b1, b2, b3][k]'(by simp; omega) := by simp [hEq]
      simpa [List.getElem_take, List.getElem_drop] using h1
    have hg0 : xs.getD (off + 0) 0#8 = b0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hget 0 (by omega)
    have hg1 : xs.getD (off + 1) 0#8 = b1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hget 1 (by omega)
    have hg2 : xs.getD (off + 2) 0#8 = b2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hget 2 (by omega)
    have hg3 : xs.getD (off + 3) 0#8 = b3 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hget 3 (by omega)
    unfold word32OfBytesLE leBytes32
    simp only [Nat.add_zero] at hg0
    rw [hg0, hg1, hg2, hg3]
    simp only [List.cons.injEq, and_true]
    refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem slice8_eq_leBytes64 (xs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ xs.length) :
    (xs.drop off).take 8 = leBytes64 (word64OfBytesLE xs off) :=
  (AtomSep.Pure.leBytes64_word64OfBytesLE h).symm

private theorem ptsTo_peel_prefix (base : BitVec 64) (bs : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 off) .full (bs.drop off) =
      (ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have h1 : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
    have hd : (bs.drop off).drop len = bs.drop (off + len) := by rw [List.drop_drop]
    rw [← hd, List.take_append_drop]
  have hlen : ((bs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  conv => lhs; rw [h1]
  rw [ptsTo_append (by rw [hlen, List.length_drop]; omega), hlen,
      show base + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
        base + BitVec.ofNat 64 (off + len) by bv_omega]

private theorem ptsTo_drop_eq_take (bs : List (BitVec 8)) (off len : Nat)
    (h : bs.length = off + len) :
    bs.drop off = (bs.drop off).take len := by
  rw [List.take_of_length_le]; simp [List.length_drop]; omega

private def mkStrtoxFileState (s : BitVec 64) (bs0 bs1 bs2 : List (BitVec 8)) : MuslFileState where
  flags       := word32OfBytesLE bs0 0
  pad0        := word32OfBytesLE bs0 4
  rpos        := s
  rend        := BitVec.ofInt 64 (-1)
  closeFn     := word64OfBytesLE bs1 0
  wend        := word64OfBytesLE bs1 8
  wpos        := word64OfBytesLE bs1 16
  mustbezero1 := word64OfBytesLE bs1 24
  wbase       := word64OfBytesLE bs1 32
  readFn      := word64OfBytesLE bs1 40
  writeFn     := word64OfBytesLE bs1 48
  seekFn      := word64OfBytesLE bs1 56
  buf         := s
  bufSize     := word64OfBytesLE bs2 0
  prev        := word64OfBytesLE bs2 8
  next        := word64OfBytesLE bs2 16
  fd          := word32OfBytesLE bs2 24
  pipePid     := word32OfBytesLE bs2 28
  lockcount   := word64OfBytesLE bs2 32
  mode        := word32OfBytesLE bs2 40
  lock        := word32OfBytesLE bs2 44
  lbf         := word32OfBytesLE bs2 48
  pad1        := word32OfBytesLE bs2 52
  cookie      := word64OfBytesLE bs2 56
  off         := word64OfBytesLE bs2 64
  getlnBuf    := word64OfBytesLE bs2 72
  mustbezero2 := word64OfBytesLE bs2 80
  shend       := word64OfBytesLE bs2 88
  shlim       := word64OfBytesLE bs2 96
  shcnt       := word64OfBytesLE bs2 104
  prevLocked  := word64OfBytesLE bs2 112
  nextLocked  := word64OfBytesLE bs2 120
  locale      := word64OfBytesLE bs2 128

private theorem ptsTo_bs0_to_fields (f : BitVec 64) (bs0 : List (BitVec 8)) (h0 : bs0.length = 8) :
    ptsTo f .full bs0 ⊢
      ptsTo f .full (leBytes32 (word32OfBytesLE bs0 0)) ∗
      ptsTo (f + 0x04#64) .full (leBytes32 (word32OfBytesLE bs0 4)) := by
  have hpeel := ptsTo_peel_prefix f bs0 0 4 (by omega) (by omega)
  simp only [BitVec.add_zero, Nat.zero_add] at hpeel
  have hdrop0 : bs0.drop 0 = bs0 := rfl
  rw [← hdrop0, hpeel, ptsTo_drop_eq_take bs0 4 4 h0,
      slice4_eq_leBytes32 bs0 0 (by omega), slice4_eq_leBytes32 bs0 4 (by omega)]
  exact Entails.rfl

private theorem ptsTo_bs1_to_fields (f : BitVec 64) (bs1 : List (BitVec 8)) (h1 : bs1.length = 64) :
    ptsTo (f + 24#64) .full bs1 ⊢
      ptsTo (f + 0x18#64) .full (leBytes64 (word64OfBytesLE bs1 0)) ∗
      ptsTo (f + 0x20#64) .full (leBytes64 (word64OfBytesLE bs1 8) ++ leBytes64 (word64OfBytesLE bs1 16)) ∗
      ptsTo (f + 0x30#64) .full (leBytes64 (word64OfBytesLE bs1 24)) ∗
      ptsTo (f + 0x38#64) .full (leBytes64 (word64OfBytesLE bs1 32)) ∗
      ptsTo (f + 0x40#64) .full (leBytes64 (word64OfBytesLE bs1 40)) ∗
      ptsTo (f + 0x48#64) .full (leBytes64 (word64OfBytesLE bs1 48)) ∗
      ptsTo (f + 0x50#64) .full (leBytes64 (word64OfBytesLE bs1 56)) := by
  have hb : f + 24#64 = f + 0x18#64 + BitVec.ofNat 64 0 := by bv_omega
  conv => lhs; rw [hb, show bs1 = bs1.drop 0 by rfl]
  rw [ptsTo_peel_prefix (f + 0x18#64) bs1 0 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x18#64) bs1 8 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x18#64) bs1 16 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x18#64) bs1 24 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x18#64) bs1 32 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x18#64) bs1 40 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x18#64) bs1 48 8 (by omega) (by omega)]
  rw [ptsTo_drop_eq_take bs1 56 8 (by omega)]
  rw [slice8_eq_leBytes64 bs1 0 (by omega), slice8_eq_leBytes64 bs1 8 (by omega),
      slice8_eq_leBytes64 bs1 16 (by omega), slice8_eq_leBytes64 bs1 24 (by omega),
      slice8_eq_leBytes64 bs1 32 (by omega), slice8_eq_leBytes64 bs1 40 (by omega),
      slice8_eq_leBytes64 bs1 48 (by omega), slice8_eq_leBytes64 bs1 56 (by omega)]
  rw [ptsTo_append (addr := f + 0x20#64) (by simp [leBytes64]), leBytes64_len_st]
  have ha0 : f + 0x18#64 + BitVec.ofNat 64 0 = f + 0x18#64 := by bv_omega
  have ha8 : f + 0x18#64 + BitVec.ofNat 64 8 = f + 0x20#64 := by bv_omega
  have ha16 : f + 0x18#64 + BitVec.ofNat 64 16 = f + 0x20#64 + 8#64 := by bv_omega
  have ha24 : f + 0x18#64 + BitVec.ofNat 64 24 = f + 0x30#64 := by bv_omega
  have ha32 : f + 0x18#64 + BitVec.ofNat 64 32 = f + 0x38#64 := by bv_omega
  have ha40 : f + 0x18#64 + BitVec.ofNat 64 40 = f + 0x40#64 := by bv_omega
  have ha48 : f + 0x18#64 + BitVec.ofNat 64 48 = f + 0x48#64 := by bv_omega
  have ha56 : f + 0x18#64 + BitVec.ofNat 64 56 = f + 0x50#64 := by bv_omega
  rw [ha0, ha8, ha16, ha24, ha32, ha40, ha48, ha56]
  simp only [sepConj_assoc]
  exact Entails.rfl

private theorem ptsTo_bs2_to_fields (f s : BitVec 64) (bs2 : List (BitVec 8)) (h2 : bs2.length = 136) :
    ptsTo (f + 88#64) .full (leBytes64 s) ∗ ptsTo (f + 96#64) .full bs2 ⊢
      ptsTo (f + 0x58#64) .full (leBytes64 s ++ leBytes64 (word64OfBytesLE bs2 0)) ∗
      ptsTo (f + 0x68#64) .full (leBytes64 (word64OfBytesLE bs2 8)) ∗
      ptsTo (f + 0x70#64) .full (leBytes64 (word64OfBytesLE bs2 16)) ∗
      ptsTo (f + 0x78#64) .full (leBytes32 (word32OfBytesLE bs2 24)) ∗
      ptsTo (f + 0x7c#64) .full (leBytes32 (word32OfBytesLE bs2 28)) ∗
      ptsTo (f + 0x80#64) .full (leBytes64 (word64OfBytesLE bs2 32)) ∗
      ptsTo (f + 0x88#64) .full (leBytes32 (word32OfBytesLE bs2 40)) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 (word32OfBytesLE bs2 44)) ∗
      ptsTo (f + 0x90#64) .full (leBytes32 (word32OfBytesLE bs2 48)) ∗
      ptsTo (f + 0x94#64) .full (leBytes32 (word32OfBytesLE bs2 52)) ∗
      ptsTo (f + 0x98#64) .full (leBytes64 (word64OfBytesLE bs2 56)) ∗
      ptsTo (f + 0xa0#64) .full (leBytes64 (word64OfBytesLE bs2 64)) ∗
      ptsTo (f + 0xa8#64) .full (leBytes64 (word64OfBytesLE bs2 72)) ∗
      ptsTo (f + 0xb0#64) .full (leBytes64 (word64OfBytesLE bs2 80)) ∗
      ptsTo (f + 0xb8#64) .full (leBytes64 (word64OfBytesLE bs2 88)) ∗
      ptsTo (f + 0xc0#64) .full (leBytes64 (word64OfBytesLE bs2 96) ++ leBytes64 (word64OfBytesLE bs2 104)) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 (word64OfBytesLE bs2 112)) ∗
      ptsTo (f + 0xd8#64) .full (leBytes64 (word64OfBytesLE bs2 120)) ∗
      ptsTo (f + 0xe0#64) .full (leBytes64 (word64OfBytesLE bs2 128)) := by
  have hb : f + 96#64 = f + 0x60#64 + BitVec.ofNat 64 0 := by bv_omega
  conv => lhs; rw [hb, show bs2 = bs2.drop 0 by rfl]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 0 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 8 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 16 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 24 4 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 28 4 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 32 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 40 4 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 44 4 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 48 4 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 52 4 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 56 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 64 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 72 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 80 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 88 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 96 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 104 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 112 8 (by omega) (by omega)]
  rw [ptsTo_peel_prefix (f + 0x60#64) bs2 120 8 (by omega) (by omega)]
  rw [ptsTo_drop_eq_take bs2 128 8 (by omega)]
  rw [slice8_eq_leBytes64 bs2 0 (by omega), slice8_eq_leBytes64 bs2 8 (by omega),
      slice8_eq_leBytes64 bs2 16 (by omega), slice4_eq_leBytes32 bs2 24 (by omega),
      slice4_eq_leBytes32 bs2 28 (by omega), slice8_eq_leBytes64 bs2 32 (by omega),
      slice4_eq_leBytes32 bs2 40 (by omega), slice4_eq_leBytes32 bs2 44 (by omega),
      slice4_eq_leBytes32 bs2 48 (by omega), slice4_eq_leBytes32 bs2 52 (by omega),
      slice8_eq_leBytes64 bs2 56 (by omega), slice8_eq_leBytes64 bs2 64 (by omega),
      slice8_eq_leBytes64 bs2 72 (by omega), slice8_eq_leBytes64 bs2 80 (by omega),
      slice8_eq_leBytes64 bs2 88 (by omega), slice8_eq_leBytes64 bs2 96 (by omega),
      slice8_eq_leBytes64 bs2 104 (by omega), slice8_eq_leBytes64 bs2 112 (by omega),
      slice8_eq_leBytes64 bs2 120 (by omega), slice8_eq_leBytes64 bs2 128 (by omega)]
  rw [ptsTo_append (addr := f + 0x58#64) (by simp [leBytes64]), leBytes64_len_st]
  rw [ptsTo_append (addr := f + 0xc0#64) (by simp [leBytes64]), leBytes64_len_st]
  have h58 : f + 88#64 = f + 0x58#64 := rfl
  have h0 : f + 0x60#64 + BitVec.ofNat 64 0 = f + 0x58#64 + 8#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have h8 := bv64_add_ofNat f 0x60#64 8 0x68#64 rfl
  have h16 := bv64_add_ofNat f 0x60#64 16 0x70#64 rfl
  have h24 := bv64_add_ofNat f 0x60#64 24 0x78#64 rfl
  have h28 := bv64_add_ofNat f 0x60#64 28 0x7c#64 rfl
  have h32 := bv64_add_ofNat f 0x60#64 32 0x80#64 rfl
  have h40 := bv64_add_ofNat f 0x60#64 40 0x88#64 rfl
  have h44 := bv64_add_ofNat f 0x60#64 44 0x8c#64 rfl
  have h48 := bv64_add_ofNat f 0x60#64 48 0x90#64 rfl
  have h52 := bv64_add_ofNat f 0x60#64 52 0x94#64 rfl
  have h56 := bv64_add_ofNat f 0x60#64 56 0x98#64 rfl
  have h64 := bv64_add_ofNat f 0x60#64 64 0xa0#64 rfl
  have h72 := bv64_add_ofNat f 0x60#64 72 0xa8#64 rfl
  have h80 := bv64_add_ofNat f 0x60#64 80 0xb0#64 rfl
  have h88 := bv64_add_ofNat f 0x60#64 88 0xb8#64 rfl
  have h96 := bv64_add_ofNat f 0x60#64 96 0xc0#64 rfl
  have h104 : f + 0x60#64 + BitVec.ofNat 64 104 = f + 0xc0#64 + 8#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have h112 := bv64_add_ofNat f 0x60#64 112 0xd0#64 rfl
  have h120 := bv64_add_ofNat f 0x60#64 120 0xd8#64 rfl
  have h128 := bv64_add_ofNat f 0x60#64 128 0xe0#64 rfl
  rw [h58, h0, h8, h16, h24, h28, h32, h40, h44, h48, h52, h56, h64, h72, h80, h88,
      h96, h104, h112, h120, h128]
  simp only [sepConj_assoc]
  exact Entails.rfl

private theorem ptsTo_strtox_to_file (f s : BitVec 64) (bs0 bs1 bs2 : List (BitVec 8))
    (h0 : bs0.length = 8) (h1 : bs1.length = 64) (h2 : bs2.length = 136) :
    ptsTo f .full bs0 ∗
    ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
    ptsTo (f + 24#64) .full bs1 ∗
    ptsTo (f + 88#64) .full (leBytes64 s) ∗
    ptsTo (f + 96#64) .full bs2 ⊢
      muslFilePtsTo f .full (mkStrtoxFileState s bs0 bs1 bs2) := by
  unfold muslFilePtsTo mkStrtoxFileState
  dsimp only
  refine Entails.trans
    (sepConj_mono (ptsTo_bs0_to_fields f bs0 h0)
      (sepConj_mono Entails.rfl
        (sepConj_mono (ptsTo_bs1_to_fields f bs1 h1)
          (ptsTo_bs2_to_fields f s bs2 h2)))) ?_
  have h8 : f + 8#64 = f + 0x08#64 := by bv_omega
  rw [h8]
  simp only [sepConj_assoc]
  exact Entails.rfl

/-- All fields of `muslFilePtsTo f .full st` except `rpos` (`+0x08`), `shend` (`+0xb8`),
    and `shlim` (`+0xc0`). Independent of `st.rpos`, `st.shend`, and `st.shlim`. -/
private def muslFileRest (f : BitVec 64) (st : MuslFileState) : SepProp :=
  ptsTo f .full (leBytes32 st.flags) ∗
  ptsTo (f + 0x04#64) .full (leBytes32 st.pad0) ∗
  ptsTo (f + 0x10#64) .full (leBytes64 st.rend) ∗
  ptsTo (f + 0x18#64) .full (leBytes64 st.closeFn) ∗
  ptsTo (f + 0x20#64) .full (leBytes64 st.wend ++ leBytes64 st.wpos) ∗
  ptsTo (f + 0x30#64) .full (leBytes64 st.mustbezero1) ∗
  ptsTo (f + 0x38#64) .full (leBytes64 st.wbase) ∗
  ptsTo (f + 0x40#64) .full (leBytes64 st.readFn) ∗
  ptsTo (f + 0x48#64) .full (leBytes64 st.writeFn) ∗
  ptsTo (f + 0x50#64) .full (leBytes64 st.seekFn) ∗
  ptsTo (f + 0x58#64) .full (leBytes64 st.buf ++ leBytes64 st.bufSize) ∗
  ptsTo (f + 0x68#64) .full (leBytes64 st.prev) ∗
  ptsTo (f + 0x70#64) .full (leBytes64 st.next) ∗
  ptsTo (f + 0x78#64) .full (leBytes32 st.fd) ∗
  ptsTo (f + 0x7c#64) .full (leBytes32 st.pipePid) ∗
  ptsTo (f + 0x80#64) .full (leBytes64 st.lockcount) ∗
  ptsTo (f + 0x88#64) .full (leBytes32 st.mode) ∗
  ptsTo (f + 0x8c#64) .full (leBytes32 st.lock) ∗
  ptsTo (f + 0x90#64) .full (leBytes32 st.lbf) ∗
  ptsTo (f + 0x94#64) .full (leBytes32 st.pad1) ∗
  ptsTo (f + 0x98#64) .full (leBytes64 st.cookie) ∗
  ptsTo (f + 0xa0#64) .full (leBytes64 st.off) ∗
  ptsTo (f + 0xa8#64) .full (leBytes64 st.getlnBuf) ∗
  ptsTo (f + 0xb0#64) .full (leBytes64 st.mustbezero2) ∗
  ptsTo (f + 0xc8#64) .full (leBytes64 st.shcnt) ∗
  ptsTo (f + 0xd0#64) .full (leBytes64 st.prevLocked) ∗
  ptsTo (f + 0xd8#64) .full (leBytes64 st.nextLocked) ∗
  ptsTo (f + 0xe0#64) .full (leBytes64 st.locale)

private theorem muslFilePtsTo_split_sh (f : BitVec 64) (st : MuslFileState) :
    muslFilePtsTo f .full st =
      (ptsTo (f + 0x08#64) .full (leBytes64 st.rpos) ∗
       ptsTo (f + 0xb8#64) .full (leBytes64 st.shend) ∗
       ptsTo (f + 0xc0#64) .full (leBytes64 st.shlim) ∗
       muslFileRest f st) := by
  unfold muslFilePtsTo muslFileRest
  rw [ptsTo_append (addr := f + 0x08#64) (by simp [leBytes64]), leBytes64_len_st]
  rw [ptsTo_append (addr := f + 0xc0#64) (by simp [leBytes64]), leBytes64_len_st]
  have h10 : f + 0x08#64 + 8#64 = f + 0x10#64 := by bv_omega
  have hc8 : f + 0xc0#64 + 8#64 = f + 0xc8#64 := by bv_omega
  rw [h10, hc8]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem muslFileRest_with_rpos (f : BitVec 64) (st : MuslFileState) (r : BitVec 64) :
    muslFileRest f { st with rpos := r } = muslFileRest f st := rfl

private theorem bupd_merge_uninit {a1 a2 : BitVec 64} {n1 n2 : Nat}
    {P1 P2 : SepProp} (h1 : P1 ⊢ |==> ptsToUninit a1 n1) (h2 : P2 ⊢ |==> ptsToUninit a2 n2)
    (haddr : a2 = a1 + BitVec.ofNat 64 n1) (hsum : n1 + n2 ≤ 2 ^ 64) :
    P1 ∗ P2 ⊢ |==> ptsToUninit a1 (n1 + n2) := by
  subst haddr
  refine Entails.trans (bupd_sep_pair h1 h2) ?_
  exact bupd_mono (Entails.of_eq (ptsToUninit_add hsum).symm)

private theorem bupd_ptsTo_u32 (a : BitVec 64) (v : BitVec 32) :
    ptsTo a .full (leBytes32 v) ⊢ |==> ptsToUninit a 4 :=
  stackFrame_ptsTo_to_uninit_len (leBytes32_len_st v)

private theorem bupd_ptsTo_u64 (a : BitVec 64) (v : BitVec 64) :
    ptsTo a .full (leBytes64 v) ⊢ |==> ptsToUninit a 8 :=
  stackFrame_ptsTo_to_uninit_len (leBytes64_len_st v)

private theorem bupd_ptsTo_u128_pair (a : BitVec 64) (v1 v2 : BitVec 64) :
    ptsTo a .full (leBytes64 v1 ++ leBytes64 v2) ⊢ |==> ptsToUninit a 16 :=
  stackFrame_ptsTo_to_uninit_len (by simp [leBytes64])

private theorem muslFilePtsTo_to_strtox_out (f : BitVec 64) (st : MuslFileState) :
    muslFilePtsTo f .full st ⊢ |==> (
      ptsToUninit f 8 ∗
      ptsTo (f + 8#64) .full (leBytes64 st.rpos) ∗
      ptsToUninit (f + 16#64) 72 ∗
      ptsTo (f + 88#64) .full (leBytes64 st.buf) ∗
      ptsToUninit (f + 96#64) 104 ∗
      ptsTo (f + 200#64) .full (leBytes64 st.shcnt) ∗
      ptsToUninit (f + 208#64) 24) := by
  unfold muslFilePtsTo
  rw [ptsTo_append (addr := f + 0x08#64) (by simp [leBytes64]), leBytes64_len_st]
  rw [ptsTo_append (addr := f + 0x58#64) (by simp [leBytes64]), leBytes64_len_st]
  rw [ptsTo_append (addr := f + 0xc0#64) (by simp [leBytes64]), leBytes64_len_st]
  have h10 : f + 0x08#64 + 8#64 = f + 0x10#64 := by bv_omega
  have h60 : f + 0x58#64 + 8#64 = f + 0x60#64 := by bv_omega
  have hc8 : f + 0xc0#64 + 8#64 = f + 0xc8#64 := by bv_omega
  rw [h10, h60, hc8]
  -- Segment 0: f .. f + 8 (8 bytes)
  have hSeg0 :
      ptsTo f .full (leBytes32 st.flags) ∗ ptsTo (f + 0x04#64) .full (leBytes32 st.pad0) ⊢
        |==> ptsToUninit f 8 :=
    bupd_merge_uninit (bupd_ptsTo_u32 f st.flags) (bupd_ptsTo_u32 (f + 0x04#64) st.pad0)
      (by bv_omega) (by omega)
  -- Segment 1: f + 16 .. f + 88 (72 bytes)
  have hSeg1a :
      ptsTo (f + 0x10#64) .full (leBytes64 st.rend) ∗
      ptsTo (f + 0x18#64) .full (leBytes64 st.closeFn) ∗
      ptsTo (f + 0x20#64) .full (leBytes64 st.wend ++ leBytes64 st.wpos) ∗
      ptsTo (f + 0x30#64) .full (leBytes64 st.mustbezero1) ⊢ |==> ptsToUninit (f + 16#64) 40 := by
    have h1 := bupd_merge_uninit (bupd_ptsTo_u64 (f + 0x10#64) st.rend)
      (bupd_ptsTo_u64 (f + 0x18#64) st.closeFn) (by bv_omega) (by omega)
    have h2 := bupd_merge_uninit h1 (bupd_ptsTo_u128_pair (f + 0x20#64) st.wend st.wpos)
      (by bv_omega) (by omega)
    have h3 := bupd_merge_uninit h2 (bupd_ptsTo_u64 (f + 0x30#64) st.mustbezero1)
      (by bv_omega) (by omega)
    exact Entails.trans (by sep_perm) h3
  have hSeg1b :
      ptsTo (f + 0x38#64) .full (leBytes64 st.wbase) ∗
      ptsTo (f + 0x40#64) .full (leBytes64 st.readFn) ∗
      ptsTo (f + 0x48#64) .full (leBytes64 st.writeFn) ∗
      ptsTo (f + 0x50#64) .full (leBytes64 st.seekFn) ⊢ |==> ptsToUninit (f + 56#64) 32 := by
    have h1 := bupd_merge_uninit (bupd_ptsTo_u64 (f + 0x38#64) st.wbase)
      (bupd_ptsTo_u64 (f + 0x40#64) st.readFn) (by bv_omega) (by omega)
    have h2 := bupd_merge_uninit h1 (bupd_ptsTo_u64 (f + 0x48#64) st.writeFn)
      (by bv_omega) (by omega)
    have h3 := bupd_merge_uninit h2 (bupd_ptsTo_u64 (f + 0x50#64) st.seekFn)
      (by bv_omega) (by omega)
    exact Entails.trans (by sep_perm) h3
  have hSeg1 := bupd_merge_uninit hSeg1a hSeg1b (by bv_omega) (by omega)
  -- Segment 2: f + 96 .. f + 200 (104 bytes)
  have hSeg2a :
      ptsTo (f + 0x60#64) .full (leBytes64 st.bufSize) ∗
      ptsTo (f + 0x68#64) .full (leBytes64 st.prev) ∗
      ptsTo (f + 0x70#64) .full (leBytes64 st.next) ∗
      ptsTo (f + 0x78#64) .full (leBytes32 st.fd) ∗
      ptsTo (f + 0x7c#64) .full (leBytes32 st.pipePid) ⊢ |==> ptsToUninit (f + 96#64) 32 := by
    have h1 := bupd_merge_uninit (bupd_ptsTo_u64 (f + 0x60#64) st.bufSize)
      (bupd_ptsTo_u64 (f + 0x68#64) st.prev) (by bv_omega) (by omega)
    have h2 := bupd_merge_uninit h1 (bupd_ptsTo_u64 (f + 0x70#64) st.next)
      (by bv_omega) (by omega)
    have h3 := bupd_merge_uninit h2 (bupd_ptsTo_u32 (f + 0x78#64) st.fd)
      (by bv_omega) (by omega)
    have h4 := bupd_merge_uninit h3 (bupd_ptsTo_u32 (f + 0x7c#64) st.pipePid)
      (by bv_omega) (by omega)
    exact Entails.trans (by sep_perm) h4
  have hSeg2b :
      ptsTo (f + 0x80#64) .full (leBytes64 st.lockcount) ∗
      ptsTo (f + 0x88#64) .full (leBytes32 st.mode) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 st.lock) ∗
      ptsTo (f + 0x90#64) .full (leBytes32 st.lbf) ∗
      ptsTo (f + 0x94#64) .full (leBytes32 st.pad1) ⊢ |==> ptsToUninit (f + 128#64) 24 := by
    have h1 := bupd_merge_uninit (bupd_ptsTo_u64 (f + 0x80#64) st.lockcount)
      (bupd_ptsTo_u32 (f + 0x88#64) st.mode) (by bv_omega) (by omega)
    have h2 := bupd_merge_uninit h1 (bupd_ptsTo_u32 (f + 0x8c#64) st.lock)
      (by bv_omega) (by omega)
    have h3 := bupd_merge_uninit h2 (bupd_ptsTo_u32 (f + 0x90#64) st.lbf)
      (by bv_omega) (by omega)
    have h4 := bupd_merge_uninit h3 (bupd_ptsTo_u32 (f + 0x94#64) st.pad1)
      (by bv_omega) (by omega)
    exact Entails.trans (by sep_perm) h4
  have hSeg2c :
      ptsTo (f + 0x98#64) .full (leBytes64 st.cookie) ∗
      ptsTo (f + 0xa0#64) .full (leBytes64 st.off) ∗
      ptsTo (f + 0xa8#64) .full (leBytes64 st.getlnBuf) ∗
      ptsTo (f + 0xb0#64) .full (leBytes64 st.mustbezero2) ∗
      ptsTo (f + 0xb8#64) .full (leBytes64 st.shend) ∗
      ptsTo (f + 0xc0#64) .full (leBytes64 st.shlim) ⊢ |==> ptsToUninit (f + 152#64) 48 := by
    have h1 := bupd_merge_uninit (bupd_ptsTo_u64 (f + 0x98#64) st.cookie)
      (bupd_ptsTo_u64 (f + 0xa0#64) st.off) (by bv_omega) (by omega)
    have h2 := bupd_merge_uninit h1 (bupd_ptsTo_u64 (f + 0xa8#64) st.getlnBuf)
      (by bv_omega) (by omega)
    have h3 := bupd_merge_uninit h2 (bupd_ptsTo_u64 (f + 0xb0#64) st.mustbezero2)
      (by bv_omega) (by omega)
    have h4 := bupd_merge_uninit h3 (bupd_ptsTo_u64 (f + 0xb8#64) st.shend)
      (by bv_omega) (by omega)
    have h5 := bupd_merge_uninit h4 (bupd_ptsTo_u64 (f + 0xc0#64) st.shlim)
      (by bv_omega) (by omega)
    exact Entails.trans (by sep_perm) h5
  have hSeg2ab := bupd_merge_uninit hSeg2a hSeg2b (by bv_omega) (by omega)
  have hSeg2 := bupd_merge_uninit hSeg2ab hSeg2c (by bv_omega) (by omega)
  -- Segment 3: f + 208 .. f + 232 (24 bytes)
  have hSeg3 :
      ptsTo (f + 0xd0#64) .full (leBytes64 st.prevLocked) ∗
      ptsTo (f + 0xd8#64) .full (leBytes64 st.nextLocked) ∗
      ptsTo (f + 0xe0#64) .full (leBytes64 st.locale) ⊢ |==> ptsToUninit (f + 208#64) 24 := by
    have h1 := bupd_merge_uninit (bupd_ptsTo_u64 (f + 0xd0#64) st.prevLocked)
      (bupd_ptsTo_u64 (f + 0xd8#64) st.nextLocked) (by bv_omega) (by omega)
    have h2 := bupd_merge_uninit h1 (bupd_ptsTo_u64 (f + 0xe0#64) st.locale)
      (by bv_omega) (by omega)
    exact Entails.trans (by sep_perm) h2
  have hSeq :=
    bupd_sep_pair hSeg0
      (bupd_sep_pair (bupd_intro (ptsTo (f + 0x08#64) .full (leBytes64 st.rpos)))
        (bupd_sep_pair hSeg1
          (bupd_sep_pair (bupd_intro (ptsTo (f + 0x58#64) .full (leBytes64 st.buf)))
            (bupd_sep_pair hSeg2
              (bupd_sep_pair (bupd_intro (ptsTo (f + 0xc8#64) .full (leBytes64 st.shcnt))) hSeg3)))))
  have h8 : f + 0x08#64 = f + 8#64 := by bv_omega
  have h88 : f + 0x58#64 = f + 88#64 := by bv_omega
  have h200 : f + 0xc8#64 = f + 200#64 := by bv_omega
  rw [h8, h88, h200] at hSeq ⊢
  simp only [sepConj_assoc] at hSeq ⊢
  exact hSeq

private theorem split_ptsToUninit_288_st (base : BitVec 64) :
    ptsToUninit base 288 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 8 ∗
      ptsToUninit (base + 56#64) 8 ∗ ptsToUninit (base + 64#64) 16 ∗
      ptsToUninit (base + 80#64) 64 ∗ ptsToUninit (base + 144#64) 8 ∗
      ptsToUninit (base + 152#64) 136 := by
  have h1 : ptsToUninit base 288 = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 272) :=
    ptsToUninit_add (addr := base) (m := 16) (n := 272) (by omega)
  have h2 : ptsToUninit (base + 16#64) 272 =
      (ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 256) := by
    have := ptsToUninit_add (addr := base + 16#64) (m := 16) (n := 256) (by omega)
    simpa [bv64_add_ofNat base 16#64 16 32#64 rfl] using this
  have h3 : ptsToUninit (base + 32#64) 256 =
      (ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 240) := by
    have := ptsToUninit_add (addr := base + 32#64) (m := 16) (n := 240) (by omega)
    simpa [bv64_add_ofNat base 32#64 16 48#64 rfl] using this
  have h4 : ptsToUninit (base + 48#64) 240 =
      (ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 232) := by
    have := ptsToUninit_add (addr := base + 48#64) (m := 8) (n := 232) (by omega)
    simpa [bv64_add_ofNat base 48#64 8 56#64 rfl] using this
  have h5 : ptsToUninit (base + 56#64) 232 =
      (ptsToUninit (base + 56#64) 8 ∗ ptsToUninit (base + 64#64) 224) := by
    have := ptsToUninit_add (addr := base + 56#64) (m := 8) (n := 224) (by omega)
    simpa [bv64_add_ofNat base 56#64 8 64#64 rfl] using this
  have h6 : ptsToUninit (base + 64#64) 224 =
      (ptsToUninit (base + 64#64) 16 ∗ ptsToUninit (base + 80#64) 208) := by
    have := ptsToUninit_add (addr := base + 64#64) (m := 16) (n := 208) (by omega)
    simpa [bv64_add_ofNat base 64#64 16 80#64 rfl] using this
  have h7 : ptsToUninit (base + 80#64) 208 =
      (ptsToUninit (base + 80#64) 64 ∗ ptsToUninit (base + 144#64) 144) := by
    have := ptsToUninit_add (addr := base + 80#64) (m := 64) (n := 144) (by omega)
    simpa [bv64_add_ofNat base 80#64 64 144#64 rfl] using this
  have h8 : ptsToUninit (base + 144#64) 144 =
      (ptsToUninit (base + 144#64) 8 ∗ ptsToUninit (base + 152#64) 136) := by
    have := ptsToUninit_add (addr := base + 144#64) (m := 8) (n := 136) (by omega)
    simpa [bv64_add_ofNat base 144#64 8 152#64 rfl] using this
  rw [h1, h2, h3, h4, h5, h6, h7, h8]; sep_perm

private theorem no_shend_neg1 (s : BitVec 64) (bs : List (BitVec 8))
    (hbd : s.toNat + bs.length < 2 ^ 64) :
    ∀ i < bs.length, s + BitVec.ofNat 64 i ≠ BitVec.ofInt 64 (-1) := by
  intro i hi heq
  have hval := congrArg BitVec.toNat heq
  have hneg : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hneg] at hval
  have hi64 : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-! ## 3. Machine Proofs for `strtox`, `strtold`, `strtod`, `strtof` -/

/-- Concrete machine proof of musl's `strtox(s, endptr, prec)` over `FloatscanIface` + `__shlim`. -/
private theorem strtox_pure_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk : Nat}
    {ctxSh : SepProp} [SepPersistent ctxSh]
    (hVenSh : pl.veneerAt strtoxAtom.id 52 = none)
    (hVenFl : pl.veneerAt strtoxAtom.id 68 = none)
    (hShlim : ∀ f st lim, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh (shlimSpec f st lim))
    (F : FloatscanIface onExit pl ops addStk subStk mulStk
      (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0))
    (s endptr oldEnd tp : BitVec 64) (prec : BitVec 32)
    (dqBuf : Dfrac) (bs : List (BitVec 8)) (oldErrno : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr strtoxAtom.id)
      (CodeAtomLoaded strtoxAtom pl ∗ ctxSh ∗ F.Ctx)
      (strtoxPureSpec ops s endptr oldEnd tp prec dqBuf bs oldErrno addStk subStk mulStk divStk fmodStk) := by
  intro rb0 cap hsp hcap
  dsimp only [strtoxPureSpec, floatscanClosedStk] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧ BitVec.truncate 32 rb0.x2 = prec ∧
      0#8 ∈ bs ∧ s.toNat + bs.length < 2 ^ 64 ∧ bs.length < 2 ^ 62⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hZero, hBd, hLen⟩ => ?_)
  have hcap288 : 288 ≤ cap := by omega
  sym_stack_alloc 288
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 288#64) 16 ∗ ptsToUninit (rb0.sp - 288#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 288#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 288#64 + 48#64) 8 ∗
            ptsToUninit (rb0.sp - 288#64 + 56#64) 8 ∗ ptsToUninit (rb0.sp - 288#64 + 64#64) 16 ∗
            ptsToUninit (rb0.sp - 288#64 + 80#64) 64 ∗ ptsToUninit (rb0.sp - 288#64 + 144#64) 8 ∗
            ptsToUninit (rb0.sp - 288#64 + 152#64) 136) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_288_st (rb0.sp - 288#64)) Entails.rfl)) ?_
  sym_steps
  let f : BitVec 64 := rb0.sp - 288#64 + 56#64
  have ha8 : f + 8#64 = rb0.sp - 288#64 + 64#64 := by dsimp only [f]; bv_omega
  have ha24 : f + 24#64 = rb0.sp - 288#64 + 80#64 := by dsimp only [f]; bv_omega
  have ha88 : f + 88#64 = rb0.sp - 288#64 + 144#64 := by dsimp only [f]; bv_omega
  have ha96 : f + 96#64 = rb0.sp - 288#64 + 152#64 := by dsimp only [f]; bv_omega
  have hneg1 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.ofInt 64 (-1) := by decide
  rw [hneg1, hx0]
  -- Materialize the 3 uninitialized FILE regions into a full `MuslFileState`
  refine Reaches.mono_pre (P' := ptsToUninit f 8 ∗ _) (by sep_perm) ?_
  refine Reaches.materialize_uninit f 8 fun bs0 hlen0 => ?_
  refine Reaches.mono_pre (P' := ptsToUninit (f + 24#64) 64 ∗ _)
    (by rw [ha24]; sep_perm) ?_
  refine Reaches.materialize_uninit (f + 24#64) 64 fun bs1 hlen1 => ?_
  refine Reaches.mono_pre (P' := ptsToUninit (f + 96#64) 136 ∗ _)
    (by rw [ha96]; sep_perm) ?_
  refine Reaches.materialize_uninit (f + 96#64) 136 fun bs2 hlen2 => ?_
  let st0 := mkStrtoxFileState s bs0 bs1 bs2
  refine Reaches.mono_pre (P' := muslFilePtsTo f .full st0 ∗ _)
    (Entails.trans (by rw [ha8, ha88]; sep_perm)
      (sepConj_mono (ptsTo_strtox_to_file f s bs0 bs1 bs2 hlen0 hlen1 hlen2) Entails.rfl)) ?_
  -- Call 1: `__shlim(&f, 0)`
  have hSh1 := hShlim f st0 0#64
  sym_call hSh1
  sym_steps
  let st1 := shlimState st0 0#64
  have hSt1Rpos : st1.rpos = s := rfl
  have hSt1Rend : st1.rend = BitVec.ofInt 64 (-1) := rfl
  have hSt1Buf : st1.buf = s := rfl
  have hSt1Shend : st1.shend = BitVec.ofInt 64 (-1) := rfl
  have hSt1Shlim : st1.shlim = 0#64 := rfl
  have hSt1Shcnt : st1.shcnt = 0#64 := by
    change s - s = 0#64; bv_omega
  -- Split `muslFilePtsTo f .full st1` into `rpos`, `shend`, `shlim`, and `PSh = muslFileRest f st1`
  let QSh : SepProp :=
    sepExists fun st2 : MuslFileState =>
      ⌜s + (st2.rpos - st2.buf + st2.shcnt) = s⌝ ∗ muslFilePtsTo f .full st2
  have hShCb : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := 0,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (s + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64) ∗
          muslFileRest f st1,
        post := fun _ _ => QSh } := by
    intro idx rbS capS hspS hcapS
    let stIn : MuslFileState := { st1 with rpos := s + BitVec.ofNat 64 idx }
    have hSplitIn : muslFilePtsTo f .full stIn =
        (ptsTo (f + 0x08#64) .full (leBytes64 (s + BitVec.ofNat 64 idx)) ∗
         ptsTo (f + 0xb8#64) .full (leBytes64 (BitVec.ofInt 64 (-1))) ∗
         ptsTo (f + 0xc0#64) .full (leBytes64 0#64) ∗
         muslFileRest f st1) := by
      rw [muslFilePtsTo_split_sh f stIn, muslFileRest_with_rpos]
      dsimp only [stIn]; rw [hSt1Shend, hSt1Shlim]
    refine Reaches.mono_pre ?_
      (Reaches.mono_post (fun pc' => ?_) (hShlim f stIn 0#64 rbS capS hspS hcapS))
    · dsimp only [shlimSpec]; rw [hSplitIn]; sep_perm
    · dsimp only [shlimSpec, QSh]
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      have hEnd0 : s + ((shlimState stIn 0#64).rpos - (shlimState stIn 0#64).buf +
          (shlimState stIn 0#64).shcnt) = s := by
        change s + ((s + BitVec.ofNat 64 idx) - s + (s - (s + BitVec.ofNat 64 idx))) = s
        bv_omega
      refine Entails.trans (by sep_perm : _ ⊢ muslFilePtsTo f .full (shlimState stIn 0#64) ∗ _) ?_
      refine Entails.trans (sepConj_mono
        (Entails.trans (pure_sepConj_intro_left hEnd0 Entails.rfl)
          (sepExists_intro (fun st2 : MuslFileState =>
            ⌜s + (st2.rpos - st2.buf + st2.shcnt) = s⌝ ∗ muslFilePtsTo f .full st2)
            (shlimState stIn 0#64))) Entails.rfl) ?_
      sep_perm
  -- Call 2: `__floatscan(&f, prec, 1)`
  have hFl := F.floatscan_ok f s (BitVec.ofInt 64 (-1)) 0#64 tp prec 1#32 dqBuf .full .full bs
    oldErrno (muslFileRest f st1) QSh hShCb
  have hSplit1 : muslFilePtsTo f .full st1 =
      (ptsTo (f + 0x08#64) .full (leBytes64 s) ∗
       ptsTo (f + 0xb8#64) .full (leBytes64 (BitVec.ofInt 64 (-1))) ∗
       ptsTo (f + 0xc0#64) .full (leBytes64 0#64) ∗
       muslFileRest f st1) := by
    have h := muslFilePtsTo_split_sh f st1
    simpa [hSt1Rpos, hSt1Shend, hSt1Shlim] using h
  have hprecEq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2)))) = prec := by
    rw [← hx2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hNoShend := no_shend_neg1 s bs hBd
  have hBdLe : s.toNat + bs.length ≤ 2 ^ 64 := Nat.le_of_lt hBd
  have hShlimMsb : (0#64 : BitVec 64).msb = false := rfl
  have hCapFl : floatscanStk addStk subStk mulStk 0
      (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0) ≤ cap - 288 := by omega
  sep_rw [hSplit1]
  sym_call hFl
  -- Unify the `didResetShlim` branches into a single `stOut : MuslFileState`
  let res := floatscanPure ops bs prec 1#32
  have hUnify :
      (if res.didResetShlim = true then QSh
       else ptsTo (f + 0x08#64) .full (leBytes64 (s + BitVec.ofNat 64 res.consumed)) ∗
         ptsTo (f + 0xb8#64) .full (leBytes64 (BitVec.ofInt 64 (-1))) ∗
         ptsTo (f + 0xc0#64) .full (leBytes64 0#64) ∗
         muslFileRest f st1) ⊢
      sepExists fun stOut : MuslFileState =>
        ⌜s + (stOut.rpos - stOut.buf + stOut.shcnt) = s + BitVec.ofNat 64 (strtoxEndOffset res)⌝ ∗
        muslFilePtsTo f .full stOut := by
    cases hRst : res.didResetShlim
    · simp only [Bool.false_eq_true, ↓reduceIte, strtoxEndOffset, hRst]
      let stOut : MuslFileState := { st1 with rpos := s + BitVec.ofNat 64 res.consumed }
      have hSplitOut : muslFilePtsTo f .full stOut =
          (ptsTo (f + 0x08#64) .full (leBytes64 (s + BitVec.ofNat 64 res.consumed)) ∗
           ptsTo (f + 0xb8#64) .full (leBytes64 (BitVec.ofInt 64 (-1))) ∗
           ptsTo (f + 0xc0#64) .full (leBytes64 0#64) ∗
           muslFileRest f st1) := by
        rw [muslFilePtsTo_split_sh f stOut, muslFileRest_with_rpos]
        dsimp only [stOut]; rw [hSt1Shend, hSt1Shlim]
      have hEnd : s + (stOut.rpos - stOut.buf + stOut.shcnt) = s + BitVec.ofNat 64 res.consumed := by
        dsimp only [stOut]; rw [hSt1Buf, hSt1Shcnt]; bv_omega
      rw [← hSplitOut]
      exact Entails.trans (pure_sepConj_intro_left hEnd Entails.rfl)
        (sepExists_intro (fun st : MuslFileState =>
          ⌜s + (st.rpos - st.buf + st.shcnt) = s + BitVec.ofNat 64 res.consumed⌝ ∗
          muslFilePtsTo f .full st) stOut)
    · simp only [↓reduceIte, strtoxEndOffset, hRst, QSh]
      refine sepExists_mono fun st2 => ?_
      refine pure_sepConj_elim_left fun hEq => ?_
      exact pure_sepConj_intro_left (by rw [hEq]; bv_omega) Entails.rfl
  sep_apply hUnify
  sym_open_inv as ⟨stOut, hEndOut⟩
  -- Convert unused `FILE` bytes to `ptsToUninit`, keeping `rpos`, `buf`, `shcnt` live for `+004c..+0054`
  sym_bupd (muslFilePtsTo_to_strtox_out f stOut)
  have hf8 : f + 8#64 = rb0.sp - 288#64 + 64#64 := by dsimp only [f]; bv_omega
  have hf16 : f + 16#64 = rb0.sp - 288#64 + 72#64 := by dsimp only [f]; bv_omega
  have hf88 : f + 88#64 = rb0.sp - 288#64 + 144#64 := by dsimp only [f]; bv_omega
  have hf96 : f + 96#64 = rb0.sp - 288#64 + 152#64 := by dsimp only [f]; bv_omega
  have hf200 : f + 200#64 = rb0.sp - 288#64 + 256#64 := by dsimp only [f]; bv_omega
  have hf208 : f + 208#64 = rb0.sp - 288#64 + 264#64 := by dsimp only [f]; bv_omega
  rw [hf8, hf16, hf88, hf96, hf200, hf208]
  have hlr : (leBytes64 stOut.rpos).length = 8 := leBytes64_len_st _
  have hlb : (leBytes64 stOut.buf).length = 8 := leBytes64_len_st _
  have hls : (leBytes64 stOut.shcnt).length = 8 := leBytes64_len_st _
  rw [← hx1]
  by_cases he0 : rb0.x1 = 0#64
  · simp only [he0, ne_eq, not_true_eq_false, ↓reduceIte]
    have h1z : (rb0.x1 == 0#64) = true := by rw [he0]; rfl
    sym_steps
    sym_stack_free
    sym_ret
  · simp only [ne_eq, he0, not_false_eq_true, ↓reduceIte]
    have h1ne : (rb0.x1 == 0#64) = false := beq_false_of_ne he0
    have hle : (leBytes64 oldEnd).length = 8 := leBytes64_len_st _
    sym_steps
    rw [hEndOut]
    sym_stack_free
    sym_ret

/-- Concrete machine proof of musl's `strtold(s, endptr)`. -/
private theorem strtold_pure_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk : Nat}
    {ctxSh : SepProp} [SepPersistent ctxSh]
    (hSym : pl.symAddr "strtold" = pl.atomAddr strtoldAtom.id)
    (hVenTold : pl.veneerAt strtoldAtom.id 4 = none)
    (hVenSh : pl.veneerAt strtoxAtom.id 52 = none)
    (hVenFl : pl.veneerAt strtoxAtom.id 68 = none)
    (hShlim : ∀ f st lim, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh (shlimSpec f st lim))
    (F : FloatscanIface onExit pl ops addStk subStk mulStk
      (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0))
    (s endptr oldEnd tp : BitVec 64)
    (dqBuf : Dfrac) (bs : List (BitVec 8)) (oldErrno : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "strtold")
      (CodeAtomLoaded strtoldAtom pl ∗ CodeAtomLoaded strtoxAtom pl ∗ ctxSh ∗ F.Ctx)
      (strtoldPureSpec ops s endptr oldEnd tp dqBuf bs oldErrno addStk subStk mulStk divStk fmodStk) := by
  rw [hSym]
  intro rb0 cap hsp hcap
  dsimp only [strtoldPureSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧
      0#8 ∈ bs ∧ s.toNat + bs.length < 2 ^ 64 ∧ bs.length < 2 ^ 62⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hZero, hBd, hLen⟩ => ?_)
  sym_steps
  have hTox := strtox_pure_ok onExit pl hVenSh hVenFl hShlim F s endptr oldEnd tp 2#32
    dqBuf bs oldErrno
  rw [← strtoxAtom_id_eq] at hTox
  sym_call hTox

/-- Concrete machine proof of musl's `strtod(s, endptr)`. -/
private theorem strtod_pure_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk : Nat}
    {ctxSh : SepProp} [SepPersistent ctxSh]
    (hSym : pl.symAddr "strtod" = pl.atomAddr strtodAtom.id)
    (hVenTox : pl.veneerAt strtodAtom.id 12 = none)
    (hVenTr : pl.veneerAt strtodAtom.id 16 = none)
    (hVenSh : pl.veneerAt strtoxAtom.id 52 = none)
    (hVenFl : pl.veneerAt strtoxAtom.id 68 = none)
    (hTrPl : Trunctfdf2Placement pl)
    (hShlim : ∀ f st lim, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh (shlimSpec f st lim))
    (F : FloatscanIface onExit pl ops addStk subStk mulStk
      (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0))
    (s endptr oldEnd tp : BitVec 64)
    (dqBuf : Dfrac) (bs : List (BitVec 8)) (oldErrno : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "strtod")
      (CodeAtomLoaded strtodAtom pl ∗ CodeAtomLoaded strtoxAtom pl ∗
       trunctfdf2CodeCtx pl ∗ ctxSh ∗ F.Ctx)
      (strtodPureSpec ops s endptr oldEnd tp dqBuf bs oldErrno addStk subStk mulStk divStk fmodStk) := by
  rw [hSym]
  intro rb0 cap hsp hcap
  dsimp only [strtodPureSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧
      0#8 ∈ bs ∧ s.toNat + bs.length < 2 ^ 64 ∧ bs.length < 2 ^ 62⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hZero, hBd, hLen⟩ => ?_)
  have hcap16 : 16 ≤ cap := by omega
  sym_stack_alloc 16
  sym_steps
  have hTox := strtox_pure_ok onExit pl hVenSh hVenFl hShlim F s endptr oldEnd tp 1#32
    dqBuf bs oldErrno
  rw [← strtoxAtom_id_eq] at hTox
  sym_call hTox
  sym_open_inv as ⟨hrv⟩
  have hTr := trunctfdf2_sym_ok onExit pl hTrPl
  have hCapTr : 16 ≤ cap - 16 := by omega
  sym_call hTr
  rw [hrv]
  sym_steps
  sym_stack_free
  sym_ret

/-- Concrete machine proof of musl's `strtof(s, endptr)`. -/
private theorem strtof_pure_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk : Nat}
    {ctxSh : SepProp} [SepPersistent ctxSh]
    (hSym : pl.symAddr "strtof" = pl.atomAddr strtofAtom.id)
    (hVenTox : pl.veneerAt strtofAtom.id 12 = none)
    (hVenTr : pl.veneerAt strtofAtom.id 16 = none)
    (hVenSh : pl.veneerAt strtoxAtom.id 52 = none)
    (hVenFl : pl.veneerAt strtoxAtom.id 68 = none)
    (hTrPl : Trunctfsf2Placement pl)
    (hShlim : ∀ f st lim, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh (shlimSpec f st lim))
    (F : FloatscanIface onExit pl ops addStk subStk mulStk
      (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0))
    (s endptr oldEnd tp : BitVec 64)
    (dqBuf : Dfrac) (bs : List (BitVec 8)) (oldErrno : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "strtof")
      (CodeAtomLoaded strtofAtom pl ∗ CodeAtomLoaded strtoxAtom pl ∗
       trunctfsf2CodeCtx pl ∗ ctxSh ∗ F.Ctx)
      (strtofPureSpec ops s endptr oldEnd tp dqBuf bs oldErrno addStk subStk mulStk divStk fmodStk) := by
  rw [hSym]
  intro rb0 cap hsp hcap
  dsimp only [strtofPureSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧
      0#8 ∈ bs ∧ s.toNat + bs.length < 2 ^ 64 ∧ bs.length < 2 ^ 62⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hZero, hBd, hLen⟩ => ?_)
  have hcap16 : 16 ≤ cap := by omega
  sym_stack_alloc 16
  sym_steps
  have hTox := strtox_pure_ok onExit pl hVenSh hVenFl hShlim F s endptr oldEnd tp 0#32
    dqBuf bs oldErrno
  rw [← strtoxAtom_id_eq] at hTox
  sym_call hTox
  sym_open_inv as ⟨hrv⟩
  have hTr := trunctfsf2_sym_ok onExit pl hTrPl
  have hCapTr : 16 ≤ cap - 16 := by omega
  sym_call hTr
  rw [hrv]
  sym_steps
  sym_stack_free
  sym_ret

/-! ## 4. Closed Existential Bundle Constructors -/

public section

/-- Wire `DecfloatIface` into `Floatscan.mkFloatscanIface` to build a closed `FloatscanIface`. -/
def mkFloatscanIfaceWithDecfloat (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk : Nat}
    (hPl : FloatscanPlacement pl)
    (hex : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (D : DecfloatIface onExit pl ops addStk subStk mulStk divStk fmodStk) :
    FloatscanIface onExit pl ops addStk subStk mulStk
      (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0) :=
  mkFloatscanIface onExit pl hPl
    { hex := hex
      ctxDec := D.Ctx
      hDecfloat := fun {shStk} {ctxSh} _ f rpos shend shlim tp c0 bits emin sign pok
          dqBuf dqShend dqShlim bs cIdx oldErrno PSh QSh hShlim => by
        rw [← decfloatStackNeed_eq_max addStk subStk mulStk divStk fmodStk shStk]
        exact D.decfloat_ok f rpos shend shlim tp c0 bits emin sign pok
          dqBuf dqShend dqShlim bs cIdx oldErrno PSh QSh hShlim }

/-- Build the closed `FloatStrtoIface` bundle (`__floatscan`, `strtold`, `strtod`, `strtof`)
    from `FloatStrtoPlacement`, `FileLeafIface` (`__shlim`), hexfloat callees, and `DecfloatIface`. -/
def mkFloatStrtoIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk : Nat}
    (hPl : FloatStrtoPlacement pl)
    (FL : FileLeafIface onExit pl)
    (hex : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (D : DecfloatIface onExit pl ops addStk subStk mulStk divStk fmodStk) :
    FloatStrtoIface onExit pl ops addStk subStk mulStk divStk fmodStk :=
  let F := mkFloatscanIfaceWithDecfloat onExit pl hPl.1 hex D
  { Ctx := floatStrtoWrapCodeCtx pl ∗ trunctfdf2CodeCtx pl ∗ trunctfsf2CodeCtx pl ∗ FL.Ctx ∗ F.Ctx
    floatscan_ok := fun f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs oldErrno PSh QSh hShlim =>
      AbiCallOk.mono_ctx (by sep_perm)
        (F.floatscan_ok f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs oldErrno PSh QSh hShlim)
    strtold_ok := fun s endptr oldEnd tp dqBuf bs oldErrno =>
      AbiCallOk.mono_ctx (by unfold floatStrtoWrapCodeCtx; sep_perm)
        (strtold_pure_ok onExit pl hPl.2.2.2.2.2.1 hPl.2.2.2.2.2.2.2.2.2.2.2.2
          hPl.2.2.2.2.2.2.1 hPl.2.2.2.2.2.2.2.1 FL.shlim_ok F s endptr oldEnd tp dqBuf bs oldErrno)
    strtod_ok := fun s endptr oldEnd tp dqBuf bs oldErrno =>
      AbiCallOk.mono_ctx (by unfold floatStrtoWrapCodeCtx; sep_perm)
        (strtod_pure_ok onExit pl hPl.2.2.2.1 hPl.2.2.2.2.2.2.2.2.1 hPl.2.2.2.2.2.2.2.2.2.1
          hPl.2.2.2.2.2.2.1 hPl.2.2.2.2.2.2.2.1 hPl.2.1 FL.shlim_ok F s endptr oldEnd tp dqBuf bs oldErrno)
    strtof_ok := fun s endptr oldEnd tp dqBuf bs oldErrno =>
      AbiCallOk.mono_ctx (by unfold floatStrtoWrapCodeCtx; sep_perm)
        (strtof_pure_ok onExit pl hPl.2.2.2.2.1 hPl.2.2.2.2.2.2.2.2.2.2.1 hPl.2.2.2.2.2.2.2.2.2.2.2.1
          hPl.2.2.2.2.2.2.1 hPl.2.2.2.2.2.2.2.1 hPl.2.2.1 FL.shlim_ok F s endptr oldEnd tp dqBuf bs oldErrno) }

end

end VerifiedLibraries.MuslRust
