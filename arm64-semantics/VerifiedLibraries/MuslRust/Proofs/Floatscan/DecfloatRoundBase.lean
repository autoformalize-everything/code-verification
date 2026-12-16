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
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.FloatscanHex
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Cmp
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `decfloat` Shared Epilogue, Tail-Call `scalbnl`, & Rounding Tail (`+085c..+0ac4`)

Provides the shared `decfloat` placement/callee/frame definitions, the epilogue
`decfloat_ret_280_ok`, the `scalbnl` tail-call `decfloat_tail_scalbnl_914_ok`, and the
staged rounding tail proofs (`+08d8`, `+08c8`, `+085c`) consumed by `DecfloatRound.lean`,
`DecfloatShift.lean`, and `Decfloat.lean`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Context, Placement, Callees, & Stack Frame Definitions -/

public section

/-- Persistent code + rodata context for `decfloatAtom` and its 7 rodata atoms. -/
@[expose] def decfloatCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded decfloatAtom pl ∗
  RODataAtomLoaded floatscan_cst16_off0Atom pl ∗
  RODataAtomLoaded floatscan_cst16_off10Atom pl ∗
  RODataAtomLoaded floatscan_cst16_off20Atom pl ∗
  RODataAtomLoaded cst16_off30Atom pl ∗
  RODataAtomLoaded cst16_off40Atom pl ∗
  RODataAtomLoaded cst16_off50Atom pl ∗
  RODataAtomLoaded p10s_4036Atom pl

instance instSepPersistentDecfloatCodeCtx (pl : LinkPlacement) :
    SepPersistent (decfloatCodeCtx pl) := by
  unfold decfloatCodeCtx; infer_instance

/-- Veneer-free call/tail-call placement obligations for `decfloatAtom`. -/
@[expose] def DecfloatPlacement (pl : LinkPlacement) : Prop :=
  pl.veneerAt ⟨"floatscan", 4⟩ 0x1e0 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x1f8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x220 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x260 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x27c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x2a8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x2b4 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x2c4 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x2cc = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x2e8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x2f8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x300 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x31c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x32c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x378 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x384 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x38c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x39c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x3a8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x3b0 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x3bc = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x3c8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x3dc = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x3ec = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x6ac = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x6b4 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x6cc = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x6e0 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x6e8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x700 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x714 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x71c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x734 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x748 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x750 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x758 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x7f0 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x7f4 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x804 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x818 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x81c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x82c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x844 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x850 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x8ac = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x8bc = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x8f0 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x8f8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x93c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x9b4 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x9c4 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x9ec = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0x9f4 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0xa18 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0xa30 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0xa40 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0xa6c = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0xa84 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0xab8 = none ∧
  pl.veneerAt ⟨"floatscan", 4⟩ 0xb28 = none

/-- Upper bound on callee stack usage inside `decfloat` (below its 8368B stack frame). -/
@[expose] def decfloatCalleeStk (addStk subStk mulStk divStk fmodStk shStk : Nat) : Nat :=
  max 64 (max (max addStk subStk) (max (max (48 + mulStk) divStk) (max fmodStk shStk)))

/-- Total stack requirement of `decfloatAtom` (8368B frame + callees). -/
@[expose] def decfloatStackNeed (addStk subStk mulStk divStk fmodStk shStk : Nat) : Nat :=
  0x20b0 + decfloatCalleeStk addStk subStk mulStk divStk fmodStk shStk

/-- Bundled callee contracts for `decfloatAtom`. -/
structure DecfloatCallees (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ops : F128Ops) (addStk subStk mulStk divStk fmodStk : Nat) where
  hex   : FloatscanHexCallees onExit pl ops addStk subStk mulStk
  ctxEx : SepProp
  [isPersEx : SepPersistent ctxEx]
  hDiv  : AbiCallOk onExit (pl.symAddr "__divtf3") ctxEx (f128BinOpSpec ops.divFn divStk)
  hFmod : AbiCallOk onExit (pl.symAddr "fmodl") ctxEx (f128BinOpSpec ops.fmodFn fmodStk)
  hFabs : AbiCallOk onExit (pl.symAddr "fabsl") ctxEx fabslSpec

attribute [instance] DecfloatCallees.isPersEx

/-- Saved callee-saved GPR slots at the bottom of `decfloat`'s 8368B frame (`[sp+0x00..+0x5f]`). -/
@[expose] def DecfloatSavedRegs (sp0 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp0 - 0x20b0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp0 - 0x20a0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp0 - 0x2090#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp0 - 0x2080#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsTo (sp0 - 0x2070#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
  ptsTo (sp0 - 0x2060#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28)

/-- Callee-saved SIMD preservation (`d8..d15`). All callee-saved GPRs are saved on `decfloat`'s stack. -/
@[expose] def CalleeSavedSimd (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem CalleeSavedSimd.refl (rb : MachineRegs) : CalleeSavedSimd rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CalleeSavedSimd.trans_cs {rb0 rb1 rb1' rb2 : MachineRegs}
    (h1 : CalleeSavedSimd rb0 rb1) (h2 : CalleeSavedPreserved rb1' rb2)
    (heq : CalleeSavedSimd rb1 rb1' := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    CalleeSavedSimd rb0 rb2 :=
  ⟨h2.d8_eq.trans (heq.1.trans h1.1),
   h2.d9_eq.trans (heq.2.1.trans h1.2.1),
   h2.d10_eq.trans (heq.2.2.1.trans h1.2.2.1),
   h2.d11_eq.trans (heq.2.2.2.1.trans h1.2.2.2.1),
   h2.d12_eq.trans (heq.2.2.2.2.1.trans h1.2.2.2.2.1),
   h2.d13_eq.trans (heq.2.2.2.2.2.1.trans h1.2.2.2.2.2.1),
   h2.d14_eq.trans (heq.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1),
   h2.d15_eq.trans (heq.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2)⟩

/-- Persistent code atom for `decfloatAtom` (opaque wrapper keeping `MuslRustAtoms` private). -/
@[expose] def decfloatCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded decfloatAtom pl

instance instSepPersistentDecfloatCode (pl : LinkPlacement) :
    SepPersistent (decfloatCode pl) := by
  unfold decfloatCode; infer_instance

/-- Materialized rodata points-to for `decfloatRound` (`1e9`, `1.0`, `2^113`, `0.5`). -/
@[expose] def decfloatRoundRodata (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗
  ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
  ptsTo (pl.atomAddr cst16_off40Atom.id) .discarded (leBytes128 f128Two113) ∗
  ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half)

instance instSepPersistentDecfloatRoundRodata (pl : LinkPlacement) :
    SepPersistent (decfloatRoundRodata pl) := by
  unfold decfloatRoundRodata; infer_instance

/-- Materialize `decfloatCode pl ∗ decfloatRoundRodata pl` from `decfloatCodeCtx pl`. -/
theorem decfloatCodeCtx_to_roundRodata (pl : LinkPlacement) :
    decfloatCodeCtx pl ⊢ decfloatCode pl ∗ decfloatRoundRodata pl := by
  have h20 : floatscan_cst16_off20Atom.relocs = [] ∧ floatscan_cst16_off20Atom.bytes = leBytes128 f128OneE9 := by decide +kernel
  have h30 : cst16_off30Atom.relocs = [] ∧ cst16_off30Atom.bytes = leBytes128 f128One := by decide +kernel
  have h40 : cst16_off40Atom.relocs = [] ∧ cst16_off40Atom.bytes = leBytes128 f128Two113 := by decide +kernel
  have h50 : cst16_off50Atom.relocs = [] ∧ cst16_off50Atom.bytes = leBytes128 f128Half := by decide +kernel
  unfold decfloatCodeCtx decfloatCode decfloatRoundRodata
  refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
    (CodeAtomLoaded decfloatAtom pl ∗ RODataAtomLoaded floatscan_cst16_off20Atom pl ∗
     RODataAtomLoaded cst16_off30Atom pl ∗ RODataAtomLoaded cst16_off40Atom pl ∗
     RODataAtomLoaded cst16_off50Atom pl) ∗
    (RODataAtomLoaded floatscan_cst16_off0Atom pl ∗ RODataAtomLoaded floatscan_cst16_off10Atom pl ∗
     RODataAtomLoaded p10s_4036Atom pl)) (sepConj_elim_left _ _)) ?_
  refine sepConj_mono (Entails.refl _)
    (sepConj_mono (by rw [← h20.2]; exact roDataAtomLoaded_noRelocs h20.1 rfl)
      (sepConj_mono (by rw [← h30.2]; exact roDataAtomLoaded_noRelocs h30.1 rfl)
        (sepConj_mono (by rw [← h40.2]; exact roDataAtomLoaded_noRelocs h40.1 rfl)
          (by rw [← h50.2]; exact roDataAtomLoaded_noRelocs h50.1 rfl))))

/-! ## 2. Staged Pure Helpers Mirroring `decfloatRound` (Preventing `zeta` Blowup) -/

/-- Pure stage for `+08d8..+0ac4`: `yRounded`, `emax`, `ERANGE`, and `scalbnl`. -/
@[expose] def dfRoundStage8d8 (ops : F128Ops) (yPre frac2 roundTerm : BitVec 128)
    (bits emin e2 bits' bitsSub : BitVec 32) (tiny0 : Bool) :
    BitVec 128 × Option (BitVec 32) :=
  let yRounded := ops.subFn (ops.addFn yPre frac2) roundTerm
  let emax : BitVec 32 := (0#32 - emin) - bits
  let e2Abs : BitVec 32 := (e2 + 113#32) &&& 0x7fffffff#32
  if e2Abs.toInt < (emax - 1#32).toInt then
    (scalbnlModel ops.mulFn yRounded e2, none)
  else
    let (yFinal, e2Final, tiny1) :=
      if (f128CmpGe (f128Abs yRounded) f128Two113).msb then
        (yRounded, e2, tiny0)
      else
        (ops.mulFn yRounded f128Half, e2 + 1#32, if bitsSub = bits' then false else tiny0)
    let isErr : Bool :=
      if (emax + 3#32).toInt ≤ (e2Final + 112#32).toInt then true
      else tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)
    (scalbnlModel ops.mulFn yFinal e2Final, if isErr then some 34#32 else none)

/-- Pure stage for `+08c8..+08d4`: `fmodl(frac1, 1.0) == 0` adjustment -> `dfRoundStage8d8`. -/
@[expose] def dfRoundStage8c8 (ops : F128Ops) (yPre frac1 roundTerm : BitVec 128)
    (bits emin e2 bits' bitsSub : BitVec 32) (tiny0 : Bool) :
    BitVec 128 × Option (BitVec 32) :=
  let frac2 :=
    if 1 < (113#32 - bits').toInt then
      if f128CmpLe (ops.fmodFn frac1 f128One) 0#128 = 0#32 then ops.addFn frac1 f128One else frac1
    else frac1
  dfRoundStage8d8 ops yPre frac2 roundTerm bits emin e2 bits' bitsSub tiny0

/-- Pure stage for `+085c..+08c4`: sticky rounding from `arrF[(a+4)%2048]` -> `dfRoundStage8c8`/`8d8`. -/
@[expose] def dfRoundStage85c (ops : F128Ops) (arrF : List (BitVec 32)) (a zF : Nat)
    (yPre frac0 roundTerm : BitVec 128)
    (bits emin sign e2 bits' bitsSub : BitVec 32) (tiny0 : Bool) :
    BitVec 128 × Option (BitVec 32) :=
  let i4 := (a + 4) % 2048
  if i4 = zF then
    dfRoundStage8d8 ops yPre frac0 roundTerm bits emin e2 bits' bitsSub tiny0
  else
    let w4 := (ringGet arrF i4).toNat
    let frac1 :=
      if w4 ≤ 499999999 then
        if w4 = 0 ∧ (a + 5) % 2048 = zF then frac0
        else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
      else if w4 = 500000000 then
        let rhs := if (a + 5) % 2048 = zF then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
        ops.addFn frac0 (f128SignMulF64 sign rhs)
      else
        ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
    dfRoundStage8c8 ops yPre frac1 roundTerm bits emin e2 bits' bitsSub tiny0

/-- Pure stage for `+07d0..+0858`: `bits' ≤ 112` bias/fmod calculation -> `dfRoundStage85c`. -/
@[expose] def dfRoundStage7d0 (ops : F128Ops) (arr3 : List (BitVec 32)) (a z3 : Nat)
    (yInit : BitVec 128) (bits emin sign e2 bits' : BitVec 32) (tiny0 : Bool) :
    BitVec 128 × Option (BitVec 32) :=
  let bitsSub : BitVec 32 := (e2 + 113#32) - emin
  if 112 < bits'.toInt then
    dfRoundStage85c ops arr3 a z3 yInit 0#128 0#128 bits emin sign e2 bits' bitsSub tiny0
  else
    let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (225#32 - bits'))
    let rt := f128Copysign r1 yInit
    let modArg := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits'))
    let rem := ops.fmodFn yInit modArg
    let yPlus := ops.addFn rt (ops.subFn yInit rem)
    dfRoundStage85c ops arr3 a z3 yPlus rem rt bits emin sign e2 bits' bitsSub tiny0

/-- Pure stage for `+0760..+07cc`: `bits'` / `tiny0` dispatch -> `dfRoundStage7d0`. -/
@[expose] def dfRoundStage760 (ops : F128Ops) (arr3 : List (BitVec 32)) (a z3 : Nat)
    (yInit : BitVec 128) (bits emin sign e2 : BitVec 32) :
    BitVec 128 × Option (BitVec 32) :=
  let bitsSub : BitVec 32 := (e2 + 113#32) - emin
  if bits.toInt ≤ bitsSub.toInt then
    dfRoundStage7d0 ops arr3 a z3 yInit bits emin sign e2 bits false
  else if bitsSub.msb then
    dfRoundStage7d0 ops arr3 a z3 yInit bits emin sign e2 0#32 true
  else
    dfRoundStage7d0 ops arr3 a z3 yInit bits emin sign e2 bitsSub true

/-- Continuation-factored 4-limb prefix matching `decfloatRound` verbatim after `(arr0, z0) = (arr, z)`. -/
private def decfloatRoundWith (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (sign : BitVec 32) (k : List (BitVec 32) → Nat → BitVec 128 → BitVec 128 × Option (BitVec 32)) :
    BitVec 128 × Option (BitVec 32) :=
  let y0 := ops.addFn (f128OfUInt32 (ringGet arr a)) 0#128
  let i1 := (a + 1) % 2048
  let (arr1, z1) := if i1 = z then (ringSet arr z 0#32, (z + 1) % 2048) else (arr, z)
  let y1 := ops.addFn (f128OfUInt32 (ringGet arr1 i1)) (ops.mulFn y0 f128OneE9)
  let i2 := (a + 2) % 2048
  let (arr2, z2) := if i2 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
  let y2 := ops.addFn (f128OfUInt32 (ringGet arr2 i2)) (ops.mulFn y1 f128OneE9)
  let i3 := (a + 3) % 2048
  let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
  let y3 := ops.addFn (f128OfUInt32 (ringGet arr3 i3)) (ops.mulFn y2 f128OneE9)
  let signF := f128OfInt32 sign
  let yInit := ops.mulFn y3 signF
  k arr3 z3 yInit

/-- Exact identity bridging `decfloatRound` to `dfRoundStage760` after the 4-limb buildup. -/
theorem decfloatRound_eq_stage760 (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 : BitVec 32) (ha : a < 2048) (hz : z < 2048) (hne : a ≠ z) :
    let y0 := ops.addFn (f128OfUInt32 (ringGet arr a)) 0#128
    let i1 := (a + 1) % 2048
    let (arr1, z1) := if i1 = z then (ringSet arr z 0#32, (z + 1) % 2048) else (arr, z)
    let y1 := ops.addFn (f128OfUInt32 (ringGet arr1 i1)) (ops.mulFn y0 f128OneE9)
    let i2 := (a + 2) % 2048
    let (arr2, z2) := if i2 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
    let y2 := ops.addFn (f128OfUInt32 (ringGet arr2 i2)) (ops.mulFn y1 f128OneE9)
    let i3 := (a + 3) % 2048
    let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
    let y3 := ops.addFn (f128OfUInt32 (ringGet arr3 i3)) (ops.mulFn y2 f128OneE9)
    let yInit := ops.mulFn y3 (f128OfInt32 sign)
    decfloatRound ops arr a z bits emin sign e2 =
      dfRoundStage760 ops arr3 a z3 yInit bits emin sign e2 := by
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
  have hCore : ∀ (arr3 : List (BitVec 32)) (z3 : Nat) (yPre frac0 roundTerm : BitVec 128)
      (bits' : BitVec 32) (tiny0 : Bool),
      (let i4 := (a + 4) % 2048
       let frac1 :=
         if i4 = z3 then frac0
         else
           let w4 := (ringGet arr3 i4).toNat
           if w4 ≤ 499999999 then
             if w4 = 0 ∧ (a + 5) % 2048 = z3 then frac0
             else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
           else if w4 = 500000000 then
             let rhs := if (a + 5) % 2048 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
             ops.addFn frac0 (f128SignMulF64 sign rhs)
           else
             ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
       let frac2 :=
         if i4 ≠ z3 ∧ 1 < (113#32 - bits').toInt then
           if f128CmpLe (ops.fmodFn frac1 f128One) 0#128 = 0#32 then ops.addFn frac1 f128One else frac1
         else frac1
       dfRoundStage8d8 ops yPre frac2 roundTerm bits emin e2 bits' ((e2 + 113#32) - emin) tiny0) =
      dfRoundStage85c ops arr3 a z3 yPre frac0 roundTerm bits emin sign e2 bits' ((e2 + 113#32) - emin) tiny0 := by
    intro arr3 z3 yPre frac0 roundTerm bits' tiny0
    unfold dfRoundStage85c dfRoundStage8c8
    by_cases h4 : (a + 4) % 2048 = z3
    · simp only [h4, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
    · simp only [h4, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
  have h760 : ∀ (arr3 : List (BitVec 32)) (z3 : Nat) (yI : BitVec 128),
      (let (bits', tiny0) :=
         if bits.toInt ≤ ((e2 + 113#32) - emin).toInt then (bits, false)
         else if ((e2 + 113#32) - emin).msb then (0#32, true)
         else ((e2 + 113#32) - emin, true)
       let (yPre, frac0, roundTerm) :=
         if 112 < bits'.toInt then (yI, 0#128, 0#128)
         else
           let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (225#32 - bits'))
           let rt := f128Copysign r1 yI
           let modArg := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits'))
           let rem := ops.fmodFn yI modArg
           (ops.addFn rt (ops.subFn yI rem), rem, rt)
       dfRoundStage85c ops arr3 a z3 yPre frac0 roundTerm bits emin sign e2 bits' ((e2 + 113#32) - emin) tiny0) =
      dfRoundStage760 ops arr3 a z3 yI bits emin sign e2 := by
    intro arr3 z3 yI
    unfold dfRoundStage760 dfRoundStage7d0
    by_cases h1 : bits.toInt ≤ ((e2 + 113#32) - emin).toInt
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 112 < bits.toInt <;> simp only [h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      cases hb : ((e2 + 113#32) - emin).msb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : 112 < ((e2 + 113#32) - emin).toInt <;> simp only [h3, ↓reduceIte]
      · simp only [↓reduceIte]
        by_cases h3 : 112 < (0#32 : BitVec 32).toInt <;> simp only [h3, ↓reduceIte]
  have hStage8d8 : ∀ (yPre frac2 roundTerm : BitVec 128) (bits' : BitVec 32) (tiny0 : Bool),
      (let yRounded := ops.subFn (ops.addFn yPre frac2) roundTerm
       let emax : BitVec 32 := (0#32 - emin) - bits
       let e2Abs : BitVec 32 := (e2 + 113#32) &&& 0x7fffffff#32
       if e2Abs.toInt < (emax - 1#32).toInt then
         (scalbnlModel ops.mulFn yRounded e2, none)
       else
         let (yFinal, e2Final, tiny1) :=
           if (f128CmpGe (f128Abs yRounded) f128Two113).msb then
             (yRounded, e2, tiny0)
           else
             (ops.mulFn yRounded f128Half, e2 + 1#32, if (e2 + 113#32) - emin = bits' then false else tiny0)
         let isErr : Bool :=
           if (emax + 3#32).toInt ≤ (e2Final + 112#32).toInt then true
           else tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)
         (scalbnlModel ops.mulFn yFinal e2Final, if isErr then some 34#32 else none)) =
      dfRoundStage8d8 ops yPre frac2 roundTerm bits emin e2 bits' ((e2 + 113#32) - emin) tiny0 :=
    fun _ _ _ _ _ => rfl
  have hTail : ∀ (arr3 : List (BitVec 32)) (z3 : Nat) (yI : BitVec 128),
      (let e2Plus113 : BitVec 32 := e2 + 113#32
       let bitsSub : BitVec 32 := e2Plus113 - emin
       let (bits', tiny0) :=
         if bits.toInt ≤ bitsSub.toInt then (bits, false)
         else if bitsSub.msb then (0#32, true)
         else (bitsSub, true)
       let (yPre, frac0, roundTerm) :=
         if 112 < bits'.toInt then (yI, 0#128, 0#128)
         else
           let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (225#32 - bits'))
           let rt := f128Copysign r1 yI
           let modArg := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits'))
           let rem := ops.fmodFn yI modArg
           let ySub := ops.subFn yI rem
           let yPlus := ops.addFn rt ySub
           (yPlus, rem, rt)
       let i4 := (a + 4) % 2048
       let frac1 :=
         if i4 = z3 then frac0
         else
           let w4 := (ringGet arr3 i4).toNat
           if w4 ≤ 499999999 then
             if w4 = 0 ∧ (a + 5) % 2048 = z3 then frac0
             else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
           else if w4 = 500000000 then
             let rhs := if (a + 5) % 2048 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
             ops.addFn frac0 (f128SignMulF64 sign rhs)
           else
             ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
       let frac2 :=
         if i4 ≠ z3 ∧ 1 < (113#32 - bits').toInt then
           if f128CmpLe (ops.fmodFn frac1 f128One) 0#128 = 0#32 then ops.addFn frac1 f128One else frac1
         else frac1
       let yRounded := ops.subFn (ops.addFn yPre frac2) roundTerm
       let emax : BitVec 32 := (0#32 - emin) - bits
       let e2Abs : BitVec 32 := e2Plus113 &&& 0x7fffffff#32
       if e2Abs.toInt < (emax - 1#32).toInt then
         (scalbnlModel ops.mulFn yRounded e2, none)
       else
         let (yFinal, e2Final, tiny1) :=
           if (f128CmpGe (f128Abs yRounded) f128Two113).msb then
             (yRounded, e2, tiny0)
           else
             (ops.mulFn yRounded f128Half, e2 + 1#32, if bitsSub = bits' then false else tiny0)
         let isErr : Bool :=
           if (emax + 3#32).toInt ≤ (e2Final + 112#32).toInt then true
           else tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)
         (scalbnlModel ops.mulFn yFinal e2Final, if isErr then some 34#32 else none)) =
      dfRoundStage760 ops arr3 a z3 yI bits emin sign e2 := by
    intro arr3 z3 yI
    exact (hStage8d8 _ _ _ _ _).trans ((hCore arr3 z3 _ _ _ _ _).trans (h760 arr3 z3 yI))
  have h0 : (if a % 2048 = z % 2048 then (ringSet arr (z % 2048) 0#32, (z + 1) % 2048) else (arr, z % 2048)) = (arr, z) := by
    rw [haMod, hzMod, ite_eq_right_iff.mpr (fun h => absurd h hne)]
  have hLhs : decfloatRound ops arr a z bits emin sign e2 =
      decfloatRoundWith ops arr a z sign (fun arr3 z3 yI =>
        let e2Plus113 : BitVec 32 := e2 + 113#32
        let bitsSub : BitVec 32 := e2Plus113 - emin
        let (bits', tiny0) :=
          if bits.toInt ≤ bitsSub.toInt then (bits, false)
          else if bitsSub.msb then (0#32, true)
          else (bitsSub, true)
        let (yPre, frac0, roundTerm) :=
          if 112 < bits'.toInt then (yI, 0#128, 0#128)
          else
            let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (225#32 - bits'))
            let rt := f128Copysign r1 yI
            let modArg := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits'))
            let rem := ops.fmodFn yI modArg
            let ySub := ops.subFn yI rem
            let yPlus := ops.addFn rt ySub
            (yPlus, rem, rt)
        let i4 := (a + 4) % 2048
        let frac1 :=
          if i4 = z3 then frac0
          else
            let w4 := (ringGet arr3 i4).toNat
            if w4 ≤ 499999999 then
              if w4 = 0 ∧ (a + 5) % 2048 = z3 then frac0
              else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
            else if w4 = 500000000 then
              let rhs := if (a + 5) % 2048 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
              ops.addFn frac0 (f128SignMulF64 sign rhs)
            else
              ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
        let frac2 :=
          if i4 ≠ z3 ∧ 1 < (113#32 - bits').toInt then
            if f128CmpLe (ops.fmodFn frac1 f128One) 0#128 = 0#32 then ops.addFn frac1 f128One else frac1
          else frac1
        let yRounded := ops.subFn (ops.addFn yPre frac2) roundTerm
        let emax : BitVec 32 := (0#32 - emin) - bits
        let e2Abs : BitVec 32 := e2Plus113 &&& 0x7fffffff#32
        if e2Abs.toInt < (emax - 1#32).toInt then
          (scalbnlModel ops.mulFn yRounded e2, none)
        else
          let (yFinal, e2Final, tiny1) :=
            if (f128CmpGe (f128Abs yRounded) f128Two113).msb then
              (yRounded, e2, tiny0)
            else
              (ops.mulFn yRounded f128Half, e2 + 1#32, if bitsSub = bits' then false else tiny0)
          let isErr : Bool :=
            if (emax + 3#32).toInt ≤ (e2Final + 112#32).toInt then true
            else tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)
          (scalbnlModel ops.mulFn yFinal e2Final, if isErr then some 34#32 else none)) := by
    unfold decfloatRound decfloatRoundWith
    rw [h0]
  have hFun : (fun arr3 z3 yI =>
        let e2Plus113 : BitVec 32 := e2 + 113#32
        let bitsSub : BitVec 32 := e2Plus113 - emin
        let (bits', tiny0) :=
          if bits.toInt ≤ bitsSub.toInt then (bits, false)
          else if bitsSub.msb then (0#32, true)
          else (bitsSub, true)
        let (yPre, frac0, roundTerm) :=
          if 112 < bits'.toInt then (yI, 0#128, 0#128)
          else
            let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (225#32 - bits'))
            let rt := f128Copysign r1 yI
            let modArg := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits'))
            let rem := ops.fmodFn yI modArg
            let ySub := ops.subFn yI rem
            let yPlus := ops.addFn rt ySub
            (yPlus, rem, rt)
        let i4 := (a + 4) % 2048
        let frac1 :=
          if i4 = z3 then frac0
          else
            let w4 := (ringGet arr3 i4).toNat
            if w4 ≤ 499999999 then
              if w4 = 0 ∧ (a + 5) % 2048 = z3 then frac0
              else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
            else if w4 = 500000000 then
              let rhs := if (a + 5) % 2048 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
              ops.addFn frac0 (f128SignMulF64 sign rhs)
            else
              ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
        let frac2 :=
          if i4 ≠ z3 ∧ 1 < (113#32 - bits').toInt then
            if f128CmpLe (ops.fmodFn frac1 f128One) 0#128 = 0#32 then ops.addFn frac1 f128One else frac1
          else frac1
        let yRounded := ops.subFn (ops.addFn yPre frac2) roundTerm
        let emax : BitVec 32 := (0#32 - emin) - bits
        let e2Abs : BitVec 32 := e2Plus113 &&& 0x7fffffff#32
        if e2Abs.toInt < (emax - 1#32).toInt then
          (scalbnlModel ops.mulFn yRounded e2, none)
        else
          let (yFinal, e2Final, tiny1) :=
            if (f128CmpGe (f128Abs yRounded) f128Two113).msb then
              (yRounded, e2, tiny0)
            else
              (ops.mulFn yRounded f128Half, e2 + 1#32, if bitsSub = bits' then false else tiny0)
          let isErr : Bool :=
            if (emax + 3#32).toInt ≤ (e2Final + 112#32).toInt then true
            else tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)
          (scalbnlModel ops.mulFn yFinal e2Final, if isErr then some 34#32 else none)) =
      (fun arr3 z3 yI => dfRoundStage760 ops arr3 a z3 yI bits emin sign e2) :=
    funext fun arr3 => funext fun z3 => funext fun yI => hTail arr3 z3 yI
  have hStep := hLhs.trans (congrArg (decfloatRoundWith ops arr a z sign) hFun)
  exact hStep

end

/-! ## 3. Shared BitVec & Stack Helpers -/

public section

theorem sp_sub_20b0_align16 (sp0 : BitVec 64) (hsp0 : sp0.toNat % 16 = 0) :
    (sp0 - 0x20b0#64).toNat % 16 = 0 := by
  have h1 : (0x20b0#64 : BitVec 64).toNat = 0x20b0 := by decide
  bv_omega

theorem sxtw_lsl2_of_lt2048 (n : Nat) (hn : n < 2048) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< 2 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 32 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
    split <;> omega
  have h2 : (BitVec.signExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
    have hi : (BitVec.signExtend 64 (BitVec.ofNat 32 n)).toInt = (n : Int) := by
      rw [BitVec.toInt_signExtend_of_le (by omega), h1]
    rw [BitVec.toInt_eq_toNat_cond] at hi
    split at hi <;> omega
  simp only [BitVec.toNat_shiftLeft, h2, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem sub_one_and_7ff_eq (z : Nat) (hz : z < 2048) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 z + 1#32) &&& 0x7ff#64) =
    BitVec.ofNat 32 ((z + 1) % 2048) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : z < 2 ^ 32), show (1 : Nat) % 2 ^ 32 = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : z + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : z + 1 < 2 ^ 64),
      show (2047 : Nat) % 2 ^ 64 = 2 ^ 11 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod (z + 1) 11]

theorem add_k_and_7ff_eq (a k : Nat) (ha : a < 2048) (hk : k ≤ 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 a + BitVec.ofNat 32 k) &&& 0x7ff#64) =
    BitVec.ofNat 32 ((a + k) % 2048) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a + k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a + k < 2 ^ 64),
      show (2047 : Nat) % 2 ^ 64 = 2 ^ 11 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod (a + k) 11]

theorem add_k_and_7ff_w_eq (a k : Nat) (ha : a < 2048) (hk : k ≤ 8) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 a + BitVec.truncate 32 (BitVec.ofNat 64 k)) &&& 0x7ff000007ff#64) =
    BitVec.ofNat 32 ((a + k) % 2048) := by
  have hMask : ∀ x : BitVec 32,
      BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 0x7ff000007ff#64) = x &&& 0x7ff#32 := by
    intro x
    rw [BitVec.truncate, BitVec.setWidth_and]
    have h1 : BitVec.setWidth 32 (BitVec.zeroExtend 64 x) = x := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
      have hx : x.toNat < 2 ^ 32 := x.isLt
      rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]
    have h2 : BitVec.setWidth 32 (0x7ff000007ff#64 : BitVec 64) = 0x7ff#32 := by decide
    rw [h1, h2]
  rw [hMask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a + k < 2 ^ 32),
      show (2047 : Nat) % 2 ^ 32 = 2 ^ 11 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod (a + k) 11]
  have h11 : 2 ^ 11 = 2048 := by decide
  rw [h11, Nat.mod_eq_of_lt (by omega : (a + k) % 2048 < 2 ^ 32)]

end

private theorem and_7fffffff_w_eq (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 0x7fffffff7fffffff#64) = x &&& 0x7fffffff#32 := by
  rw [BitVec.truncate, BitVec.setWidth_and]
  have h1 : BitVec.setWidth 32 (BitVec.zeroExtend 64 x) = x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    have hx : x.toNat < 2 ^ 32 := x.isLt
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]
  have h2 : BitVec.setWidth 32 (0x7fffffff7fffffff#64 : BitVec 64) = 0x7fffffff#32 := by decide
  rw [h1, h2]

private theorem extract64_zext128_fpMul64 (a b : BitVec 64) :
    BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 (Arm64.evalFp2Op64 0#4 a b)) = Arm64.fpMul64 a b := by
  have hOp : Arm64.evalFp2Op64 0#4 a b = Arm64.fpMul64 a b := rfl
  rw [hOp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  have hlt : (Arm64.fpMul64 a b).toNat < 2 ^ 64 := (Arm64.fpMul64 a b).isLt
  rw [Nat.mod_eq_of_lt (by omega : (Arm64.fpMul64 a b).toNat < 2 ^ 128), Nat.mod_eq_of_lt hlt]

private theorem decfloatAtom_id_eq : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

private theorem word64_pair_lo_df (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [leBytes64_length])
  rw [htake]; exact word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

private theorem word64_pair_hi_df (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [leBytes64_length])
  rw [htake, word64OfBytesLE_append_leBytes64_eight a (leBytes64 b), word64OfBytesLE_leBytes64]

private theorem join_decfloat_frame (sp0 : BitVec 64) (_hsp : 0x20b0 ≤ sp0.toNat) :
    ptsToUninit (sp0 - 0x20b0#64) 16 ∗ ptsToUninit (sp0 - 0x20a0#64) 16 ∗
    ptsToUninit (sp0 - 0x2090#64) 16 ∗ ptsToUninit (sp0 - 0x2080#64) 16 ∗
    ptsToUninit (sp0 - 0x2070#64) 16 ∗ ptsToUninit (sp0 - 0x2060#64) 16 ∗
    ptsToUninit (sp0 - 0x2050#64) 16 ∗ ptsToUninit (sp0 - 0x2040#64) 16 ∗
    ptsToUninit (sp0 - 0x2030#64) 16 ∗ ptsToUninit (sp0 - 0x2020#64) 16 ∗
    ptsToUninit (sp0 - 0x2010#64) 16 ∗ ptsToUninit (sp0 - 0x2000#64) 8192 =
    ptsToUninit (sp0 - 0x20b0#64) 0x20b0 := by
  have s1 := ptsToUninit_split (sp0 - 0x20b0#64) 16 0x20a0 (by bv_omega)
  have s2 := ptsToUninit_split (sp0 - 0x20a0#64) 16 0x2090 (by bv_omega)
  have s3 := ptsToUninit_split (sp0 - 0x2090#64) 16 0x2080 (by bv_omega)
  have s4 := ptsToUninit_split (sp0 - 0x2080#64) 16 0x2070 (by bv_omega)
  have s5 := ptsToUninit_split (sp0 - 0x2070#64) 16 0x2060 (by bv_omega)
  have s6 := ptsToUninit_split (sp0 - 0x2060#64) 16 0x2050 (by bv_omega)
  have s7 := ptsToUninit_split (sp0 - 0x2050#64) 16 0x2040 (by bv_omega)
  have s8 := ptsToUninit_split (sp0 - 0x2040#64) 16 0x2030 (by bv_omega)
  have s9 := ptsToUninit_split (sp0 - 0x2030#64) 16 0x2020 (by bv_omega)
  have s10 := ptsToUninit_split (sp0 - 0x2020#64) 16 0x2010 (by bv_omega)
  have s11 := ptsToUninit_split (sp0 - 0x2010#64) 16 0x2000 (by bv_omega)
  rw [show sp0 - 0x20b0#64 + BitVec.ofNat 64 16 = sp0 - 0x20a0#64 by bv_omega] at s1
  rw [show sp0 - 0x20a0#64 + BitVec.ofNat 64 16 = sp0 - 0x2090#64 by bv_omega] at s2
  rw [show sp0 - 0x2090#64 + BitVec.ofNat 64 16 = sp0 - 0x2080#64 by bv_omega] at s3
  rw [show sp0 - 0x2080#64 + BitVec.ofNat 64 16 = sp0 - 0x2070#64 by bv_omega] at s4
  rw [show sp0 - 0x2070#64 + BitVec.ofNat 64 16 = sp0 - 0x2060#64 by bv_omega] at s5
  rw [show sp0 - 0x2060#64 + BitVec.ofNat 64 16 = sp0 - 0x2050#64 by bv_omega] at s6
  rw [show sp0 - 0x2050#64 + BitVec.ofNat 64 16 = sp0 - 0x2040#64 by bv_omega] at s7
  rw [show sp0 - 0x2040#64 + BitVec.ofNat 64 16 = sp0 - 0x2030#64 by bv_omega] at s8
  rw [show sp0 - 0x2030#64 + BitVec.ofNat 64 16 = sp0 - 0x2020#64 by bv_omega] at s9
  rw [show sp0 - 0x2020#64 + BitVec.ofNat 64 16 = sp0 - 0x2010#64 by bv_omega] at s10
  rw [show sp0 - 0x2010#64 + BitVec.ofNat 64 16 = sp0 - 0x2000#64 by bv_omega] at s11
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

/-! ## 4. Shared Epilogue (`+0280`) & Tail-Call `scalbnl` (`+0914`) -/

/-- Shared epilogue of `decfloat` at `+0280..+02a0`: restores `x19..x30`, frees the 8368B frame,
    and returns `retV0` with arbitrary post-frame `RPost`. -/
public theorem decfloat_ret_280_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbE : MachineRegs) (retV0 : BitVec 128) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_le : 0x20b0 ≤ rb0.sp.toNat) (hCap : 0x20b0 ≤ cap)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64) (hv0E : rbE.simd.v0 = retV0)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (decfloatAddr pl + 0x280#64)
      (decfloatCode pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsToUninit (rb0.sp - 0x2050#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2040#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2000#64) 8192 ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = retV0⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗ RPost := by
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspE
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  unfold decfloatAddr decfloatCode DecfloatSavedRegs
  sym_steps 9
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20b0#64)
    (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20a0#64)
    (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2090#64)
    (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2080#64)
    (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2070#64)
    (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2060#64)
    (bs := leBytes64 rb0.x27 ++ leBytes64 rb0.x28) (len := 16) (by simp [leBytes64_length]))
  sep_apply (Entails.of_eq (join_decfloat_frame rb0.sp hsp_le))
  have hFree := stackBelow_free_uninit (sp := rb0.sp) (rem := cap - 0x20b0) (frame := 0x20b0) hsp_le
  rw [show cap - 0x20b0 + 0x20b0 = cap by omega] at hFree
  sep_apply (Entails.of_eq hFree)
  sym_bind_regs rbFin
  refine invFrame_reaches_ret_at (by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_df _ _))
    (Entails.trans (bupd_intro _) (bupd_mono (Entails.trans ?_ (sepExists_intro _ rbFin))))
  refine pure_sepConj_intro_left ⟨{
      x19_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_df _ _),
      x20_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_df _ _),
      x21_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_df _ _),
      x22_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_df _ _),
      x23_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_df _ _),
      x24_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_df _ _),
      x25_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_df _ _),
      x26_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_df _ _),
      x27_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_df _ _),
      x28_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_df _ _),
      x29_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_df _ _),
      sp_eq := by first | rfl | (dsimp only [rbFin]; bv_omega),
      d8_eq := hSimd.1, d9_eq := hSimd.2.1, d10_eq := hSimd.2.2.1, d11_eq := hSimd.2.2.2.1,
      d12_eq := hSimd.2.2.2.2.1, d13_eq := hSimd.2.2.2.2.2.1, d14_eq := hSimd.2.2.2.2.2.2.1,
      d15_eq := hSimd.2.2.2.2.2.2.2 }, hv0E⟩ ?_
  sep_perm

/-- Shared tail-call to `scalbnl(v4, w28)` at `+0914..+093c`: frees the 8368B frame and jumps
    directly to `scalbnl`, preserving all callee-saved registers and returning `scalbnlModel`. -/
public theorem decfloat_tail_scalbnl_914_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {mulFn : BitVec 128 → BitVec 128 → BitVec 128} {mulStk : Nat} {ctxSc : SepProp} [SepPersistent ctxSc]
    (hPl : DecfloatPlacement pl)
    (hScalbnl : AbiCallOk onExit (pl.symAddr "scalbnl") ctxSc (scalbnlSpec mulFn mulStk))
    (rb0 rbE : MachineRegs) (yVal : BitVec 128) (e2Val : BitVec 32) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : max 0x20b0 (48 + mulStk) ≤ cap)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64) (hv4E : rbE.simd.v4 = yVal)
    (hw28E : BitVec.truncate 32 rbE.x28 = e2Val)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (decfloatAddr pl + 0x914#64)
      (decfloatCode pl ∗ ctxSc ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsToUninit (rb0.sp - 0x2050#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2040#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2000#64) 8192 ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = scalbnlModel mulFn yVal e2Val⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗ RPost := by
  have hv93c : pl.veneerAt decfloatAtom.id 0x93c = none := by
    unfold DecfloatPlacement at hPl; rw [decfloatAtom_id_eq] at hPl
    exact hPl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspE
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  unfold decfloatAddr decfloatCode DecfloatSavedRegs
  sym_steps 10
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20b0#64)
    (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20a0#64)
    (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2090#64)
    (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2080#64)
    (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2070#64)
    (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (by simp [leBytes64_length]))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2060#64)
    (bs := leBytes64 rb0.x27 ++ leBytes64 rb0.x28) (len := 16) (by simp [leBytes64_length]))
  sep_apply (Entails.of_eq (join_decfloat_frame rb0.sp hsp_le))
  have hFree := stackBelow_free_uninit (sp := rb0.sp) (rem := cap - 0x20b0) (frame := 0x20b0) hsp_le
  rw [show cap - 0x20b0 + 0x20b0 = cap by omega] at hFree
  sep_apply (Entails.of_eq hFree)
  sym_steps 1
  sym_bind_regs rbSc
  have hScSp : rbSc.sp = rb0.sp := by first | rfl | (dsimp only [rbSc]; bv_omega)
  have hScX30 : rbSc.x30 = rb0.x30 := by first | rfl | (dsimp only [rbSc]; exact word64_pair_hi_df _ _)
  have hScCs : CalleeSavedPreserved rb0 rbSc :=
    { x19_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_lo_df _ _),
      x20_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_hi_df _ _),
      x21_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_lo_df _ _),
      x22_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_hi_df _ _),
      x23_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_lo_df _ _),
      x24_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_hi_df _ _),
      x25_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_lo_df _ _),
      x26_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_hi_df _ _),
      x27_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_lo_df _ _),
      x28_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_hi_df _ _),
      x29_eq := by first | rfl | (dsimp only [rbSc]; exact word64_pair_lo_df _ _),
      sp_eq := hScSp,
      d8_eq := hSimd.1, d9_eq := hSimd.2.1, d10_eq := hSimd.2.2.1, d11_eq := hSimd.2.2.2.1,
      d12_eq := hSimd.2.2.2.2.1, d13_eq := hSimd.2.2.2.2.2.1, d14_eq := hSimd.2.2.2.2.2.2.1,
      d15_eq := hSimd.2.2.2.2.2.2.2 }
  have hScV0 : rbSc.simd.v0 = yVal := by dsimp only [rbSc]; simp [hv4E]
  have hScW0 : BitVec.truncate 32 rbSc.x0 = e2Val := by
    dsimp only [rbSc]; simp [BitVec.truncate, BitVec.zeroExtend, ← hw28E]
  have hCall := hScalbnl rbSc cap (by rw [hScSp]; exact hsp0) (by dsimp only [scalbnlSpec]; omega)
  dsimp only [scalbnlSpec] at hCall
  have hFramed := Reaches.frame (R := CodeAtomLoaded decfloatAtom pl ∗ RPost) hCall
  refine Reaches.mono_pre (by rw [hScSp]; sep_perm) (Reaches.mono_post ?_ hFramed)
  intro pc'
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
    (Entails.trans (sepConj_mono (Entails.refl _) (Entails.of_eq (sepExists_sepConj_left _ _))) ?_)
  rw [hScX30]
  refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜CalleeSavedPreserved rbSc rb'⌝ ∗ ⌜rb'.simd.v0 = scalbnlModel mulFn rbSc.simd.v0 (BitVec.truncate 32 rbSc.x0)⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hcsFin => pure_sepConj_elim_left fun hv0Fin => ?_
  rw [hScV0, hScW0] at hv0Fin
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨hScCs.trans hcsFin, hv0Fin⟩) (by rw [hScSp]; sep_perm))

/-! ## 5. Rounding Stages `+08d8`, `+08c8`, & `+085c` -/

private theorem join_slot_4_12 (addr : BitVec 64) :
    ptsToUninit addr 4 ∗ ptsToUninit (addr + 4#64) 12 = ptsToUninit addr 16 := by
  have s := ptsToUninit_split addr 4 12 (by bv_omega)
  exact s.symm

/-- Stage `+08d8..+0ac4`: `yRounded = (yPre + frac2) - roundTerm`, `emax`, `ERANGE`, `scalbnl`. -/
public theorem decfloat_round_8d8_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arrF : List (BitVec 32))
    (yPre frac2 roundTerm : BitVec 128) (bits emin e2 bits' bitsSub oldErrno : BitVec 32)
    (tiny0 : Bool) (rb0 rb8 : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hlenF : arrF.length = 2048)
    (hsp8 : rb8.sp = rb0.sp - 0x20b0#64)
    (hw19_8 : BitVec.truncate 32 rb8.x19 = emin)
    (hw24_8 : BitVec.truncate 32 rb8.x24 = e2 + 113#32)
    (hw25_8 : BitVec.truncate 32 rb8.x25 = bits')
    (hw26_8 : BitVec.truncate 32 rb8.x26 = bitsSub)
    (hw27_8 : BitVec.truncate 32 rb8.x27 = (if tiny0 then 1#32 else 0#32))
    (hw28_8 : BitVec.truncate 32 rb8.x28 = e2)
    (hv4_8 : rb8.simd.v4 = yPre)
    (hv2_8 : rb8.simd.v2 = frac2)
    (hSimd8 : CalleeSavedSimd rb0 rb8) :
    let (rvF, eoF) := dfRoundStage8d8 ops yPre frac2 roundTerm bits emin e2 bits' bitsSub tiny0
    Reaches onExit (decfloatAddr pl + 0x8d8#64)
      (decfloatCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rb8 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsToUninit (rb0.sp - 0x2050#64) 16 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 roundTerm) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
  have hPlSave := hPl
  unfold DecfloatPlacement at hPl; rw [decfloatAtom_id_eq] at hPl
  rcases hPl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hv8f0, hv8f8,
    _, _, _, _, _, _, hva30, hva40, hva6c, hva84, hvab8, _⟩
  unfold decfloatStackNeed decfloatCalleeStk at hCap
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCtxHex : (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.hex.ctx :=
    Entails.trans (by sep_perm : _ ⊢ C.hex.ctx ∗ (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.ctxEx)) (sepConj_elim_left _ _)
  have hCtxEx : (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.ctxEx :=
    Entails.trans (by sep_perm : _ ⊢ C.ctxEx ∗ (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx)) (sepConj_elim_left _ _)
  have hrb8 : rb8 = { rb8 with sp := rb0.sp - 0x20b0#64 } := by
    cases rb8; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hsp8
  sep_apply (Entails.of_eq (congrArg regsOwn hrb8))
  unfold decfloatAddr decfloatCode decfloatRoundRodata dfRoundStage8d8
  unfold decfloatRoundRodata at hCtxHex hCtxEx
  sym_steps 6
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
  have hSimd8a := hSimd8.trans_cs hcs
  sym_open_inv as ⟨hv0_8a⟩
  sym_steps 1
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hSub)
  have hSimd8b := hSimd8a.trans_cs hcs
  sym_open_inv as ⟨hv0_8b⟩
  have hv0_8b' := hv0_8b
  rw [hv0_8a, hv4_8, hv2_8, BitVec.or_self, BitVec.or_self] at hv0_8b'
  sym_steps 5
  have hGo914 : ∀ (rbF : MachineRegs) (yFin : BitVec 128) (e2Fin errFin : BitVec 32),
      rbF.sp = rb0.sp - 0x20b0#64 →
      rbF.simd.v4 = yFin →
      BitVec.truncate 32 rbF.x28 = e2Fin →
      CalleeSavedSimd rb0 rbF →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x914#64)
        (CodeAtomLoaded decfloatAtom pl ∗ C.hex.ctx ∗ regsOwn rbF ∗
          StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
          DecfloatSavedRegs rb0.sp rb0 ∗
          ptsToUninit (rb0.sp - 0x2050#64) 16 ∗
          ptsToUninit (rb0.sp - 0x2040#64) 16 ∗
          ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
          ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
          ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 errFin) ∗ RPost)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = scalbnlModel ops.mulFn yFin e2Fin⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 errFin) ∗ RPost := by
    intro rbF yFin e2Fin errFin hspF hv4F hw28F hSimdF
    sep_apply (ptsToWords32_to_uninit arrF)
    rw [show 4 * arrF.length = 8192 by omega]
    exact Reaches.mono_pre (by unfold decfloatCode; sep_perm)
      (decfloat_tail_scalbnl_914_ok onExit pl hPlSave C.hex.hScalbnl rb0 rbF yFin e2Fin cap
        (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 errFin) ∗ RPost)
        hsp0 hsp_le (by omega)
        hspF hv4F hw28F hSimdF)
  have hJoin40 : ptsToUninit (rb0.sp - 0x2040#64) 4 ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 =
      ptsToUninit (rb0.sp - 0x2040#64) 16 := by
    rw [show rb0.sp - 0x203c#64 = (rb0.sp - 0x2040#64) + 4#64 by bv_omega]
    exact join_slot_4_12 _
  sym_branch hRangeSlow
  · have hNotFast : ¬ (((e2 + 113#32) &&& 0x7fffffff#32).toInt < (((0#32 - emin) - bits) - 1#32).toInt) := by
      rw [hw19_8, hw24_8, and_7fffffff_w_eq, BitVec.sle_iff_toInt_le] at hRangeSlow
      have h1 : (((0#32 - emin) - bits) - 1#32).toInt ≤ ((e2 + 113#32) &&& 0x7fffffff#32).toInt := hRangeSlow
      omega
    simp only [hNotFast, ↓reduceIte]
    have hAtA54 : ∀ (rbA : MachineRegs) (yFin : BitVec 128) (e2Fin : BitVec 32) (tiny1 : Bool),
        rbA.sp = rb0.sp - 0x20b0#64 →
        BitVec.truncate 32 rbA.x21 = (0#32 - emin) - bits →
        BitVec.truncate 32 rbA.x24 = e2Fin + 112#32 →
        BitVec.truncate 32 rbA.x27 = (if tiny1 then 1#32 else 0#32) →
        BitVec.truncate 32 rbA.x28 = e2Fin →
        rbA.simd.v4 = yFin →
        rbA.simd.v2 = frac2 →
        CalleeSavedSimd rb0 rbA →
        let isErr : Bool :=
          if (((0#32 - emin) - bits) + 3#32).toInt ≤ (e2Fin + 112#32).toInt then true
          else tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)
        Reaches onExit (pl.atomAddr decfloatAtom.id + 0xa54#64)
          (CodeAtomLoaded decfloatAtom pl ∗ C.hex.ctx ∗ regsOwn rbA ∗
            StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
            DecfloatSavedRegs rb0.sp rb0 ∗
            ptsToUninit (rb0.sp - 0x2050#64) 16 ∗
            ptsToUninit (rb0.sp - 0x2040#64) 16 ∗
            ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
            ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
            ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
            ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = scalbnlModel ops.mulFn yFin e2Fin⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 ((if isErr then some 34#32 else none).getD oldErrno)) ∗ RPost := by
      intro rbA yFin e2Fin tiny1 hspA hw21A hw24A hw27A hw28A hv4A hv2A hSimdA
      have hrbA : rbA = { rbA with sp := rb0.sp - 0x20b0#64 } := by
        cases rbA; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspA
      sep_apply (Entails.of_eq (congrArg regsOwn hrbA))
      have hAtA80 : ∀ (rbEr : MachineRegs),
          rbEr.sp = rb0.sp - 0x20b0#64 →
          BitVec.truncate 32 rbEr.x28 = e2Fin →
          rbEr.simd.v4 = yFin →
          CalleeSavedSimd rb0 rbEr →
          Reaches onExit (pl.atomAddr decfloatAtom.id + 0xa80#64)
            (CodeAtomLoaded decfloatAtom pl ∗ C.hex.ctx ∗ regsOwn rbEr ∗
              StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
              DecfloatSavedRegs rb0.sp rb0 ∗
              ptsToUninit (rb0.sp - 0x2050#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2040#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
              ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
            fun pc' =>
              ⌜pc' = rb0.x30⌝ ∗
              sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = scalbnlModel ops.mulFn yFin e2Fin⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp cap ∗
                tpidrOwn .discarded tp ∗
                ptsTo (tp - 0xa4#64) .full (leBytes32 34#32) ∗ RPost := by
        intro rbEr hspEr hw28Er hv4Er hSimdEr
        have hrbEr : rbEr = { rbEr with sp := rb0.sp - 0x20b0#64 } := by
          cases rbEr; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspEr
        sep_apply (Entails.of_eq (congrArg regsOwn hrbEr))
        have hCtxH : (CodeAtomLoaded decfloatAtom pl ∗ C.hex.ctx) ⊢ C.hex.ctx := sepConj_elim_right _ _
        sym_steps 1
        sym_call (AbiCallOk.mono_ctx hCtxH (C.hex.hErrno tp))
        have hSimdEr' := hSimdEr.trans_cs hcs
        sym_open_inv as ⟨hErrPtr⟩
        rw [hErrPtr]
        sym_steps 4
        rw [hv4Er]
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 yFin) (len := 16) (by simp))
        sym_bind_regs rbF
        exact Reaches.mono_pre (by rw [show BitVec.truncate 32 34#64 = 34#32 from rfl]; sep_perm)
          (hGo914 rbF yFin e2Fin 34#32 rfl (by rfl)
            (by dsimp only [rbF]; exact hw28Er) hSimdEr')
      sym_steps 2
      rw [hw21A, hw24A]
      sym_branch hOv
      · have hOvT : (((0#32 - emin) - bits) + 3#32).toInt ≤ (e2Fin + 112#32).toInt := by
          rw [BitVec.sle_iff_toInt_le] at hOv; simpa using hOv
        simp only [hOvT, ↓reduceIte, Option.getD]
        sym_bind_regs rbEr
        exact Reaches.mono_pre (by sep_perm) (hAtA80 rbEr rfl hw28A hv4A hSimdA)
      · have hOvF : ¬ ((((0#32 - emin) - bits) + 3#32).toInt ≤ (e2Fin + 112#32).toInt) := by
          intro h; apply Bool.false_ne_true
          rw [← hOv, BitVec.sle_iff_toInt_le]; simpa using h
        simp only [hOvF, ↓reduceIte]
        have hCtxH : (CodeAtomLoaded decfloatAtom pl ∗ C.hex.ctx) ⊢ C.hex.ctx := sepConj_elim_right _ _
        sym_steps 3
        sym_call (AbiCallOk.mono_ctx hCtxH C.hex.hNe)
        have hSimdNe := hSimdA.trans_cs hcs
        sym_open_inv as ⟨hNeRes⟩
        sym_steps 3
        rw [hv4A]
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 yFin) (len := 16) (by simp))
        rw [hNeRes, hv2A]
        sym_branch hNoErr
        · have hIsErrF : (tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)) = false := by
            rw [hw27A, BitVec.or_self] at hNoErr
            generalize f128CmpLe frac2 0#128 = cmp at hNoErr ⊢
            cases tiny1 <;> by_cases hc : cmp = 0#32 <;> simp [hc] at hNoErr ⊢
          simp only [hIsErrF, Bool.false_eq_true, ↓reduceIte, Option.getD]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hGo914 rbF yFin e2Fin oldErrno rfl (by rfl)
              (by dsimp only [rbF]; exact hw28A) hSimdNe)
        · have hIsErrT : (tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)) = true := by
            rw [hw27A, BitVec.or_self] at hNoErr
            generalize f128CmpLe frac2 0#128 = cmp at hNoErr ⊢
            cases tiny1 <;> by_cases hc : cmp = 0#32 <;> simp [hc] at hNoErr ⊢
          simp only [hIsErrT, ↓reduceIte, Option.getD]
          sym_bind_regs rbEr
          exact Reaches.mono_pre (by sep_perm)
            (hAtA80 rbEr rfl (by dsimp only [rbEr]; exact hw28A)
              (by rfl) hSimdNe)
    rw [hv2_8]
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2040#64) (bs := leBytes32 bits) (len := 4) (by simp))
    sep_apply (Entails.of_eq hJoin40)
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 frac2) (len := 16) (by simp))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2030#64) (bs := leBytes128 roundTerm) (len := 16) (by simp))
    sym_steps 2
    sym_call (AbiCallOk.mono_ctx hCtxEx C.hFabs)
    have hSimdFb := hSimd8b.trans_cs hcs
    sym_open_inv as ⟨hFbRes⟩
    sym_steps 3
    sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hGe)
    have hSimdGe := hSimdFb.trans_cs hcs
    sym_open_inv as ⟨hGeRes⟩
    sym_steps 2
    rw [hGeRes, hFbRes, hv0_8b']
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 (ops.subFn (ops.addFn yPre frac2) roundTerm)) (len := 16) (by simp))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2040#64) (bs := leBytes128 frac2) (len := 16) (by simp))
    sym_branch hGeMsbF
    · have hMsbF : (f128CmpGe (f128Abs (ops.subFn (ops.addFn yPre frac2) roundTerm)) f128Two113).msb = false := by
        rw [BitVec.msb_eq_getLsbD_last]; simpa using hGeMsbF
      simp only [hMsbF, Bool.false_eq_true, ↓reduceIte]
      sym_steps 8
      sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hMul)
      have hSimdH := hSimdGe.trans_cs hcs
      sym_open_inv as ⟨hHalfRes⟩
      sym_steps 3
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 frac2) (len := 16) (by simp))
      sym_bind_regs rbA
      exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
        (hAtA54 rbA (ops.mulFn (ops.subFn (ops.addFn yPre frac2) roundTerm) f128Half) (e2 + 1#32)
          (if bitsSub = bits' then false else tiny0)
          rfl
          (by dsimp only [rbA]; rw [hw19_8]; bv_omega)
          (by dsimp only [rbA]; rw [hw24_8]; bv_omega)
          (by dsimp only [rbA]; rw [hw26_8, hw25_8, hw27_8]; by_cases hEq : bitsSub = bits' <;> simp [hEq])
          (by dsimp only [rbA]; rw [hw28_8]; bv_omega)
          (by dsimp only [rbA]; rw [hHalfRes]; simp)
          (by rfl)
          hSimdH)
    · have hMsbT : (f128CmpGe (f128Abs (ops.subFn (ops.addFn yPre frac2) roundTerm)) f128Two113).msb = true := by
        rw [BitVec.msb_eq_getLsbD_last]; simpa using hGeMsbF
      simp only [hMsbT, ↓reduceIte]
      sym_steps 1
      sym_bind_regs rbA
      exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
        (hAtA54 rbA (ops.subFn (ops.addFn yPre frac2) roundTerm) e2 tiny0
          rfl
          (by dsimp only [rbA]; rw [hw19_8]; bv_omega)
          (by dsimp only [rbA]; rw [hw28_8]; bv_omega)
          (by dsimp only [rbA]; exact hw27_8)
          (by dsimp only [rbA]; exact hw28_8)
          (by rfl)
          (by rfl)
          hSimdGe)
  · have hFast : ((e2 + 113#32) &&& 0x7fffffff#32).toInt < (((0#32 - emin) - bits) - 1#32).toInt := by
      rw [hw19_8, hw24_8, and_7fffffff_w_eq] at hRangeSlow
      exact Classical.byContradiction fun h => by
        apply Bool.false_ne_true
        rw [← hRangeSlow, BitVec.sle_iff_toInt_le]
        change (((0#32 - emin) - bits) - 1#32).toInt ≤ ((e2 + 113#32) &&& 0x7fffffff#32).toInt
        omega
    simp only [hFast, ↓reduceIte, Option.getD]
    rw [hv2_8]
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2040#64) (bs := leBytes32 bits) (len := 4) (by simp))
    sep_apply (Entails.of_eq hJoin40)
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 frac2) (len := 16) (by simp))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2030#64) (bs := leBytes128 roundTerm) (len := 16) (by simp))
    sym_bind_regs rbF
    exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
      (hGo914 rbF (ops.subFn (ops.addFn yPre frac2) roundTerm) e2 oldErrno rfl
        (by dsimp only [rbF]; rw [hv0_8b']; exact BitVec.or_self) (by dsimp only [rbF]; exact hw28_8) hSimd8b)

/-- Stage `+08c8..+08d4`: `fmodl(frac1, 1.0) == 0` adjustment -> `decfloat_round_8d8_ok`. -/
public theorem decfloat_round_8c8_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arrF : List (BitVec 32))
    (yPre frac1 roundTerm : BitVec 128) (bits emin e2 bits' bitsSub oldErrno : BitVec 32)
    (tiny0 : Bool) (rb0 rbC : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hlenF : arrF.length = 2048)
    (hspC : rbC.sp = rb0.sp - 0x20b0#64)
    (hw19C : BitVec.truncate 32 rbC.x19 = emin)
    (hw24C : BitVec.truncate 32 rbC.x24 = e2 + 113#32)
    (hw25C : BitVec.truncate 32 rbC.x25 = bits')
    (hw26C : BitVec.truncate 32 rbC.x26 = bitsSub)
    (hw27C : BitVec.truncate 32 rbC.x27 = (if tiny0 then 1#32 else 0#32))
    (hw28C : BitVec.truncate 32 rbC.x28 = e2)
    (hv4C : rbC.simd.v4 = yPre)
    (hv2C : rbC.simd.v2 = frac1)
    (hSimdC : CalleeSavedSimd rb0 rbC) :
    let (rvF, eoF) := dfRoundStage8c8 ops yPre frac1 roundTerm bits emin e2 bits' bitsSub tiny0
    Reaches onExit (decfloatAddr pl + 0x8c8#64)
      (decfloatCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbC ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsToUninit (rb0.sp - 0x2050#64) 16 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 roundTerm) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
  have hPlSave := hPl
  unfold DecfloatPlacement at hPl; rw [decfloatAtom_id_eq] at hPl
  rcases hPl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hv9ec, hv9f4, hva18, _, _, _, _, _, _⟩
  unfold decfloatStackNeed decfloatCalleeStk at hCap
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCtxHex : (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.hex.ctx :=
    Entails.trans (by sep_perm : _ ⊢ C.hex.ctx ∗ (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.ctxEx)) (sepConj_elim_left _ _)
  have hCtxEx : (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.ctxEx :=
    Entails.trans (by sep_perm : _ ⊢ C.ctxEx ∗ (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx)) (sepConj_elim_left _ _)
  have hrbC : rbC = { rbC with sp := rb0.sp - 0x20b0#64 } := by
    cases rbC; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspC
  sep_apply (Entails.of_eq (congrArg regsOwn hrbC))
  unfold decfloatAddr decfloatCode decfloatRoundRodata dfRoundStage8c8
  unfold decfloatRoundRodata at hCtxHex hCtxEx
  sym_steps 3
  rw [hw25C]
  sym_branch hGt1
  · have hGt1T : 1 < (113#32 - bits').toInt := by
      rw [BitVec.slt_iff_toInt_lt] at hGt1; simpa using hGt1
    simp only [hGt1T, ↓reduceIte]
    sym_steps 6
    sym_call (AbiCallOk.mono_ctx hCtxEx C.hFmod)
    have hSimdFm := hSimdC.trans_cs hcs
    sym_open_inv as ⟨hFmRes⟩
    sym_steps 1
    sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hEq)
    have hSimdEq := hSimdFm.trans_cs hcs
    sym_open_inv as ⟨hEqRes⟩
    sym_steps 2
    rw [hv2C, hv4C]
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 frac1) (len := 16) (by simp))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2020#64) (bs := leBytes128 yPre) (len := 16) (by simp))
    rw [hEqRes, hFmRes]
    sym_branch hEqNe0
    · have hNe0 : f128CmpLe (ops.fmodFn frac1 f128One) 0#128 ≠ 0#32 := by
        rw [hv2C, BitVec.or_self] at hEqNe0; simp only [bne_iff_ne] at hEqNe0; exact hEqNe0
      simp only [hNe0, ↓reduceIte]
      sym_bind_regs rb8
      exact Reaches.mono_pre (by unfold decfloatCode decfloatRoundRodata; sep_perm)
        (decfloat_round_8d8_ok onExit pl hPlSave C tp arrF yPre frac1 roundTerm bits emin e2 bits' bitsSub oldErrno tiny0
          rb0 rb8 cap RPost hsp0 hsp_le hCap hlenF rfl
          (by dsimp only [rb8]; exact hw19C) (by dsimp only [rb8]; exact hw24C)
          (by dsimp only [rb8]; exact hw25C) (by dsimp only [rb8]; exact hw26C)
          (by dsimp only [rb8]; exact hw27C) (by dsimp only [rb8]; exact hw28C)
          (by rfl) (by rfl) hSimdEq)
    · have hIs0 : f128CmpLe (ops.fmodFn frac1 f128One) 0#128 = 0#32 := by
        rw [hv2C, BitVec.or_self] at hEqNe0; simp only [bne_eq_false_iff_eq] at hEqNe0; exact hEqNe0
      simp only [hIs0, ↓reduceIte]
      sym_steps 5
      sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
      have hSimdAd := hSimdEq.trans_cs hcs
      sym_open_inv as ⟨hAdRes⟩
      sym_steps 3
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 yPre) (len := 16) (by simp))
      sym_bind_regs rb8
      exact Reaches.mono_pre (by unfold decfloatCode decfloatRoundRodata; sep_perm)
        (decfloat_round_8d8_ok onExit pl hPlSave C tp arrF yPre (ops.addFn frac1 f128One) roundTerm bits emin e2 bits' bitsSub oldErrno tiny0
          rb0 rb8 cap RPost hsp0 hsp_le hCap hlenF rfl
          (by dsimp only [rb8]; exact hw19C) (by dsimp only [rb8]; exact hw24C)
          (by dsimp only [rb8]; exact hw25C) (by dsimp only [rb8]; exact hw26C)
          (by dsimp only [rb8]; exact hw27C) (by dsimp only [rb8]; exact hw28C)
          (by rfl)
          (by dsimp only [rb8]; rw [hAdRes]; simp) hSimdAd)
  · have hGt1F : ¬ (1 < (113#32 - bits').toInt) := by
      intro h; apply Bool.false_ne_true
      rw [← hGt1, BitVec.slt_iff_toInt_lt]; simpa using h
    simp only [hGt1F, ↓reduceIte]
    sym_bind_regs rb8
    exact Reaches.mono_pre (by unfold decfloatCode decfloatRoundRodata; sep_perm)
      (decfloat_round_8d8_ok onExit pl hPlSave C tp arrF yPre frac1 roundTerm bits emin e2 bits' bitsSub oldErrno tiny0
        rb0 rb8 cap RPost hsp0 hsp_le hCap hlenF rfl hw19C hw24C hw25C hw26C hw27C hw28C hv4C hv2C hSimdC)

/-- Stage `+085c..+08c4`: sticky rounding from `arrF[(a+4)%2048]` -> `decfloat_round_8c8_ok`/`8d8_ok`. -/
public theorem decfloat_round_85c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arrF : List (BitVec 32)) (a zF : Nat)
    (yPre frac0 roundTerm : BitVec 128) (bits emin sign e2 bits' bitsSub oldErrno : BitVec 32)
    (tiny0 : Bool) (rb0 rbS : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (ha : a < 2048) (hlenF : arrF.length = 2048) (hzF : zF < 2048)
    (hspS : rbS.sp = rb0.sp - 0x20b0#64)
    (hw19S : BitVec.truncate 32 rbS.x19 = emin)
    (hw20S : BitVec.truncate 32 rbS.x20 = BitVec.ofNat 32 zF)
    (hx22S : rbS.x22 = rb0.sp - 0x2000#64)
    (hw23S : BitVec.truncate 32 rbS.x23 = BitVec.ofNat 32 a)
    (hw24S : BitVec.truncate 32 rbS.x24 = e2 + 113#32)
    (hw25S : BitVec.truncate 32 rbS.x25 = bits')
    (hw26S : BitVec.truncate 32 rbS.x26 = bitsSub)
    (hw27S : BitVec.truncate 32 rbS.x27 = (if tiny0 then 1#32 else 0#32))
    (hw28S : BitVec.truncate 32 rbS.x28 = e2)
    (hv4S : rbS.simd.v4 = yPre)
    (hv2S : rbS.simd.v2 = frac0)
    (hSimdS : CalleeSavedSimd rb0 rbS) :
    let (rvF, eoF) := dfRoundStage85c ops arrF a zF yPre frac0 roundTerm bits emin sign e2 bits' bitsSub tiny0
    Reaches onExit (decfloatAddr pl + 0x85c#64)
      (decfloatCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbS ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 roundTerm) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
  have hPlSave := hPl
  unfold DecfloatPlacement at hPl; rw [decfloatAtom_id_eq] at hPl
  rcases hPl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hv8ac, hv8bc, _, _,
    _, hv9b4, hv9c4, _, _, _, _, _, _, _, _, _⟩
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  unfold decfloatStackNeed decfloatCalleeStk at hCap
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCtxHex : (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.hex.ctx :=
    Entails.trans (by sep_perm : _ ⊢ C.hex.ctx ∗ (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.ctxEx)) (sepConj_elim_left _ _)
  have hJoin50 : ptsToUninit (rb0.sp - 0x2050#64) 4 ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 =
      ptsToUninit (rb0.sp - 0x2050#64) 16 := by
    rw [show rb0.sp - 0x204c#64 = (rb0.sp - 0x2050#64) + 4#64 by bv_omega]
    exact join_slot_4_12 _
  have hrbS : rbS = { rbS with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rbS; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22S, hspS⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbS))
  unfold decfloatAddr decfloatCode decfloatRoundRodata dfRoundStage85c
  unfold decfloatRoundRodata at hCtxHex
  sym_steps 3
  rw [hw23S, hw20S, add_k_and_7ff_w_eq a 4 ha (by omega)]
  sym_branch hI4Eq
  · have hEq : (a + 4) % 2048 = zF := by
      have h1 : BitVec.ofNat 32 ((a + 4) % 2048) = BitVec.ofNat 32 zF := by simpa using hI4Eq
      have := congrArg BitVec.toNat h1; simp at this; omega
    simp only [hEq, ↓reduceIte]
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes32 sign) (len := 4) (by simp))
    sep_apply (Entails.of_eq hJoin50)
    sym_bind_regs rb8
    exact Reaches.mono_pre (by unfold decfloatCode decfloatRoundRodata; sep_perm)
      (decfloat_round_8d8_ok onExit pl hPlSave C tp arrF yPre frac0 roundTerm bits emin e2 bits' bitsSub oldErrno tiny0
        rb0 rb8 cap RPost hsp0 hsp_le hCap hlenF rfl hw19S hw24S hw25S hw26S hw27S hw28S hv4S hv2S hSimdS)
  · have hNe : (a + 4) % 2048 ≠ zF := by
      intro heq; rw [heq] at hI4Eq; exact absurd hI4Eq (by simp)
    simp only [hNe, ↓reduceIte]
    sep_apply (ptsTo_focus_u32_ring ((a + 4) % 2048) hlenF hArrBd)
    sym_open_inv as ⟨R4, hRest4⟩
    have hMod4 : (a + 4) % 2048 % 2048 = (a + 4) % 2048 := Nat.mod_eq_of_lt (by omega)
    rw [hMod4] at hRest4 ⊢
    rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
    sym_steps 1
    rw [sxtw_lsl2_of_lt2048 _ (by omega)]
    sep_apply (hRest4 (ringGet arrF ((a + 4) % 2048)))
    have hArr4 : ringSet arrF ((a + 4) % 2048) (ringGet arrF ((a + 4) % 2048)) = arrF := by
      unfold ringSet ringGet
      have hlt : (a + 4) % 2048 % 2048 < arrF.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.set_getElem_self]
    rw [hArr4]
    sym_steps 3
    have hAt8a8 : ∀ (rbN : MachineRegs) (rhsF64 : BitVec 64),
        rbN.sp = rb0.sp - 0x20b0#64 →
        BitVec.truncate 32 rbN.x19 = emin →
        BitVec.truncate 32 rbN.x24 = e2 + 113#32 →
        BitVec.truncate 32 rbN.x25 = bits' →
        BitVec.truncate 32 rbN.x26 = bitsSub →
        BitVec.truncate 32 rbN.x27 = (if tiny0 then 1#32 else 0#32) →
        BitVec.truncate 32 rbN.x28 = e2 →
        BitVec.truncate 64 rbN.simd.v1 = Arm64.evalIntToFp64_32 false sign →
        BitVec.truncate 64 rbN.simd.v0 = rhsF64 →
        CalleeSavedSimd rb0 rbN →
        let (rvF, eoF) := dfRoundStage8c8 ops yPre (ops.addFn frac0 (f128SignMulF64 sign rhsF64)) roundTerm
          bits emin e2 bits' bitsSub tiny0
        Reaches onExit (pl.atomAddr decfloatAtom.id + 0x8a8#64)
          (CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
            regsOwn rbN ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
            DecfloatSavedRegs rb0.sp rb0 ∗
            ptsToUninit (rb0.sp - 0x2050#64) 16 ∗
            ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
            ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 roundTerm) ∗
            ptsTo (rb0.sp - 0x2020#64) .full (leBytes128 yPre) ∗
            ptsTo (rb0.sp - 0x2010#64) .full (leBytes128 frac0) ∗
            ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
      intro rbN rhsF64 hspN hw19N hw24N hw25N hw26N hw27N hw28N hd1N hd0N hSimdN
      unfold decfloatRoundRodata
      have hrbN : rbN = { rbN with sp := rb0.sp - 0x20b0#64 } := by
        cases rbN; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspN
      sep_apply (Entails.of_eq (congrArg regsOwn hrbN))
      sym_steps 1
      sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hExtend)
      have hSimdEx := hSimdN.trans_cs hcs
      sym_open_inv as ⟨hExRes⟩
      sym_steps 3
      sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
      have hSimdAd := hSimdEx.trans_cs hcs
      sym_open_inv as ⟨hAdRes⟩
      sym_steps 2
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2020#64) (bs := leBytes128 yPre) (len := 16) (by simp))
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2010#64) (bs := leBytes128 frac0) (len := 16) (by simp))
      sym_bind_regs rbC
      exact Reaches.mono_pre (by unfold decfloatCode decfloatRoundRodata; sep_perm)
        (decfloat_round_8c8_ok onExit pl hPlSave C tp arrF yPre (ops.addFn frac0 (f128SignMulF64 sign rhsF64)) roundTerm
          bits emin e2 bits' bitsSub oldErrno tiny0 rb0 rbC cap RPost hsp0 hsp_le hCap hlenF rfl
          hw19N hw24N hw25N hw26N hw27N hw28N
          (by rfl)
          (by dsimp only [rbC]; rw [hAdRes, hExRes]; simp [f128SignMulF64, extract64_zext128_fpMul64, hd1N, hd0N])
          hSimdAd)
    sym_branch hW4Hi
    · have hGt499 : ¬ ((ringGet arrF ((a + 4) % 2048)).toNat ≤ 499999999) := by
        have h1 : (499999999#32 : BitVec 32).toNat = 499999999 := by decide
        have h2 : 499999999#32 < ringGet arrF ((a + 4) % 2048) := by simpa using hW4Hi
        have := BitVec.lt_def.mp h2; omega
      simp only [hGt499, ↓reduceIte]
      sym_steps 3
      sym_branch hW4Eq500
      · have hEq500 : (ringGet arrF ((a + 4) % 2048)).toNat = 500000000 := by
          have h1 : ringGet arrF ((a + 4) % 2048) = 500000000#32 := by simpa using hW4Eq500
          rw [h1]; decide
        simp only [hEq500, ↓reduceIte]
        sym_steps 3
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes32 sign) (len := 4) (by simp))
        sep_apply (Entails.of_eq hJoin50)
        sym_steps 5
        rw [hw23S, hw20S, add_k_and_7ff_w_eq a 5 ha (by omega)]
        sym_branch hI5Eq
        · have h5Eq : (a + 5) % 2048 = zF := by
            have h1 : BitVec.ofNat 32 ((a + 5) % 2048) = BitVec.ofNat 32 zF := by simpa using hI5Eq
            have := congrArg BitVec.toNat h1; simp at this; omega
          simp only [h5Eq, ↓reduceIte]
          sym_steps 1
          sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hExtend)
          have hSimdEx := hSimdS.trans_cs hcs
          sym_open_inv as ⟨hExRes⟩
          sym_steps 3
          sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
          have hSimdAd := hSimdEx.trans_cs hcs
          sym_open_inv as ⟨hAdRes⟩
          sym_steps 3
          rw [hv4S, hv2S]
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 yPre) (len := 16) (by simp))
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2020#64) (bs := leBytes128 frac0) (len := 16) (by simp))
          sym_bind_regs rbC
          exact Reaches.mono_pre (by unfold decfloatCode decfloatRoundRodata; sep_perm)
            (decfloat_round_8c8_ok onExit pl hPlSave C tp arrF yPre (ops.addFn frac0 (f128SignMulF64 sign 0x3fe0000000000000#64)) roundTerm
              bits emin e2 bits' bitsSub oldErrno tiny0 rb0 rbC cap RPost hsp0 hsp_le hCap hlenF rfl
              hw19S hw24S hw25S hw26S hw27S hw28S
              (by rfl)
              (by
                dsimp only [rbC]; rw [hAdRes, hExRes]
                have hv96 : Arm64.vfpExpandImm64 96#8 = 0x3fe0000000000000#64 := by decide
                simp [f128SignMulF64, extract64_zext128_fpMul64, hv96, hv2S])
              hSimdAd)
        · have h5Ne : (a + 5) % 2048 ≠ zF := by
            intro heq; rw [heq] at hI5Eq; exact absurd hI5Eq (by simp)
          simp only [h5Ne, ↓reduceIte]
          sym_steps 2
          sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hExtend)
          have hSimdEx := hSimdS.trans_cs hcs
          sym_open_inv as ⟨hExRes⟩
          sym_steps 3
          sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
          have hSimdAd := hSimdEx.trans_cs hcs
          sym_open_inv as ⟨hAdRes⟩
          sym_steps 3
          rw [hv4S, hv2S]
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes128 yPre) (len := 16) (by simp))
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2020#64) (bs := leBytes128 frac0) (len := 16) (by simp))
          sym_bind_regs rbC
          exact Reaches.mono_pre (by unfold decfloatCode decfloatRoundRodata; sep_perm)
            (decfloat_round_8c8_ok onExit pl hPlSave C tp arrF yPre (ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)) roundTerm
              bits emin e2 bits' bitsSub oldErrno tiny0 rb0 rbC cap RPost hsp0 hsp_le hCap hlenF rfl
              hw19S hw24S hw25S hw26S hw27S hw28S
              (by rfl)
              (by
                dsimp only [rbC]; rw [hAdRes, hExRes]
                have hv104 : Arm64.vfpExpandImm64 104#8 = 0x3fe8000000000000#64 := by decide
                simp [f128SignMulF64, extract64_zext128_fpMul64, hv104, hv2S])
              hSimdAd)
      · have hNe500 : (ringGet arrF ((a + 4) % 2048)).toNat ≠ 500000000 := by
          intro h
          have h500 : BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 25856#64) &&& 18446744069414649855#64 ||| 499974144#64) =
              500000000#32 := by decide
          rw [h500, BitVec.eq_of_toNat_eq (by rw [h]; decide : (ringGet arrF ((a + 4) % 2048)).toNat = (500000000#32 : BitVec 32).toNat)] at hW4Eq500
          simp at hW4Eq500
        simp only [hNe500, ↓reduceIte]
        sym_steps 6
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes32 sign) (len := 4) (by simp))
        sep_apply (Entails.of_eq hJoin50)
        sym_bind_regs rbN
        exact Reaches.mono_pre (by unfold decfloatRoundRodata; rw [hv4S, hv2S]; sep_perm)
          (hAt8a8 rbN 0x3fe8000000000000#64 rfl hw19S hw24S hw25S hw26S hw27S hw28S
            (by dsimp only [rbN]; simp) (by dsimp only [rbN]; decide) hSimdS)
    · have hLe499 : (ringGet arrF ((a + 4) % 2048)).toNat ≤ 499999999 := by
        have h1 : ¬ (499999999#32 < ringGet arrF ((a + 4) % 2048)) := by simpa using hW4Hi
        have h2 : ¬ (499999999 < (ringGet arrF ((a + 4) % 2048)).toNat) := fun h => h1 (BitVec.lt_def.mpr (by simpa using h))
        omega
      simp only [hLe499, ↓reduceIte]
      sym_branch hW4Nz
      · have hW4Ne0 : (ringGet arrF ((a + 4) % 2048)).toNat ≠ 0 := by
          intro h0
          rw [BitVec.eq_of_toNat_eq (by simpa using h0 : (ringGet arrF ((a + 4) % 2048)).toNat = (0#32 : BitVec 32).toNat)] at hW4Nz
          simp at hW4Nz
        simp only [hW4Ne0, false_and, ↓reduceIte]
        sym_steps 5
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes32 sign) (len := 4) (by simp))
        sep_apply (Entails.of_eq hJoin50)
        sym_bind_regs rbN
        exact Reaches.mono_pre (by unfold decfloatRoundRodata; rw [hv4S, hv2S]; sep_perm)
          (hAt8a8 rbN 0x3fd0000000000000#64 rfl hw19S hw24S hw25S hw26S hw27S hw28S
            (by dsimp only [rbN]; simp) (by dsimp only [rbN]; decide) hSimdS)
      · have hW4Eq0 : (ringGet arrF ((a + 4) % 2048)).toNat = 0 := by
          have h0 : ringGet arrF ((a + 4) % 2048) = 0#32 := by simpa using hW4Nz
          rw [h0]; rfl
        sym_steps 3
        rw [hw23S, hw20S, add_k_and_7ff_w_eq a 5 ha (by omega)]
        sym_branch hI5Eq
        · have h5Eq : (a + 5) % 2048 = zF := by
            have h1 : BitVec.ofNat 32 ((a + 5) % 2048) = BitVec.ofNat 32 zF := by simpa using hI5Eq
            have := congrArg BitVec.toNat h1; simp at this; omega
          simp only [hW4Eq0, h5Eq, and_self, ↓reduceIte]
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes32 sign) (len := 4) (by simp))
          sep_apply (Entails.of_eq hJoin50)
          sym_bind_regs rbC
          exact Reaches.mono_pre (by unfold decfloatCode decfloatRoundRodata; sep_perm)
            (decfloat_round_8c8_ok onExit pl hPlSave C tp arrF yPre frac0 roundTerm bits emin e2 bits' bitsSub oldErrno tiny0
              rb0 rbC cap RPost hsp0 hsp_le hCap hlenF rfl
              hw19S hw24S hw25S hw26S hw27S hw28S hv4S hv2S hSimdS)
        · have h5Ne : (a + 5) % 2048 ≠ zF := by
            intro heq; rw [heq] at hI5Eq; exact absurd hI5Eq (by simp)
          simp only [hW4Eq0, h5Ne, and_false, ↓reduceIte]
          sym_steps 5
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2050#64) (bs := leBytes32 sign) (len := 4) (by simp))
          sep_apply (Entails.of_eq hJoin50)
          sym_bind_regs rbN
          exact Reaches.mono_pre (by unfold decfloatRoundRodata; rw [hv4S, hv2S]; sep_perm)
            (hAt8a8 rbN 0x3fd0000000000000#64 rfl hw19S hw24S hw25S hw26S hw27S hw28S
              (by dsimp only [rbN]; simp) (by dsimp only [rbN]; decide) hSimdS)

end VerifiedLibraries.MuslRust
