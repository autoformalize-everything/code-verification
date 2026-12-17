/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.EdwardsCtEqDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2

/-!
# Verification of `<EdwardsPoint as ConstantTimeEq>::ct_eq` (`EdwardsDecompCtEq`)

Proves `0-sorry` `AbiCallOk` contract `edwards_ct_eq_ctx_ok` for
`<EdwardsPoint as ConstantTimeEq>::ct_eq` in `LibsignalBinary` via ProofLib V2
verified decompilation (`GeneratedLean.VDec.EdwardsCtEqDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt abiCallOk_of_fnSpecAt_conseq)
open VerifiedLibraries.Common (EdPoint fpMul natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes Fe51Wide fe51ToFp fe51WeakReduce fe51Quot
  subtleBlackBoxU8Sym fe51MulSym subtleBlackBoxU8Spec subtleCtEq32Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (umaddl_ushr51_19)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ptsTo_ed51Bytes_eq Ed51Valid edwardsCtEqSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edwardsCtEqCallOffsets
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (ed51Valid_ct_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  c2_readArgs c_readRets1 atomVeneersLoaded_of_offsets
  ab_slot_bnd ptr_off_bnd fe51_reclaim bupd_ptsTo_uninit
  subtleBlackBoxU8CallSpec subtleBlackBoxU8_fnSpecAt
  wpOps_call_fe51Mul wpOps_call_subtleCtEq32
  fe51Bytes_eq_u64x5 fe51_split_off fe51_join_off
  lit_mask51 zext64_19 zext64_trunc32_19 trunc8_trunc32 trunc8_zext64 trunc32_zext64
  fe51_pack_eq_natToLeBytes uninit32_split_q4 uninit8_split_bytes_off
  ptsTo_join8_off ptsTo_join_q4 pack32_plain_eq
)
open GeneratedLean.VDec.EdwardsCtEqDecomp (
  edwardsCtEqMachCFG edwardsCtEqHints edwardsCtEqIR edwardsCtEq_decompiled
  edwardsCtEq_ir_0 edwardsCtEq_ir_1 edwardsCtEq_ir_2 edwardsCtEq_ir_3 edwardsCtEq_ir_4
  edwardsCtEq_ir_5 edwardsCtEq_ir_6 edwardsCtEq_ir_7 edwardsCtEq_ir_8 edwardsCtEq_ir_9
  edwardsCtEq_ir_10 edwardsCtEq_ir_11 edwardsCtEq_ir_12 edwardsCtEq_ir_13
)

private abbrev sliceCtEqAtom :=
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev ctEqAtom :=
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom

private abbrev ctEqCfg (pl : LinkPlacement) :=
  VDec.V2.CallCfg.ofFn pl edwardsCtEqMachCFG edwardsCtEqHints 224 .sysv

/-! ## 1. V2 Framing, Memory Splitting, & Packing Helpers -/

private def edwardsCtEqCallSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (ptA ptB : Ed51Point) (P Q : EdPoint) : CallSpec :=
  CallSpec.fn2 (stackNeed := 512)
    (pre := fun x0 x1 =>
      ⌜x0 = ptrA ∧ x1 = ptrB ∧ Ed51Valid ptA P ∧ Ed51Valid ptB Q ∧
        ptrA.toNat + 160 ≤ 2 ^ 64 ∧ ptrB.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo ptrA dqA (ed51Bytes ptA) ∗ ptsTo ptrB dqB (ed51Bytes ptB))
    (post := fun _ _ ret =>
      ⌜ret = if decide (P = Q) then 1#64 else 0#64⌝ ∗
      ptsTo ptrA dqA (ed51Bytes ptA) ∗ ptsTo ptrB dqB (ed51Bytes ptB))

private theorem ed51Bytes_eq_fe51x4 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (fe51Bytes pt.X) ∗ ptsTo (p + 40#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; rfl

private theorem ctEq_alloca_split (b : BitVec 64) :
    ptsToUninit b 224 ⊢
      ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗
      ptsToUninit (b + 80#64) 32 ∗ ptsToUninit (b + 112#64) 8 ∗
      ptsToUninit (b + 120#64) 32 ∗ ptsToUninit (b + 152#64) 8 ∗
      ptsToUninit (b + 160#64) 32 ∗ ptsToUninit (b + 192#64) 32 := by
  refine Entails.of_eq ?_
  rw [show (224 : Nat) = 40 + (40 + (32 + (8 + (32 + (8 + (32 + 32)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem join_uninit_32_8_off (b : BitVec 64) (off : Nat) :
    ptsToUninit (b + BitVec.ofNat 64 off) 32 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 32)) 8 ⊢
      ptsToUninit (b + BitVec.ofNat 64 off) 40 := by
  refine Entails.of_eq ?_
  have h := (@ptsToUninit_add (b + BitVec.ofNat 64 off) 32 8 (by decide)).symm
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem ctEq_alloca_rejoin (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 32 ∗ ptsToUninit (b + 192#64) 32 ⊢
    ptsToUninit b 224 := by
  refine Entails.of_eq ?_
  rw [show (224 : Nat) = 40 + (40 + (40 + (40 + (32 + 32)))) from rfl]
  iterate 5 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem uninit32_split_q4_off (b : BitVec 64) (off : Nat) :
    ptsToUninit (b + BitVec.ofNat 64 off) 32 ⊢
      ptsToUninit (b + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 8)) 8 ∗
      ptsToUninit (b + BitVec.ofNat 64 (off + 16)) 8 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 24)) 8 := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using uninit32_split_q4 (b + BitVec.ofNat 64 off)

private theorem ptsTo_join_q4_off (b : BitVec 64) (off : Nat) (q0 q1 q2 q3 : List (BitVec 8))
    (h0 : q0.length = 8) (h1 : q1.length = 8) (h2 : q2.length = 8) (h3 : q3.length = 8) :
    ptsTo (b + BitVec.ofNat 64 off) .full q0 ∗ ptsTo (b + BitVec.ofNat 64 (off + 8)) .full q1 ∗
      ptsTo (b + BitVec.ofNat 64 (off + 16)) .full q2 ∗ ptsTo (b + BitVec.ofNat 64 (off + 24)) .full q3 ⊢
    ptsTo (b + BitVec.ofNat 64 off) .full (q0 ++ q1 ++ q2 ++ q3) := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using
    ptsTo_join_q4 (b + BitVec.ofNat 64 off) q0 q1 q2 q3 h0 h1 h2 h3

private theorem bupd_nat32_uninit (p : BitVec 64) (n : Nat) :
    ptsTo p .full (natToLeBytes 32 n) ⊢ AtomSep.bupd (ptsToUninit p 32) :=
  bupd_ptsTo_uninit p _ 32 (by simp [natToLeBytes])

private theorem ct_eq_bb_and_combine (cx cy : Bool) :
    (((((if cy then (1#64 : BitVec 64) else 0#64).truncate 32) &&&
       (((if cx then (1#64 : BitVec 64) else 0#64).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if (cx && cy) then 1#64 else 0#64 := by cases cx <;> cases cy <;> rfl

/-- Fold a 32-byte `ptsTo (b + off) .full [32 bytes]` into `natToLeBytes 32 (fe51ToFp fe)`. -/
private theorem pack32_fe51_ent (b : BitVec 64) (off : Nat) (fe : Fe51) (hw : Fe51Wide fe) :
    let w := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let q := fe51Quot w
    let u0 := w.l0 + q * 19#64
    let u1 := w.l1 + (u0 >>> 51)
    let u2 := w.l2 + (u1 >>> 51)
    let u3 := w.l3 + (u2 >>> 51)
    let u4 := w.l4 + (u3 >>> 51)
    ptsTo (b + BitVec.ofNat 64 off) .full
      ([u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
        (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
        (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
          ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
        (u1 >>> 5).truncate 8] ++
       [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
        ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
        (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
       [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
        ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
        (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
       [(u3 >>> 39).truncate 8,
        ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
        (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
        (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8]) ⊢
      ptsTo (b + BitVec.ofNat 64 off) .full (natToLeBytes 32 (fe51ToFp fe)) := by
  intro w q u0 u1 u2 u3 u4
  refine Entails.of_eq ?_
  rw [pack32_plain_eq u0 u1 u2 u3 u4, fe51_pack_eq_natToLeBytes fe hw]

local macro "ct_mul " dq1:term:max dq2:term:max haddr:ident hchk:ident hmul:ident
    hw1:term:max hw2:term:max hctx:ident
    " bnd " hbnd:term " frame " f0:ident f1:ident f2:ident
    " => " res:ident hres_p:ident : tactic =>
  `(tactic| (
    iApply (wpOps_call_fe51Mul $dq1 $dq2 $haddr $hchk $hmul $hw1 $hw2)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact $hbnd
    iSplitL []; · iExact $hctx
    iFrame [$f0:ident $f1:ident $f2:ident]
    iIntros $res:ident %$hres_p $f0:ident $f1:ident $f2:ident))

local macro "ct_split8_x4 " b:term:max h:ident o:num p:str : tactic => do
  let m (s : String) := Lean.mkIdent (Lean.Name.mkSimple s)
  let s := p.getString
  let (q0, q1, q2, q3) := (m s!"{s}q0", m s!"{s}q1", m s!"{s}q2", m s!"{s}q3")
  let mut tacs : Array (Lean.TSyntax `tactic) := #[
    ← `(tactic| iDestruct (uninit32_split_q4_off $b $o) with [$h:ident] as [$q0:ident [$q1:ident [$q2:ident $q3:ident]]])
  ]
  for (k, qk) in [(0, q0), (1, q1), (2, q2), (3, q3)] do
    let off := Lean.Syntax.mkNumLit (toString (o.getNat + 8 * k))
    let (b0, b1, b2, b3) := (m s!"{s}{8*k}", m s!"{s}{8*k+1}", m s!"{s}{8*k+2}", m s!"{s}{8*k+3}")
    let (b4, b5, b6, b7) := (m s!"{s}{8*k+4}", m s!"{s}{8*k+5}", m s!"{s}{8*k+6}", m s!"{s}{8*k+7}")
    tacs := tacs.push (← `(tactic| iDestruct (uninit8_split_bytes_off $b $off) with [$qk:ident] as
      [$b0:ident [$b1:ident [$b2:ident [$b3:ident [$b4:ident [$b5:ident [$b6:ident $b7:ident]]]]]]]))
  `(tactic| ($tacs;*))

local macro "ct_join8_x4 " b:term:max o:num p:str " => " h:ident : tactic => do
  let m (s : String) := Lean.mkIdent (Lean.Name.mkSimple s)
  let s := p.getString
  let (q0, q1, q2, q3) := (m s!"{s}q0", m s!"{s}q1", m s!"{s}q2", m s!"{s}q3")
  let mut tacs : Array (Lean.TSyntax `tactic) := #[]
  for (k, qk) in [(0, q0), (1, q1), (2, q2), (3, q3)] do
    let off := Lean.Syntax.mkNumLit (toString (o.getNat + 8 * k))
    let (b0, b1, b2, b3) := (m s!"{s}{8*k}", m s!"{s}{8*k+1}", m s!"{s}{8*k+2}", m s!"{s}{8*k+3}")
    let (b4, b5, b6, b7) := (m s!"{s}{8*k+4}", m s!"{s}{8*k+5}", m s!"{s}{8*k+6}", m s!"{s}{8*k+7}")
    tacs := tacs.push (← `(tactic| iDestruct (ptsTo_join8_off $b $off ..) with
      [$b0:ident $b1:ident $b2:ident $b3:ident $b4:ident $b5:ident $b6:ident $b7:ident] as $qk:ident))
  tacs := tacs.push (← `(tactic| iDestruct (ptsTo_join_q4_off $b $o _ _ _ _ rfl rfl rfl rfl) with
    [$q0:ident $q1:ident $q2:ident $q3:ident] as $h:ident))
  `(tactic| ($tacs;*))

local macro "ct_pack_pair " b:term:max ha:ident hb:ident o1:num o2:num
    " do " body:tacticSeq " => " h1:ident h2:ident : tactic =>
  `(tactic| (
    ct_split8_x4 $b $ha $o1 "a"
    ct_split8_x4 $b $hb $o2 "b"
    ($body:tacticSeq)
    ct_join8_x4 $b $o1 "a" => $h1
    ct_join8_x4 $b $o2 "b" => $h2))

local macro "ct_eq32 " haddr:ident hchk:ident hok:ident hctx:ident hab:ident
    o1:num o2:num x1:ident x2:ident f1:ident f2:ident : tactic =>
  `(tactic| (
    iApply (wpOps_call_subtleCtEq32 .full .full
      (bsA := natToLeBytes 32 (fe51ToFp $x1)) (bsB := natToLeBytes 32 (fe51ToFp $x2))
      $haddr $hchk $hok (by simp [natToLeBytes]) (by simp [natToLeBytes]))
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd $hab (off := $o1) (sz := 32), ab_slot_bnd $hab (off := $o2) (sz := 32)⟩
    iSplitL []; · iExact $hctx
    iFrame [$f1:ident $f2:ident]
    iIntros $f1:ident $f2:ident))

/-! ## 2. Public `AbiCallOk` Contract (`edwards_ct_eq_ctx_ok`) -/

/-- Persistent-context `AbiCallOk` contract for `<EdwardsPoint as ConstantTimeEq>::ct_eq`. -/
theorem edwards_ct_eq_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom pl)
    (hven_ct_eq :
      ∀ off ∈ edwardsCtEqCallOffsets,
        pl.veneerAt
          rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id
          off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id)
      ctx (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
  have hvenL : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ctEqAtom pl :=
    atomVeneersLoaded_of_offsets edwardsCtEqCallOffsets (by decide) hven_ct_eq
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr ctEqAtom.id)
      (edwardsCtEqCallSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      ctEqAtom edwardsCtEqMachCFG edwardsCtEqHints edwardsCtEqIR
      (edwardsCtEqCallSpec ptrA ptrB dqA dqB ptA ptB P Q)
      224 hcode hvenL edwardsCtEq_decompiled ?_
      (hstack := by dsimp only [edwardsCtEqCallSpec, CallSpec.fn2, CallSig.c, edwardsCtEqHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [edwardsCtEqCallSpec, CallSpec.fn2]; decide)
    dsimp only [edwardsCtEqCallSpec]
    v2_start as [#hctx [[%hp [hA hB]] halloca]]
    rcases hp with ⟨rfl, rfl, hVA, hVB, hbndA, hbndB⟩
    rcases hVA.1 with ⟨hXA_t, hYA_t, hZA_t, _⟩
    rcases hVB.1 with ⟨hXB_t, hYB_t, hZB_t, _⟩
    have hab224 : (allocaBase 0).toNat + 224 ≤ Arm64.USER_VA_LIMIT := (hab 0 224 rfl).2
    have hchkM : (ctEqCfg pl).checkCall (some 1) 3 0 (CallSig.sret 2 224 .sysv) false
        ((ctEqCfg pl).symSimdSig 1).1 0 = true := by
      dsimp only [ctEqCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl
    have hchkC : (ctEqCfg pl).checkCall (some 2) 2 1 (CallSig.c 2 1 64 .sysv) false
        ((ctEqCfg pl).symSimdSig 2).1 0 = true := by
      dsimp only [ctEqCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl
    have hchkT : (ctEqCfg pl).checkTailCall 0 1
        ((ctEqCfg pl).symRetCount 0 ((CallSig.c 1 1 16 .sysv).retLocs.length - ((ctEqCfg pl).symSimdSig 0).2))
        (CallSig.c 1 1 16 .sysv) ((ctEqCfg pl).symSimdSig 0).1 ((ctEqCfg pl).symSimdSig 0).2 = true := by
      dsimp only [ctEqCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkTailCall,
        VDec.V2.CallCfg.symRetCount, VDec.V2.CallCfg.symSimdSig, VDec.V2.symSigOfSigs, CallSig.c]; rfl
    have haddrM : (ctEqCfg pl).symAddr 1 = pl.symAddr fe51MulSym := rfl
    have haddrC : (ctEqCfg pl).symAddr 2 = pl.atomAddr sliceCtEqAtom.id := BitVec.add_zero _
    iDestruct (Entails.of_eq (ed51Bytes_eq_fe51x4 a0 dqA ptA)) with [hA] as [hAX [hAY [hAZ hAT]]]
    iDestruct (Entails.of_eq (ed51Bytes_eq_fe51x4 a1 dqB ptB)) with [hB] as [hBX [hBY [hBZ hBT]]]
    iDestruct (ctEq_alloca_split (allocaBase 0)) with [halloca] as
      [hx1z2 [hx2z1 [ha80 [ha112 [ha120 [ha152 [ha160 ha192]]]]]]]
    -- B0: x1z2 = A.X * B.Z, x2z1 = B.X * A.Z
    v2_enter_blk edwardsCtEq_ir_0; v2_steps_flat
    ct_mul dqA dqB haddrM hchkM hmul_ok hXA_t.toWide hZB_t.toWide hctx
      bnd ⟨by simpa using ab_slot_bnd hab224 (off := 0) (sz := 40),
        by simpa using ptr_off_bnd hbndA (off := 0) (sz := 40),
        ptr_off_bnd hbndB (off := 80) (sz := 40)⟩
      frame hx1z2 hAX hBZ => x1z2 hx1z2_p
    v2_steps_flat
    ct_mul dqB dqA haddrM hchkM hmul_ok hXB_t.toWide hZA_t.toWide hctx
      bnd ⟨ab_slot_bnd hab224 (off := 40) (sz := 40),
        by simpa using ptr_off_bnd hbndB (off := 0) (sz := 40),
        ptr_off_bnd hbndA (off := 80) (sz := 40)⟩
      frame hx2z1 hBX hAZ => x2z1 hx2z1_p
    -- Inlined to_bytes(x1z2) & to_bytes(x2z1) across B0..B6, then ct_eq
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full x1z2)) with [hx1z2] as
      [hx1_0 [hx1_1 [hx1_2 [hx1_3 hx1_4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 40 x2z1) with [hx2z1] as
      [hx2_0 [hx2_1 [hx2_2 [hx2_3 hx2_4]]]]
    ct_pack_pair (allocaBase 0) ha80 ha120 80 120 do
      v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_1; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_2; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_3; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_4; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_5; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_6; v2_steps_flat
      => hbs_x1 hbs_x2
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full x1z2).symm) with
      [hx1_0 hx1_1 hx1_2 hx1_3 hx1_4] as hx1z2
    iDestruct (fe51_join_off (allocaBase 0) 40 x2z1) with [hx2_0 hx2_1 hx2_2 hx2_3 hx2_4] as hx2z1
    subst_vars
    have hpack_x1 := pack32_fe51_ent (allocaBase 0) 80 x1z2 hx1z2_p.1.toWide
    have hpack_x2 := pack32_fe51_ent (allocaBase 0) 120 x2z1 hx2z1_p.1.toWide
    dsimp only [fe51WeakReduce, fe51Quot] at hpack_x1 hpack_x2
    simp only [lit_mask51, zext64_19, zext64_trunc32_19, umaddl_ushr51_19, trunc8_trunc32, trunc32_zext64]
    iDestruct (hpack_x1) with [hbs_x1] as hbs_x1
    iDestruct (hpack_x2) with [hbs_x2] as hbs_x2
    ct_eq32 haddrC hchkC hct_eq_ok hctx hab224 80 120 x1z2 x2z1 hbs_x1 hbs_x2
    -- Reclaim +80..+160 for y1z2 = A.Y * B.Z and y2z1 = B.Y * A.Z
    iMod (bupd_nat32_uninit (allocaBase 0 + 80#64) _) with [hbs_x1] as hu80
    iMod (bupd_nat32_uninit (allocaBase 0 + 120#64) _) with [hbs_x2] as hu120
    iDestruct (join_uninit_32_8_off (allocaBase 0) 80) with [hu80 ha112] as hy1z2
    iDestruct (join_uninit_32_8_off (allocaBase 0) 120) with [hu120 ha152] as hy2z1
    v2_steps_flat
    ct_mul dqA dqB haddrM hchkM hmul_ok hYA_t.toWide hZB_t.toWide hctx
      bnd ⟨ab_slot_bnd hab224 (off := 80) (sz := 40),
        ptr_off_bnd hbndA (off := 40) (sz := 40), ptr_off_bnd hbndB (off := 80) (sz := 40)⟩
      frame hy1z2 hAY hBZ => y1z2 hy1z2_p
    v2_steps_flat
    ct_mul dqB dqA haddrM hchkM hmul_ok hYB_t.toWide hZA_t.toWide hctx
      bnd ⟨ab_slot_bnd hab224 (off := 120) (sz := 40),
        ptr_off_bnd hbndB (off := 40) (sz := 40), ptr_off_bnd hbndA (off := 80) (sz := 40)⟩
      frame hy2z1 hBY hAZ => y2z1 hy2z1_p
    -- Rejoin A & B, inline to_bytes(y1z2) & to_bytes(y2z1) across B6..B13, then ct_eq
    iDestruct (Entails.of_eq (ed51Bytes_eq_fe51x4 a0 dqA ptA).symm) with [hAX hAY hAZ hAT] as hA
    iDestruct (Entails.of_eq (ed51Bytes_eq_fe51x4 a1 dqB ptB).symm) with [hBX hBY hBZ hBT] as hB
    iDestruct (fe51_split_off (allocaBase 0) 80 y1z2) with [hy1z2] as [hy1_0 [hy1_1 [hy1_2 [hy1_3 hy1_4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 120 y2z1) with [hy2z1] as [hy2_0 [hy2_1 [hy2_2 [hy2_3 hy2_4]]]]
    ct_pack_pair (allocaBase 0) ha160 ha192 160 192 do
      v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_7; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_8; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_9; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_10; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_11; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_12; v2_steps_flat; v2_jump_fast
      v2_enter_blk edwardsCtEq_ir_13; v2_steps_flat
      => hbs_y1 hbs_y2
    iDestruct (fe51_join_off (allocaBase 0) 80 y1z2) with [hy1_0 hy1_1 hy1_2 hy1_3 hy1_4] as hy1z2
    iDestruct (fe51_join_off (allocaBase 0) 120 y2z1) with [hy2_0 hy2_1 hy2_2 hy2_3 hy2_4] as hy2z1
    subst_vars
    have hpack_y1 := pack32_fe51_ent (allocaBase 0) 160 y1z2 hy1z2_p.1.toWide
    have hpack_y2 := pack32_fe51_ent (allocaBase 0) 192 y2z1 hy2z1_p.1.toWide
    dsimp only [fe51WeakReduce, fe51Quot] at hpack_y1 hpack_y2
    simp only [lit_mask51, zext64_trunc32_19, umaddl_ushr51_19, trunc8_zext64, trunc8_trunc32]
    iDestruct (hpack_y1) with [hbs_y1] as hbs_y1
    iDestruct (hpack_y2) with [hbs_y2] as hbs_y2
    ct_eq32 haddrC hchkC hct_eq_ok hctx hab224 160 192 y1z2 y2z1 hbs_y1 hbs_y2
    -- Reclaim all 224 bytes of alloca, step bitwise AND, and close tail-call to black_box
    iMod (fe51_reclaim (allocaBase 0) x1z2) with [hx1z2] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) x2z1) with [hx2z1] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 80#64) y1z2) with [hy1z2] as hu80
    iMod (fe51_reclaim (allocaBase 0 + 120#64) y2z1) with [hy2z1] as hu120
    iMod (bupd_nat32_uninit (allocaBase 0 + 160#64) _) with [hbs_y1] as hu160
    iMod (bupd_nat32_uninit (allocaBase 0 + 192#64) _) with [hbs_y2] as hu192
    iDestruct (ctEq_alloca_rejoin (allocaBase 0)) with [hu0 hu40 hu80 hu120 hu160 hu192] as hAlloca
    v2_steps_flat
    iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
    iApply (VDec.V2.wpTerm_tailCall subtleBlackBoxU8CallSpec hchkT)
    iDestruct (subtleBlackBoxU8_fnSpecAt hbb_ok) with [#hctx] as #hbbFn
    iSplitL []
    · dsimp only [VDec.V2.symAddrOfSigs, edwardsCtEqMachCFG,
        List.getD, List.getElem?_cons_zero, Option.getD, AtomSep.ObjLink.LinkPlacement.targetBase]
      rw [show "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
        subtleBlackBoxU8Sym from rfl]
      iExact hbbFn
    iSplitL []; · dsimp only [subtleBlackBoxU8CallSpec, CallSpec.fn1]; iPureIntro
    iSplitL [hAlloca]
    · dsimp only [edwardsCtEqIR, VDec.IR.allocasUninit]
      iSplitL [hAlloca]; · iExact hAlloca
      iPureIntro
    · dsimp only [edwardsCtEqIR, VDec.V2.abiValsOfVals, VDec.IR.envGetList, VDec.IR.envGet, List.map,
        subtleBlackBoxU8CallSpec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD,
        VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
      iIntros retVals %hr
      iModIntro
      iSplitL []
      · iPureIntro
        simp only [BitVec.zero_or, hx1z2_p.2, hx2z1_p.2, hy1z2_p.2, hy2z1_p.2] at hr
        rw [hr, ct_eq_bb_and_combine, ed51Valid_ct_eq hVA hVB]
      · iFrame [hA hB]
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => ?_) hv2
  · dsimp only [edwardsCtEqSpec, edwardsCtEqCallSpec, CallSpec.fn2]
    rw [c2_readArgs]; exact Entails.rfl
  · dsimp only [edwardsCtEqSpec, edwardsCtEqCallSpec, CallSpec.fn2]
    rw [c_readRets1]; exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq
