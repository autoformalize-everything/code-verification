/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd -- proof-setup: allow-public-import
import GeneratedLean.VDec.ProjPointDoubleDecomp
import GeneratedLean.VDec.EdwardsAddAffineNielsDecomp
import GeneratedLean.VDec.EdwardsSubAffineNielsDecomp
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs

/-!
# Verification of Twisted Edwards `curve_models` (`EdwardsModels`)

Proves `proj_double_atom_ok`, `ed_add_affine_niels_atom_ok`, and `ed_sub_affine_niels_atom_ok`
via ProofLib V2 verified decompilation (`ProjPointDoubleDecomp`, `EdwardsAddAffineNielsDecomp`,
`EdwardsSubAffineNielsDecomp`), and exports the full `curve_models` surface in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add sepConj_assoc sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt abiCallOk_of_fnSpecAt_conseq)
open VerifiedLibraries.Common (EdPoint edAdd edSub)
open LibsignalBinary.Generated.Crypto (
  rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
  rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
  rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 bias16_0 bias16_k fe51Bytes fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props fe51MulSym fe51Pow2kSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51Pow2kSpec projDoubleSpec edAddAffineNielsSpec edSubAffineNielsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51Double projDouble_completed_valid edAddAffineNiels_completed_valid
  edSubAffineNiels_completed_valid ptsTo_proj51Bytes_eq ptsTo_affineNiels51Bytes_eq
  ptsTo_fe51Bytes_u128_eq bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  edAffineNielsCallOffsets fe51Add_comm lit_bias16_0
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  sret1_readArgs sret2_readArgs atomVeneersLoaded_of_offsets wpOps_call_fe51Mul wpOps_call_fe51Pow2k
  evalSimdThreeSame_add2d lit_bias16_k lit_mask51 zext64_19 zext64_trunc32_19 bv64_shl1_eq_add
  ptsTo_completed51_u64x20 completed51Uninit160_split16
  fe51Bytes_eq_u64x5 fe51_reclaim fe51_split_off fe51_join_off ab_slot_bnd ptr_off_bnd
)
open GeneratedLean.VDec.ProjPointDoubleDecomp (
  projPointDoubleMachCFG projPointDoubleHints projPointDoubleIR
  projPointDouble_decompiled projPointDouble_ir_0 projPointDouble_ir_1
)
open GeneratedLean.VDec.EdwardsAddAffineNielsDecomp (
  edwardsAddAffineNielsMachCFG edwardsAddAffineNielsHints edwardsAddAffineNielsIR
  edwardsAddAffineNiels_decompiled edwardsAddAffineNiels_ir_0 edwardsAddAffineNiels_ir_1
)
open GeneratedLean.VDec.EdwardsSubAffineNielsDecomp (
  edwardsSubAffineNielsMachCFG edwardsSubAffineNielsHints edwardsSubAffineNielsIR
  edwardsSubAffineNiels_decompiled edwardsSubAffineNiels_ir_0 edwardsSubAffineNiels_ir_1
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  completedAsProjective_valid completedAsExtended_valid edAsProjNiels_valid
)
export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  edProjNielsCallOffsets edAffineNielsCallOffsets
  ed_add_proj_niels_atom_ok ed_sub_proj_niels_atom_ok
)

@[expose] def projDoubleCallOffsets : List Nat := [0x30, 0x40, 0x50, 0xa4]

private abbrev projDoubleAtom :=
  rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
private abbrev addAffAtom :=
  rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
private abbrev subAffAtom :=
  rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom

/-! ## 1. Shared V2 Framing & Bitvector Helpers -/

private theorem bv64_bias0_add_dbl (x : BitVec 64) : bias16_0 + (x + x) = x + x + bias16_0 := by bv_omega
private theorem bv64_add_add_biask (x : BitVec 64) : x + (x + bias16_k) = x + x + bias16_k := by bv_omega

private theorem fe51_u128_split_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) := by
  refine Entails.of_eq ?_
  rw [ptsTo_fe51Bytes_u128_eq]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem fe51_u128_join_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := by
  refine Entails.of_eq ?_
  rw [ptsTo_fe51Bytes_u128_eq]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem ed51_split_xyz_t (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes64 pt.X.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 pt.X.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 pt.X.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 pt.X.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 pt.X.l4) ∗
       ptsTo (p + 40#64) dq (Arm64.leBytes64 pt.Y.l0) ∗ ptsTo (p + 48#64) dq (Arm64.leBytes64 pt.Y.l1) ∗
       ptsTo (p + 56#64) dq (Arm64.leBytes64 pt.Y.l2) ∗ ptsTo (p + 64#64) dq (Arm64.leBytes64 pt.Y.l3) ∗
       ptsTo (p + 72#64) dq (Arm64.leBytes64 pt.Y.l4) ∗
       ptsTo (p + 80#64) dq (Arm64.leBytes64 pt.Z.l0) ∗ ptsTo (p + 88#64) dq (Arm64.leBytes64 pt.Z.l1) ∗
       ptsTo (p + 96#64) dq (Arm64.leBytes64 pt.Z.l2) ∗ ptsTo (p + 104#64) dq (Arm64.leBytes64 pt.Z.l3) ∗
       ptsTo (p + 112#64) dq (Arm64.leBytes64 pt.Z.l4) ∗
       ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo]
  rw [fe51Bytes_eq_u64x5 p, fe51Bytes_eq_u64x5 (p + 40#64), fe51Bytes_eq_u64x5 (p + 80#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem projDouble_alloca_split (b : BitVec 64) :
    ptsToUninit b 216 ⊢
      ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 32 ∗ ptsToUninit (b + 152#64) 8 ∗ ptsToUninit (b + 160#64) 8 ∗
      ptsToUninit (b + 168#64) 40 ∗ ptsToUninit (b + 208#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (216 : Nat) = 40 + (40 + (40 + (32 + (8 + (8 + (40 + 8)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem projDouble_alloca_rejoin (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 8 ∗
      ptsToUninit (b + 168#64) 40 ∗ ptsToUninit (b + 208#64) 8 ⊢
    ptsToUninit b 216 := by
  refine Entails.of_eq ?_
  rw [show (216 : Nat) = 40 + (40 + (40 + (40 + (8 + (40 + 8))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem affNiels_alloca_split (b : BitVec 64) :
    ptsToUninit b 208 ⊢
      ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗ ptsToUninit (b + 32#64) 8 ∗
      ptsToUninit (b + 40#64) 16 ∗ ptsToUninit (b + 56#64) 16 ∗ ptsToUninit (b + 72#64) 8 ∗
      ptsToUninit (b + 80#64) 40 ∗ ptsToUninit (b + 120#64) 40 ∗
      ptsToUninit (b + 160#64) 40 ∗ ptsToUninit (b + 200#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (208 : Nat) = 16 + (16 + (8 + (16 + (16 + (8 + (40 + (40 + (40 + 8)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem affNiels_alloca_rejoin (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 40 ∗ ptsToUninit (b + 200#64) 8 ⊢
    ptsToUninit b 208 := by
  refine Entails.of_eq ?_
  rw [show (208 : Nat) = 40 + (40 + (40 + (40 + (40 + 8)))) from rfl]
  iterate 5 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

local macro "m_pow2k " dq:term:max haddr:ident hchk:ident hpow:ident hw:term:max hctx:ident
    " bnd " hbnd:term " frame " f0:ident f1:ident " => " res:ident hres_p:ident : tactic =>
  `(tactic| (
    iApply (wpOps_call_fe51Pow2k $dq 1 $haddr $hchk $hpow $hw)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact $hbnd
    iSplitL []; · iExact $hctx
    iFrame [$f0:ident $f1:ident]
    iIntros $res:ident %$hres_p $f0:ident $f1:ident))

local macro "m_mul " dq1:term:max dq2:term:max haddr:ident hchk:ident hmul:ident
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

/-! ## 2. `ProjectivePoint::double` (`proj_double_atom_ok`) -/

private def projDoubleCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (pt : Proj51Point) (P : EdPoint) : CallSpec :=
  CallSpec.sret1 (stackNeed := 416)
    (pre := fun sret x0 =>
      ⌜sret = outPtr ∧ x0 = inPtr ∧ Proj51Valid pt P ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ inPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo inPtr dqIn (proj51Bytes pt))
    (post := fun _ _ =>
      (AtomSep.sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (edAdd P P)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo inPtr dqIn (proj51Bytes pt))

theorem proj_double_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxPow2k : SepProp} [SepPersistent ctxPow2k]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (pt : Proj51Point) (P : EdPoint)
    (hPow2k : ∀ (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat),
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctxPow2k (fe51Pow2kSpec dst src dq fe k))
    (hven : ∀ off ∈ projDoubleCallOffsets,
      pl.veneerAt
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id)
      (CodeAtomLoaded
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
        pl ∗ ctxPow2k)
      (projDoubleSpec outPtr inPtr dqIn pt P) := by
  have hPowCtx : ∀ dst src dq fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) (CodeAtomLoaded projDoubleAtom pl ∗ ctxPow2k)
        (fe51Pow2kSpec dst src dq fe k) :=
    fun dst src dq fe k => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hPow2k dst src dq fe k)
  have hvenL : (CodeAtomLoaded projDoubleAtom pl ∗ ctxPow2k) ⊢ AtomSep.ABI.V2.AtomVeneersLoaded projDoubleAtom pl :=
    atomVeneersLoaded_of_offsets projDoubleCallOffsets (by decide) hven
  have hv2 : (CodeAtomLoaded projDoubleAtom pl ∗ ctxPow2k) ⊢
      FnSpecAt onExit (pl.atomAddr projDoubleAtom.id) (projDoubleCallSpec outPtr inPtr dqIn pt P) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      projDoubleAtom projPointDoubleMachCFG projPointDoubleHints projPointDoubleIR
      (projDoubleCallSpec outPtr inPtr dqIn pt P)
      96 (sepConj_elim_left _ _) hvenL projPointDouble_decompiled ?_
      (hstack := by dsimp only [projDoubleCallSpec, CallSpec.sret1, CallSig.sret, projPointDoubleHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [projDoubleCallSpec, CallSpec.sret1]; decide)
    dsimp only [projDoubleCallSpec]
    v2_start as [#hctx [[%hp [hout hin]] halloca]]
    rcases hp with ⟨rfl, rfl, hpt, _hout_bnd, hin_bnd⟩
    have hab216 : (allocaBase 0).toNat + 216 ≤ Arm64.USER_VA_LIMIT := (hab 0 216 rfl).2
    have hchkP : (VDec.V2.CallCfg.ofFn pl projPointDoubleMachCFG projPointDoubleHints 96 .sysv).checkCall
        (some 0) 3 0 (CallSig.sret 2 96 .sysv) false
        ((VDec.V2.CallCfg.ofFn pl projPointDoubleMachCFG projPointDoubleHints 96 .sysv).symSimdSig 0).1 0 = true := by
      dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl
    have haddrP : (VDec.V2.CallCfg.ofFn pl projPointDoubleMachCFG projPointDoubleHints 96 .sysv).symAddr 0 =
        pl.symAddr fe51Pow2kSym := rfl
    iDestruct (projDouble_alloca_split (allocaBase 0)) with [halloca] as
      [hXX [hYY [hZZ [ha120 [ha152 [ha160 [hB ha208]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_proj51Bytes_eq a1 dqIn pt)) with [hin] as [hX [hY hZ]]
    v2_enter_blk projPointDouble_ir_0
    v2_steps_flat
    m_pow2k dqIn haddrP hchkP hPowCtx hpt.1.1.toWide hctx
      bnd ⟨rfl, by simpa using ab_slot_bnd hab216 (off := 0) (sz := 40),
        by simpa using ptr_off_bnd hin_bnd (off := 0) (sz := 40)⟩
      frame hXX hX => XX hXX_p
    v2_steps_flat
    m_pow2k dqIn haddrP hchkP hPowCtx hpt.1.2.1.toWide hctx
      bnd ⟨rfl, ab_slot_bnd hab216 (off := 40) (sz := 40),
        ptr_off_bnd hin_bnd (off := 40) (sz := 40)⟩
      frame hYY hY => YY hYY_p
    v2_steps_flat
    m_pow2k dqIn haddrP hchkP hPowCtx hpt.1.2.2.toWide hctx
      bnd ⟨rfl, ab_slot_bnd hab216 (off := 80) (sz := 40),
        ptr_off_bnd hin_bnd (off := 80) (sz := 40)⟩
      frame hZZ hZ => ZZ hZZ_p
    have hX_sp := ptsTo_fe51Bytes_u128_eq a1 dqIn pt.X
    dsimp only [AtomSep.ptsToU128, AtomSep.ptsToU64] at hX_sp
    iDestruct (fe51_split_off (allocaBase 0) 80 ZZ) with [hZZ] as [hzz0 [hzz1 [hzz2 [hzz3 hzz4]]]]
    iDestruct (Entails.of_eq hX_sp) with [hX] as [hxq0 [hxq1 hx4]]
    iDestruct (fe51_u128_split_off a1 40 dqIn pt.Y) with [hY] as [hyq0 [hyq1 hy4]]
    v2_steps_flat
    simp only [evalSimdThreeSame_add2d]
    have h120_ent := fe51_u128_join_off (allocaBase 0) 120 .full (fe51Add pt.Y pt.X)
    conv at h120_ent => lhs; dsimp only [fe51Add]
    iDestruct (h120_ent) with [ha120_0 ha120_1 ha152] as hYpX
    iDestruct (fe51_join_off (allocaBase 0) 80 ZZ) with [hzz0 hzz1 hzz2 hzz3 hzz4] as hZZ
    iDestruct (Entails.of_eq hX_sp.symm) with [hxq0 hxq1 hx4] as hX
    iDestruct (fe51_u128_join_off a1 40 dqIn pt.Y) with [hyq0 hyq1 hy4] as hY
    iDestruct (Entails.of_eq (ptsTo_proj51Bytes_eq a1 dqIn pt).symm) with [hX hY hZ] as hIn
    m_pow2k .full haddrP hchkP hPowCtx (fe51Add_wide_of_tight hpt.1.2.1 hpt.1.1).1 hctx
      bnd ⟨rfl, ab_slot_bnd hab216 (off := 168) (sz := 40),
        ab_slot_bnd hab216 (off := 120) (sz := 40)⟩
      frame hB hYpX => B hB_p
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full XX)) with [hXX] as
      [hxx0 [hxx1 [hxx2 [hxx3 hxx4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 40 YY) with [hYY] as [hyy0 [hyy1 [hyy2 [hyy3 hyy4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 168 B) with [hB] as [hb0 [hb1 [hb2 [hb3 hb4]]]]
    iDestruct (completed51Uninit160_split16 a0) with [hout] as
      [hs0 [hs16 [hs32 [hs48 [hs64 [hs80 [hs96 [hs112 [hs128 hs144]]]]]]]]]
    v2_steps_flat; v2_jump_fast
    v2_enter_blk projPointDouble_ir_1
    v2_steps_flat
    let outC : Completed51Point :=
      ⟨fe51Sub B (fe51Add XX YY), fe51Add XX YY, fe51Sub YY XX, fe51Sub (fe51Double ZZ) (fe51Sub YY XX)⟩
    have hout_ent := Entails.of_eq (ptsTo_completed51_u64x20 a0 .full outC).symm
    conv at hout_ent => lhs; dsimp only [outC, fe51Add, fe51Sub, fe51Double, Field51Base.fe51WeakReduce]
    conv at hout_ent => lhs; simp only [bv64_shl1_eq_add]
    subst_vars
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, zext64_19, bv64_shl1_eq_add,
      bv64_sub_add_eq, bv64_zext32_trunc32_shr51, BitVec.add_assoc]
    simp only [bv64_bias0_add_dbl, bv64_add_add_biask]
    iDestruct (hout_ent) with
      [hs0_0 hs0_1 hs16_0 hs16_1 hs32_0 hs32_1 hs48_0 hs48_1 hs64_0 hs64_1
       hs80_0 hs80_1 hs96_0 hs96_1 hs112_0 hs112_1 hs128_0 hs128_1 hs144_0 hs144_1] as hOut
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full XX).symm) with
      [hxx0 hxx1 hxx2 hxx3 hxx4] as hXX
    iDestruct (fe51_join_off (allocaBase 0) 40 YY) with [hyy0 hyy1 hyy2 hyy3 hyy4] as hYY
    iDestruct (fe51_join_off (allocaBase 0) 168 B) with [hb0 hb1 hb2 hb3 hb4] as hB
    iMod (fe51_reclaim (allocaBase 0) XX) with [hXX] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) YY) with [hYY] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 80#64) ZZ) with [hZZ] as hu80
    iMod (fe51_reclaim (allocaBase 0 + 120#64) (fe51Add pt.Y pt.X)) with [hYpX] as hu120
    iMod (fe51_reclaim (allocaBase 0 + 168#64) B) with [hB] as hu168
    iDestruct (projDouble_alloca_rejoin (allocaBase 0)) with [hu0 hu40 hu80 hu120 ha160 hu168 ha208] as hAlloca
    wp_ret
    iExists outC
    iSplitL []
    · iPureIntro
      exact projDouble_completed_valid hpt hXX_p.1 hYY_p.1 hZZ_p.1 hB_p.1 hXX_p.2 hYY_p.2 hZZ_p.2 hB_p.2
    iExact hOut
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [projDoubleSpec, projDoubleCallSpec, CallSpec.sret1]
  rw [sret1_readArgs]; exact Entails.rfl

/-! ## 3. `<&EdwardsPoint as Add/Sub<&AffineNielsPoint>>` -/

private def edAffineNielsCallSpec (op : EdPoint → EdPoint → EdPoint)
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) : CallSpec :=
  CallSpec.sret2 (stackNeed := 528)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ x1 = otherPtr ∧
        Ed51Valid pt P ∧ AffineNiels51Valid n Q ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (affineNiels51Bytes n))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (op P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (affineNiels51Bytes n))

local macro "aff_niels_proof " mcfg:ident hints:ident ir0:ident ir1:ident
    a0:ident a1:ident a2:ident allocaBase:ident hab:ident
    hctx:ident hp:ident hout:ident hself:ident hother:ident halloca:ident
    pl:ident dqSelf:ident dqOther:ident pt:ident n:ident hMulCtx:ident
    isSub:num validThm:ident : tactic => do
  let mk (s : String) := Lean.mkIdent (Lean.Name.mkSimple s)
  let (ha0_0, ha0_1, ha16_0, ha16_1) := (mk "ha0_0", mk "ha0_1", mk "ha16_0", mk "ha16_1")
  let (ha40_0, ha40_1, ha56_0, ha56_1) := (mk "ha40_0", mk "ha40_1", mk "ha56_0", mk "ha56_1")
  let (hs0, hs16, hs32, hs48, hs64, hs80, hs96, hs112, hs128, hs144) :=
    (mk "hs0", mk "hs16", mk "hs32", mk "hs48", mk "hs64",
     mk "hs80", mk "hs96", mk "hs112", mk "hs128", mk "hs144")
  let (hs0_0, hs0_1, hs16_0, hs16_1, hs32_0, hs32_1, hs48_0, hs48_1, hs64_0, hs64_1) :=
    (mk "hs0_0", mk "hs0_1", mk "hs16_0", mk "hs16_1", mk "hs32_0", mk "hs32_1",
     mk "hs48_0", mk "hs48_1", mk "hs64_0", mk "hs64_1")
  let (hs80_0, hs80_1, hs96_0, hs96_1, hs112_0, hs112_1, hs128_0, hs128_1, hs144_0, hs144_1) :=
    (mk "hs80_0", mk "hs80_1", mk "hs96_0", mk "hs96_1", mk "hs112_0", mk "hs112_1",
     mk "hs128_0", mk "hs128_1", mk "hs144_0", mk "hs144_1")
  let (ha0, ha16, ha40, ha56) := (mk "ha0", mk "ha16", mk "ha40", mk "ha56")
  let (hn1, hn2, b1, b2, w1, w2, outZ, outT) ←
    if isSub.getNat == 0 then
      pure (mk "hnYpX", mk "hnYmX",
        ← `(by simpa using ptr_off_bnd hother_bnd (off := 0) (sz := 40)),
        ← `(ptr_off_bnd hother_bnd (off := 40) (sz := 40)),
        ← `(hn.1.1.toWide), ← `(hn.1.2.1.toWide),
        ← `(fe51Add Txy2d (fe51Double ($pt).Z)), ← `(fe51Sub (fe51Double ($pt).Z) Txy2d))
    else
      pure (mk "hnYmX", mk "hnYpX",
        ← `(ptr_off_bnd hother_bnd (off := 40) (sz := 40)),
        ← `(by simpa using ptr_off_bnd hother_bnd (off := 0) (sz := 40)),
        ← `(hn.1.2.1.toWide), ← `(hn.1.1.toWide),
        ← `(fe51Sub (fe51Double ($pt).Z) Txy2d), ← `(fe51Add Txy2d (fe51Double ($pt).Z)))
  let (hnYpX, hnYmX) := (mk "hnYpX", mk "hnYmX")
  `(tactic| (
    obtain ⟨ha0_e, ha1_e, ha2_e, hpt, hn, _hout_bnd, hself_bnd, hother_bnd⟩ := $hp
    subst ha0_e ha1_e ha2_e
    have hab208 : ($allocaBase 0).toNat + 208 ≤ Arm64.USER_VA_LIMIT := ($hab 0 208 rfl).2
    have hchkM : (VDec.V2.CallCfg.ofFn $pl $mcfg $hints 224 .sysv).checkCall (some 0) 3 0
        (CallSig.sret 2 224 .sysv) false
        ((VDec.V2.CallCfg.ofFn $pl $mcfg $hints 224 .sysv).symSimdSig 0).1 0 = true := by
      dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl
    have haddrM : (VDec.V2.CallCfg.ofFn $pl $mcfg $hints 224 .sysv).symAddr 0 =
      ($pl).symAddr fe51MulSym := rfl
    iDestruct (affNiels_alloca_split ($allocaBase 0)) with [$halloca:ident] as
      [$ha0:ident [$ha16:ident [ha32 [$ha40:ident [$ha56:ident [ha72 [ha80 [ha120 [ha160 ha200]]]]]]]]]
    iDestruct (Entails.of_eq (ed51_split_xyz_t $a1 $dqSelf $pt)) with [$hself:ident] as
      [hx0 [hx1 [hx2 [hx3 [hx4 [hy0 [hy1 [hy2 [hy3 [hy4 [hz0 [hz1 [hz2 [hz3 [hz4 ht]]]]]]]]]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_affineNiels51Bytes_eq $a2 $dqOther $n)) with [$hother:ident] as
      [$hnYpX:ident [$hnYmX:ident hnXy2d]]
    v2_enter_blk $ir0
    v2_steps_flat
    have hadd_eq := Entails.of_eq (fe51Bytes_eq_u64x5 ($allocaBase 0) .full (fe51Add ($pt).X ($pt).Y)).symm
    have hsub_ent := fe51_join_off ($allocaBase 0) 40 (fe51Sub ($pt).Y ($pt).X)
    conv at hadd_eq => lhs; dsimp only [fe51Add]
    conv at hsub_ent => lhs; dsimp only [fe51Sub, Field51Base.fe51WeakReduce]
    subst_vars
    simp only [lit_bias16_k, lit_mask51, zext64_19, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hadd_eq) with [$ha0_0:ident $ha0_1:ident $ha16_0:ident $ha16_1:ident ha32] as hXpY
    iDestruct (hsub_ent) with [$ha40_0:ident $ha40_1:ident $ha56_0:ident $ha56_1:ident ha72] as hYmX
    m_mul .full $dqOther haddrM hchkM $hMulCtx
      (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 $w1 $hctx
      bnd ⟨ab_slot_bnd hab208 (off := 80) (sz := 40),
        by simpa using ab_slot_bnd hab208 (off := 0) (sz := 40), $b1⟩
      frame ha80 hXpY $hn1 => A hA_p
    v2_steps_flat
    m_mul .full $dqOther haddrM hchkM $hMulCtx
      (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide $w2 $hctx
      bnd ⟨ab_slot_bnd hab208 (off := 120) (sz := 40), ab_slot_bnd hab208 (off := 40) (sz := 40), $b2⟩
      frame ha120 hYmX $hn2 => B hB_p
    v2_steps_flat
    m_mul $dqSelf $dqOther haddrM hchkM $hMulCtx hpt.1.2.2.2.toWide hn.1.2.2.toWide $hctx
      bnd ⟨ab_slot_bnd hab208 (off := 160) (sz := 40), ptr_off_bnd hself_bnd (off := 120) (sz := 40),
        ptr_off_bnd hother_bnd (off := 80) (sz := 40)⟩
      frame ha160 ht hnXy2d => Txy2d hTxy2d_p
    iDestruct (Entails.of_eq (ptsTo_affineNiels51Bytes_eq $a2 $dqOther $n).symm) with
      [$hnYpX:ident $hnYmX:ident hnXy2d] as hOther
    iDestruct (fe51_split_off ($allocaBase 0) 80 A) with [ha80] as [ha_0 [ha_1 [ha_2 [ha_3 ha_4]]]]
    iDestruct (fe51_split_off ($allocaBase 0) 120 B) with [ha120] as [hb_0 [hb_1 [hb_2 [hb_3 hb_4]]]]
    iDestruct (fe51_split_off ($allocaBase 0) 160 Txy2d) with [ha160] as [htt0 [htt1 [htt2 [htt3 htt4]]]]
    iDestruct (completed51Uninit160_split16 $a0) with [$hout:ident] as
      [$hs0:ident [$hs16:ident [$hs32:ident [$hs48:ident [$hs64:ident
        [$hs80:ident [$hs96:ident [$hs112:ident [$hs128:ident $hs144:ident]]]]]]]]]
    v2_steps_flat; v2_jump_fast
    v2_enter_blk $ir1
    v2_steps_flat
    let outC : Completed51Point := ⟨fe51Sub A B, fe51Add B A, $outZ, $outT⟩
    have hout_ent := Entails.of_eq (ptsTo_completed51_u64x20 $a0 .full outC).symm
    conv at hout_ent => lhs; dsimp only [outC, fe51Add, fe51Sub, fe51Double, Field51Base.fe51WeakReduce]
    subst_vars
    set_option linter.unusedSimpArgs false in
    simp only [lit_mask51, zext64_19, zext64_trunc32_19, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hout_ent) with
      [$hs0_0:ident $hs0_1:ident $hs16_0:ident $hs16_1:ident $hs32_0:ident $hs32_1:ident
       $hs48_0:ident $hs48_1:ident $hs64_0:ident $hs64_1:ident $hs80_0:ident $hs80_1:ident
       $hs96_0:ident $hs96_1:ident $hs112_0:ident $hs112_1:ident $hs128_0:ident $hs128_1:ident
       $hs144_0:ident $hs144_1:ident] as hOut
    iDestruct (Entails.of_eq (ed51_split_xyz_t $a1 $dqSelf $pt).symm) with
      [hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4 hz0 hz1 hz2 hz3 hz4 ht] as hSelf
    iDestruct (fe51_join_off ($allocaBase 0) 80 A) with [ha_0 ha_1 ha_2 ha_3 ha_4] as ha80
    iDestruct (fe51_join_off ($allocaBase 0) 120 B) with [hb_0 hb_1 hb_2 hb_3 hb_4] as ha120
    iDestruct (fe51_join_off ($allocaBase 0) 160 Txy2d) with [htt0 htt1 htt2 htt3 htt4] as ha160
    iMod (fe51_reclaim ($allocaBase 0) (fe51Add ($pt).X ($pt).Y)) with [hXpY] as hu0
    iMod (fe51_reclaim ($allocaBase 0 + 40#64) (fe51Sub ($pt).Y ($pt).X)) with [hYmX] as hu40
    iMod (fe51_reclaim ($allocaBase 0 + 80#64) A) with [ha80] as hu80
    iMod (fe51_reclaim ($allocaBase 0 + 120#64) B) with [ha120] as hu120
    iMod (fe51_reclaim ($allocaBase 0 + 160#64) Txy2d) with [ha160] as hu160
    iDestruct (affNiels_alloca_rejoin ($allocaBase 0)) with [hu0 hu40 hu80 hu120 hu160 ha200] as hAlloca
    wp_ret
    iExists outC
    iSplitL []
    · iPureIntro; dsimp only [outC]; rw [fe51Add_comm Txy2d (fe51Double ($pt).Z)]
      exact $validThm hpt hn hA_p.1 hB_p.1 hTxy2d_p.1 hA_p.2 hB_p.2 hTxy2d_p.2
    iExact hOut))

theorem ed_add_affine_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edAffineNielsCallOffsets,
      pl.veneerAt
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id)
      (CodeAtomLoaded
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
        pl ∗ ctxMul)
      (edAddAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hMulCtx : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded addAffAtom pl ∗ ctxMul)
        (fe51MulSpec dst pA pB dA dB a b) :=
    fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hvenL : (CodeAtomLoaded addAffAtom pl ∗ ctxMul) ⊢ AtomSep.ABI.V2.AtomVeneersLoaded addAffAtom pl :=
    atomVeneersLoaded_of_offsets edAffineNielsCallOffsets (by decide) hven
  have hv2 : (CodeAtomLoaded addAffAtom pl ∗ ctxMul) ⊢ FnSpecAt onExit (pl.atomAddr addAffAtom.id)
      (edAffineNielsCallSpec edAdd outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack addAffAtom
      edwardsAddAffineNielsMachCFG edwardsAddAffineNielsHints edwardsAddAffineNielsIR
      (edAffineNielsCallSpec edAdd outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
      224 (sepConj_elim_left _ _) hvenL edwardsAddAffineNiels_decompiled ?_
      (hstack := by dsimp only [edAffineNielsCallSpec, CallSpec.sret2, CallSig.sret, edwardsAddAffineNielsHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [edAffineNielsCallSpec, CallSpec.sret2]; decide)
    dsimp only [edAffineNielsCallSpec]
    v2_start as [#hctx [[%hp [hout [hself hother]]] halloca]]
    aff_niels_proof edwardsAddAffineNielsMachCFG edwardsAddAffineNielsHints
      edwardsAddAffineNiels_ir_0 edwardsAddAffineNiels_ir_1
      a0 a1 a2 allocaBase hab hctx hp hout hself hother halloca
      pl dqSelf dqOther pt n hMulCtx 0 edAddAffineNiels_completed_valid
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edAddAffineNielsSpec, edAffineNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

theorem ed_sub_affine_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edAffineNielsCallOffsets,
      pl.veneerAt
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id)
      (CodeAtomLoaded
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
        pl ∗ ctxMul)
      (edSubAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hMulCtx : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded subAffAtom pl ∗ ctxMul)
        (fe51MulSpec dst pA pB dA dB a b) :=
    fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hvenL : (CodeAtomLoaded subAffAtom pl ∗ ctxMul) ⊢ AtomSep.ABI.V2.AtomVeneersLoaded subAffAtom pl :=
    atomVeneersLoaded_of_offsets edAffineNielsCallOffsets (by decide) hven
  have hv2 : (CodeAtomLoaded subAffAtom pl ∗ ctxMul) ⊢ FnSpecAt onExit (pl.atomAddr subAffAtom.id)
      (edAffineNielsCallSpec edSub outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack subAffAtom
      edwardsSubAffineNielsMachCFG edwardsSubAffineNielsHints edwardsSubAffineNielsIR
      (edAffineNielsCallSpec edSub outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
      224 (sepConj_elim_left _ _) hvenL edwardsSubAffineNiels_decompiled ?_
      (hstack := by dsimp only [edAffineNielsCallSpec, CallSpec.sret2, CallSig.sret, edwardsSubAffineNielsHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [edAffineNielsCallSpec, CallSpec.sret2]; decide)
    dsimp only [edAffineNielsCallSpec]
    v2_start as [#hctx [[%hp [hout [hself hother]]] halloca]]
    aff_niels_proof edwardsSubAffineNielsMachCFG edwardsSubAffineNielsHints
      edwardsSubAffineNiels_ir_0 edwardsSubAffineNiels_ir_1
      a0 a1 a2 allocaBase hab hctx hp hout hself hother halloca
      pl dqSelf dqOther pt n hMulCtx 1 edSubAffineNiels_completed_valid
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edSubAffineNielsSpec, edAffineNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels
