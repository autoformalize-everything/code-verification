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
import GeneratedLean.VDec.EdwardsAddProjNielsDecomp
import GeneratedLean.VDec.EdwardsSubProjNielsDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2

/-!
# Verification of Twisted Edwards Projective Niels `add` & `sub` (`EdwardsModelsAdd`)

Proves shared curve-model helpers and `0-sorry` `AbiCallOk` contracts via ProofLib V2 verified
decompilation (`EdwardsAddProjNielsDecomp`, `EdwardsSubProjNielsDecomp`) for:
1. `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add` (`ed_add_proj_niels_atom_ok`), and
2. `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub` (`ed_sub_proj_niels_atom_ok`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add sepConj_assoc sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Common (EdPoint edAdd edSub)
open LibsignalBinary.Generated.Crypto (
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edAddProjNielsSpec edSubProjNielsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51Double edAddProjNiels_completed_valid edSubProjNiels_completed_valid
  ptsTo_projNiels51Bytes_eq bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51Bytes_eq_u64x5 fe51_split_off fe51_join_off fe51_reclaim ab_slot_bnd ptr_off_bnd
  atomVeneersLoaded_of_offsets sret2_readArgs wpOps_call_fe51Mul
  zext64_19 ptsTo_completed51_u64x20 completed51Uninit160_split16
)
open GeneratedLean.VDec.EdwardsAddProjNielsDecomp (
  edwardsAddProjNielsMachCFG edwardsAddProjNielsHints edwardsAddProjNielsIR
  edwardsAddProjNiels_decompiled edwardsAddProjNiels_ir_0 edwardsAddProjNiels_ir_1
)
open GeneratedLean.VDec.EdwardsSubProjNielsDecomp (
  edwardsSubProjNielsMachCFG edwardsSubProjNielsHints edwardsSubProjNielsIR
  edwardsSubProjNiels_decompiled edwardsSubProjNiels_ir_0 edwardsSubProjNiels_ir_1
)

/-! ## 1. Shared Call-Site Offset Lists & Helpers -/

@[expose] def edProjNielsCallOffsets : List Nat := [0xe0, 0xf0, 0x100, 0x110]

@[expose] def edAffineNielsCallOffsets : List Nat := [0xe0, 0xf0, 0x100]

theorem fe51Add_comm (a b : Fe51) : fe51Add a b = fe51Add b a := by
  dsimp only [fe51Add]; congr 1 <;> exact BitVec.add_comm _ _

theorem zext64_trunc32_19 : BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := rfl
theorem lit_bias16_0 : (36028797018963664#64 : BitVec 64) = bias16_0 := rfl
theorem lit_bias16_k : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
theorem lit_mask51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl

private abbrev addProjAtom :=
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom

private abbrev subProjAtom :=
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom

private def edProjNielsCallSpec (op : EdPoint → EdPoint → EdPoint)
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint) : CallSpec :=
  CallSpec.sret2 (stackNeed := 576)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ x1 = otherPtr ∧
        Ed51Valid pt P ∧ ProjNiels51Valid n Q ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (op P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n))

private theorem ed51_split_xy_zt (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes64 pt.X.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 pt.X.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 pt.X.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 pt.X.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 pt.X.l4) ∗
       ptsTo (p + 40#64) dq (Arm64.leBytes64 pt.Y.l0) ∗ ptsTo (p + 48#64) dq (Arm64.leBytes64 pt.Y.l1) ∗
       ptsTo (p + 56#64) dq (Arm64.leBytes64 pt.Y.l2) ∗ ptsTo (p + 64#64) dq (Arm64.leBytes64 pt.Y.l3) ∗
       ptsTo (p + 72#64) dq (Arm64.leBytes64 pt.Y.l4) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo]
  rw [fe51Bytes_eq_u64x5 p, fe51Bytes_eq_u64x5 (p + 40#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem projNiels_alloca_split (p : BitVec 64) :
    ptsToUninit p 248 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8 ∗
      ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗
      ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40 ∗
      ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗ ptsToUninit (p + 240#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (248 : Nat) = 16 + (16 + (8 + (16 + (16 + (8 + (40 + (40 + (40 + (40 + 8))))))))) from rfl]
  iterate 10 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem projNiels_alloca_rejoin (p : BitVec 64) :
    ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
    ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗
    ptsToUninit (p + 240#64) 8 ⊢ ptsToUninit p 248 := by
  refine Entails.of_eq ?_
  rw [show (248 : Nat) = 40 + (40 + (40 + (40 + (40 + (40 + 8))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

local macro "proj_mul " dq1:term:max dq2:term:max haddr:ident hchk:ident hmul:ident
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

local macro "proj_niels_proof " mcfg:ident hints:ident ir0:ident ir1:ident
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
        ← `(EdwardsDefs.Fe51Med.toWide hn.1.1), ← `(EdwardsDefs.Fe51Med.toWide hn.1.2.1),
        ← `(fe51Add TT2d (fe51Double ZZ)), ← `(fe51Sub (fe51Double ZZ) TT2d))
    else
      pure (mk "hnYmX", mk "hnYpX",
        ← `(ptr_off_bnd hother_bnd (off := 40) (sz := 40)),
        ← `(by simpa using ptr_off_bnd hother_bnd (off := 0) (sz := 40)),
        ← `(EdwardsDefs.Fe51Med.toWide hn.1.2.1), ← `(EdwardsDefs.Fe51Med.toWide hn.1.1),
        ← `(fe51Sub (fe51Double ZZ) TT2d), ← `(fe51Add TT2d (fe51Double ZZ)))
  let (hnYpX, hnYmX) := (mk "hnYpX", mk "hnYmX")
  `(tactic| (
    obtain ⟨ha0_e, ha1_e, ha2_e, hpt, hn, _hout_bnd, hself_bnd, hother_bnd⟩ := $hp
    subst ha0_e ha1_e ha2_e
    have hab248 : ($allocaBase 0).toNat + 248 ≤ Arm64.USER_VA_LIMIT := ($hab 0 248 rfl).2
    have hchkM : (VDec.V2.CallCfg.ofFn $pl $mcfg $hints 224 .sysv).checkCall (some 0) 3 0
        (CallSig.sret 2 224 .sysv) false
        ((VDec.V2.CallCfg.ofFn $pl $mcfg $hints 224 .sysv).symSimdSig 0).1 0 = true := by
      dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl
    have haddrM : (VDec.V2.CallCfg.ofFn $pl $mcfg $hints 224 .sysv).symAddr 0 =
      ($pl).symAddr fe51MulSym := rfl
    iDestruct (projNiels_alloca_split ($allocaBase 0)) with [$halloca:ident] as
      [$ha0:ident [$ha16:ident [ha32 [$ha40:ident [$ha56:ident [ha72 [ha80 [ha120 [ha160 [ha200 ha240]]]]]]]]]]
    iDestruct (Entails.of_eq (ed51_split_xy_zt $a1 $dqSelf $pt)) with [$hself:ident] as
      [hx0 [hx1 [hx2 [hx3 [hx4 [hy0 [hy1 [hy2 [hy3 [hy4 [hz ht]]]]]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_projNiels51Bytes_eq $a2 $dqOther $n)) with [$hother:ident] as
      [$hnYpX:ident [$hnYmX:ident [hnZ hnT2d]]]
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
    proj_mul .full $dqOther haddrM hchkM $hMulCtx
      (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 $w1 $hctx
      bnd ⟨ab_slot_bnd hab248 (off := 80) (sz := 40),
        by simpa using ab_slot_bnd hab248 (off := 0) (sz := 40), $b1⟩
      frame ha80 hXpY $hn1 => A hA_p
    v2_steps_flat
    proj_mul .full $dqOther haddrM hchkM $hMulCtx
      (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide $w2 $hctx
      bnd ⟨ab_slot_bnd hab248 (off := 120) (sz := 40), ab_slot_bnd hab248 (off := 40) (sz := 40), $b2⟩
      frame ha120 hYmX $hn2 => B hB_p
    v2_steps_flat
    proj_mul $dqSelf $dqOther haddrM hchkM $hMulCtx hpt.1.2.2.2.toWide hn.1.2.2.2.toWide $hctx
      bnd ⟨ab_slot_bnd hab248 (off := 160) (sz := 40), ptr_off_bnd hself_bnd (off := 120) (sz := 40),
        ptr_off_bnd hother_bnd (off := 120) (sz := 40)⟩
      frame ha160 ht hnT2d => TT2d hTT2d_p
    v2_steps_flat
    proj_mul $dqSelf $dqOther haddrM hchkM $hMulCtx hpt.1.2.2.1.toWide hn.1.2.2.1.toWide $hctx
      bnd ⟨ab_slot_bnd hab248 (off := 200) (sz := 40), ptr_off_bnd hself_bnd (off := 80) (sz := 40),
        ptr_off_bnd hother_bnd (off := 80) (sz := 40)⟩
      frame ha200 hz hnZ => ZZ hZZ_p
    iDestruct (Entails.of_eq (ed51_split_xy_zt $a1 $dqSelf $pt).symm) with
      [hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4 hz ht] as hSelf
    iDestruct (Entails.of_eq (ptsTo_projNiels51Bytes_eq $a2 $dqOther $n).symm) with
      [$hnYpX:ident $hnYmX:ident hnZ hnT2d] as hOther
    iDestruct (fe51_split_off ($allocaBase 0) 80 A) with [ha80] as [ha_0 [ha_1 [ha_2 [ha_3 ha_4]]]]
    iDestruct (fe51_split_off ($allocaBase 0) 120 B) with [ha120] as [hb_0 [hb_1 [hb_2 [hb_3 hb_4]]]]
    iDestruct (fe51_split_off ($allocaBase 0) 160 TT2d) with [ha160] as [htt0 [htt1 [htt2 [htt3 htt4]]]]
    iDestruct (fe51_split_off ($allocaBase 0) 200 ZZ) with [ha200] as [hzz0 [hzz1 [hzz2 [hzz3 hzz4]]]]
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
    simp only [lit_mask51, zext64_19, zext64_trunc32_19, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hout_ent) with
      [$hs0_0:ident $hs0_1:ident $hs16_0:ident $hs16_1:ident $hs32_0:ident $hs32_1:ident
       $hs48_0:ident $hs48_1:ident $hs64_0:ident $hs64_1:ident $hs80_0:ident $hs80_1:ident
       $hs96_0:ident $hs96_1:ident $hs112_0:ident $hs112_1:ident $hs128_0:ident $hs128_1:ident
       $hs144_0:ident $hs144_1:ident] as hOut
    iDestruct (fe51_join_off ($allocaBase 0) 80 A) with [ha_0 ha_1 ha_2 ha_3 ha_4] as ha80
    iDestruct (fe51_join_off ($allocaBase 0) 120 B) with [hb_0 hb_1 hb_2 hb_3 hb_4] as ha120
    iDestruct (fe51_join_off ($allocaBase 0) 160 TT2d) with [htt0 htt1 htt2 htt3 htt4] as ha160
    iDestruct (fe51_join_off ($allocaBase 0) 200 ZZ) with [hzz0 hzz1 hzz2 hzz3 hzz4] as ha200
    iMod (fe51_reclaim ($allocaBase 0) (fe51Add ($pt).X ($pt).Y)) with [hXpY] as hu0
    iMod (fe51_reclaim ($allocaBase 0 + 40#64) (fe51Sub ($pt).Y ($pt).X)) with [hYmX] as hu40
    iMod (fe51_reclaim ($allocaBase 0 + 80#64) A) with [ha80] as hu80
    iMod (fe51_reclaim ($allocaBase 0 + 120#64) B) with [ha120] as hu120
    iMod (fe51_reclaim ($allocaBase 0 + 160#64) TT2d) with [ha160] as hu160
    iMod (fe51_reclaim ($allocaBase 0 + 200#64) ZZ) with [ha200] as hu200
    iDestruct (projNiels_alloca_rejoin ($allocaBase 0)) with
      [hu0 hu40 hu80 hu120 hu160 hu200 ha240] as hAlloca
    wp_ret
    iExists outC
    iSplitL []
    · iPureIntro; dsimp only [outC]; rw [fe51Add_comm TT2d (fe51Double ZZ)]
      exact $validThm hpt hn hA_p.1 hB_p.1 hTT2d_p.1 hZZ_p.1 hA_p.2 hB_p.2 hTT2d_p.2 hZZ_p.2
    iExact hOut))

/-! ## 2. `<&EdwardsPoint as Add/Sub<&ProjectiveNielsPoint>>` -/

theorem ed_add_proj_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edProjNielsCallOffsets,
      pl.veneerAt
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id)
      (CodeAtomLoaded
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
        pl ∗ ctxMul)
      (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hvenL : (CodeAtomLoaded addProjAtom pl ∗ ctxMul) ⊢ AtomVeneersLoaded addProjAtom pl :=
    atomVeneersLoaded_of_offsets edProjNielsCallOffsets (by decide) hven
  have hMulCtx : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded addProjAtom pl ∗ ctxMul)
        (fe51MulSpec dst pA pB dA dB a b) :=
    fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hv2 : (CodeAtomLoaded addProjAtom pl ∗ ctxMul) ⊢ FnSpecAt onExit (pl.atomAddr addProjAtom.id)
      (edProjNielsCallSpec edAdd outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack addProjAtom
      edwardsAddProjNielsMachCFG edwardsAddProjNielsHints edwardsAddProjNielsIR
      (edProjNielsCallSpec edAdd outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
      224 (sepConj_elim_left _ _) hvenL edwardsAddProjNiels_decompiled ?_
      (hstack := by dsimp only [edProjNielsCallSpec, CallSpec.sret2, CallSig.sret, edwardsAddProjNielsHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [edProjNielsCallSpec, CallSpec.sret2]; decide)
    dsimp only [edProjNielsCallSpec]
    v2_start as [#hctx [[%hp [hout [hself hother]]] halloca]]
    proj_niels_proof edwardsAddProjNielsMachCFG edwardsAddProjNielsHints
      edwardsAddProjNiels_ir_0 edwardsAddProjNiels_ir_1
      a0 a1 a2 allocaBase hab hctx hp hout hself hother halloca
      pl dqSelf dqOther pt n hMulCtx 0 edAddProjNiels_completed_valid
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edAddProjNielsSpec, edProjNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

theorem ed_sub_proj_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edProjNielsCallOffsets,
      pl.veneerAt
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id)
      (CodeAtomLoaded
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
        pl ∗ ctxMul)
      (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hvenL : (CodeAtomLoaded subProjAtom pl ∗ ctxMul) ⊢ AtomVeneersLoaded subProjAtom pl :=
    atomVeneersLoaded_of_offsets edProjNielsCallOffsets (by decide) hven
  have hMulCtx : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded subProjAtom pl ∗ ctxMul)
        (fe51MulSpec dst pA pB dA dB a b) :=
    fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hv2 : (CodeAtomLoaded subProjAtom pl ∗ ctxMul) ⊢ FnSpecAt onExit (pl.atomAddr subProjAtom.id)
      (edProjNielsCallSpec edSub outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack subProjAtom
      edwardsSubProjNielsMachCFG edwardsSubProjNielsHints edwardsSubProjNielsIR
      (edProjNielsCallSpec edSub outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
      224 (sepConj_elim_left _ _) hvenL edwardsSubProjNiels_decompiled ?_
      (hstack := by dsimp only [edProjNielsCallSpec, CallSpec.sret2, CallSig.sret, edwardsSubProjNielsHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [edProjNielsCallSpec, CallSpec.sret2]; decide)
    dsimp only [edProjNielsCallSpec]
    v2_start as [#hctx [[%hp [hout [hself hother]]] halloca]]
    proj_niels_proof edwardsSubProjNielsMachCFG edwardsSubProjNielsHints
      edwardsSubProjNiels_ir_0 edwardsSubProjNiels_ir_1
      a0 a1 a2 allocaBase hab hctx hp hout hself hother halloca
      pl dqSelf dqOther pt n hMulCtx 1 edSubProjNiels_completed_valid
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edSubProjNielsSpec, edProjNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
