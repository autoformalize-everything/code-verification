/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import ProofLib.IPM
import GeneratedLean.VDec.MlkemKeccakLoadBlock136Decomp
import GeneratedLean.VDec.MlkemKeccakSqueeze2_136Decomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs

/-!
# Dual-Lane NEON `load_block<136>` & `squeeze2<136>` Proofs (`KeccakNeonLoadSqueeze`)

Proves `0-sorry` AAPCS64 `AbiCallOk` contracts on ProofLib V2 for `loadBlock136Atom`
(`load_block<136>`) and `squeeze2_136Atom` (`squeeze2<136>`, `32`-B and `128`-B outputs)
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze

open Arm64 (leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac AbiSpec AbiCallOk Entails SepProp SepPersistent ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.V2 (CallCfg checkFnCallSpecShape)
open GeneratedLean.VDec.MlkemKeccakLoadBlock136Decomp (
  mlkemKeccakLoadBlock136MachCFG mlkemKeccakLoadBlock136Hints
  mlkemKeccakLoadBlock136IR mlkemKeccakLoadBlock136_decompiled
)
open GeneratedLean.VDec.MlkemKeccakSqueeze2_136Decomp (
  mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints
  mlkemKeccakSqueeze2_136IR mlkemKeccakSqueeze2_136_decompiled
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState packLane64 unpackLane64 keccakExtractRate
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64 lane64_xor)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom squeeze2_136Atom keccakXorBlock dualLane packDualState
  lane64_dualLane word64OfBytesLE_eq_packLane64 leBytes128_pack2x64
  zip1_2d_pack zip2_2d_pack ld1_d1_pack ld2_2d_s0 ld2_2d_s1
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccakSlicePairBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  liftFn_abiCallOk_liveVen noLiveVen_of_empty
  word128OfBytesLE_leBytes128_append_0 word128OfBytesLE_leBytes128_append_16
  wpOps_load64_slice wpOps_loadD_slice wpOps_loadQ_slice
  wpOps_loadQ_of_ptsTo32 wpOps_loadPairQ_of_ptsTo32 wpOps_storePairQ_of_ptsTo32
)

/-! ## 1. Prefix Extraction & Dual-State Slot Splitting -/

/-- First `nLanes` little-endian 64-bit lanes of `s` (`8 * nLanes` bytes). -/
@[expose] def keccakExtractPrefix (nLanes : Nat) (s : KeccakState) : List (BitVec 8) :=
  ((List.range nLanes).map fun idx => unpackLane64 (s.getD idx 0#64)).flatten

theorem unpackLane64_length (w : BitVec 64) : (unpackLane64 w).length = 8 := rfl

@[simp] theorem keccakExtractPrefix_length (nLanes : Nat) (s : KeccakState) :
    (keccakExtractPrefix nLanes s).length = 8 * nLanes := by
  unfold keccakExtractPrefix
  simp [List.length_flatten, List.map_map, Function.comp_def, unpackLane64_length]
  omega

theorem keccakExtractPrefix_eq_spongeOut {nLanes rateLanes : Nat} (hle : nLanes ≤ rateLanes)
    (s : KeccakState) :
    keccakExtractPrefix nLanes s =
      (List.range (8 * nLanes)).map fun i => (keccakExtractRate rateLanes s).getD i 0#8 := by
  have hsplit : List.range rateLanes =
      List.range nLanes ++ (List.range (rateLanes - nLanes)).map (nLanes + ·) := by
    have := @List.range_add nLanes (rateLanes - nLanes)
    rwa [Nat.add_sub_of_le hle] at this
  have hrate :
      keccakExtractRate rateLanes s =
        keccakExtractPrefix nLanes s ++
          (((List.range (rateLanes - nLanes)).map (nLanes + ·)).map fun idx =>
            unpackLane64 (s.getD idx 0#64)).flatten := by
    unfold keccakExtractRate keccakExtractPrefix
    rw [hsplit, List.map_append, List.flatten_append]
  have hlen := keccakExtractPrefix_length nLanes s
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    rw [hrate, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

private abbrev dualPairBytes (s0 s1 : KeccakState) (k : Nat) : List (BitVec 8) :=
  leBytes128 (dualLane s0 s1 k) ++ leBytes128 (dualLane s0 s1 (k + 1))

private abbrev dualPair (base : BitVec 64) (dq : Dfrac) (s0 s1 : KeccakState)
    (off : BitVec 64) (k : Nat) : SepProp :=
  ptsTo (base + off) dq (dualPairBytes s0 s1 k)

private abbrev lanePairBytes (s : KeccakState) (k : Nat) : List (BitVec 8) :=
  unpackLane64 (s.getD k 0#64) ++ unpackLane64 (s.getD (k + 1) 0#64)

private abbrev lanePairOut (p : BitVec 64) (s : KeccakState) (off : BitVec 64) (k : Nat) : SepProp :=
  ptsTo (p + off) .full (lanePairBytes s k)

private def dualCapTail17 (base : BitVec 64) (dq : Dfrac) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (base + 0x110#64) dq
    (((List.range 8).map fun i => leBytes128 (dualLane s0 s1 (17 + i))).flatten)

private def dualRateSlots (base : BitVec 64) (dq : Dfrac) (s0 s1 : KeccakState) : SepProp :=
  dualPair base dq s0 s1 0#64 0 ∗ dualPair base dq s0 s1 0x20#64 2 ∗
  dualPair base dq s0 s1 0x40#64 4 ∗ dualPair base dq s0 s1 0x60#64 6 ∗
  dualPair base dq s0 s1 0x80#64 8 ∗ dualPair base dq s0 s1 0xa0#64 10 ∗
  dualPair base dq s0 s1 0xc0#64 12 ∗ dualPair base dq s0 s1 0xe0#64 14 ∗
  ptsTo (base + 0x100#64) dq (leBytes128 (dualLane s0 s1 16)) ∗
  dualCapTail17 base dq s0 s1

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (off : Nat) (hxs : xs.length = off) (hbnd : off + ys.length ≤ 2 ^ 64) :
    ptsTo base dq (xs ++ ys) = (ptsTo base dq xs ∗ ptsTo (base + BitVec.ofNat 64 off) dq ys) := by
  rw [AtomSep.ptsTo_append (by omega), hxs]

private theorem ptsTo_packDualState_eq_dualRateSlots (base : BitVec 64) (dq : Dfrac)
    (s0 s1 : KeccakState) :
    ptsTo base dq (packDualState s0 s1) = dualRateSlots base dq s0 s1 := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.Pure.leBytes128_length
  have htail : (((List.range 8).map fun i => leBytes128 (dualLane s0 s1 (17 + i))).flatten).length = 128 := by
    simp [List.length_flatten, List.map_map, Function.comp_def, h16]
  have hexpand : packDualState s0 s1 =
      dualPairBytes s0 s1 0 ++ (dualPairBytes s0 s1 2 ++ (dualPairBytes s0 s1 4 ++
      (dualPairBytes s0 s1 6 ++ (dualPairBytes s0 s1 8 ++ (dualPairBytes s0 s1 10 ++
      (dualPairBytes s0 s1 12 ++ (dualPairBytes s0 s1 14 ++
      (leBytes128 (dualLane s0 s1 16) ++
        (((List.range 8).map fun i => leBytes128 (dualLane s0 s1 (17 + i))).flatten))))))))) := by
    unfold packDualState
    rw [show List.range 25 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] ++ (List.range 8).map (17 + ·) by decide,
      List.map_append, List.flatten_append, List.map_map]
    dsimp only [Function.comp_def, List.map, List.flatten, dualPairBytes]
    simp only [List.append_eq, List.append_nil, List.append_assoc]
  have hstep : ∀ (off k : Nat) (rest : List (BitVec 8)), 32 + rest.length ≤ 2 ^ 64 →
      ptsTo (base + BitVec.ofNat 64 off) dq (dualPairBytes s0 s1 k ++ rest) =
      (ptsTo (base + BitVec.ofNat 64 off) dq (dualPairBytes s0 s1 k) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 32)) dq rest) := fun off k rest hb => by
    rw [ptsTo_split_at _ dq _ _ 32 (by simp [dualPairBytes, h16]) hb, AtomSep.atomAddr_add_off_add]
  rw [hexpand]; unfold dualRateSlots dualPair dualCapTail17
  rw [show base = base + BitVec.ofNat 64 0 by simp]
  iterate 8 (rw [hstep _ _ _ (by simp only [dualPairBytes, List.length_append, h16, htail]; omega)])
  rw [ptsTo_split_at _ dq (leBytes128 (dualLane s0 s1 16)) _ 16 (h16 _) (by rw [htail]; decide),
    AtomSep.atomAddr_add_off_add]
  simp only [BitVec.add_zero]

/-! ## 2. `squeeze2<136>` (`32`-Byte and `128`-Byte Output Contracts) -/

/-- Persistent loaded context for `squeeze2<136>`. -/
@[expose] def Squeeze2_136Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded squeeze2_136Atom pl

instance instSepPersistentSqueeze2_136Ctx (pl : LinkPlacement) :
    SepPersistent (Squeeze2_136Ctx pl) := by
  unfold Squeeze2_136Ctx; infer_instance

/-- AAPCS64 contract for `squeeze2<136>` extracting `32` bytes (`4` lanes) per lane. -/
@[expose] def squeeze2_136_32Spec (dqS : Dfrac) (s0 s1 : KeccakState) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x2 = 32#64 ∧ rb.x4 = 32#64 ∧ rb.x5 = 32#64⌝ ∗
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsToUninit rb.x1 32 ∗ ptsToUninit rb.x3 32
  post := fun rb _ =>
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsTo rb.x1 .full (keccakExtractPrefix 4 s0) ∗
    ptsTo rb.x3 .full (keccakExtractPrefix 4 s1)

/-- AAPCS64 contract for `squeeze2<136>` extracting `128` bytes (`16` lanes) per lane. -/
@[expose] def squeeze2_136_128Spec (dqS : Dfrac) (s0 s1 : KeccakState) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x2 = 128#64 ∧ rb.x4 = 128#64 ∧ rb.x5 = 128#64⌝ ∗
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x3 128
  post := fun rb _ =>
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsTo rb.x1 .full (keccakExtractPrefix 16 s0) ∗
    ptsTo rb.x3 .full (keccakExtractPrefix 16 s1)

private theorem leBytes128_zip1_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) =
      lanePairBytes s0 k := by
  change leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 3#3 _ _) = _
  rw [zip1_2d_pack, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

private theorem leBytes128_zip2_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) =
      lanePairBytes s1 k := by
  change leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 7#3 _ _) = _
  rw [zip2_2d_pack, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

private theorem leBytes128_ld2_0_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1)) 0#128 0#128) =
      lanePairBytes s0 k := by
  rw [ld2_2d_s0, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

private theorem leBytes128_ld2_1_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1)) 0#128 0#128) =
      lanePairBytes s1 k := by
  rw [ld2_2d_s1, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

private theorem ptsTo_merge32_unpack (p : BitVec 64) (s : KeccakState) :
    (lanePairOut p s 0#64 0 ∗ lanePairOut p s 0x10#64 2) = ptsTo p .full (keccakExtractPrefix 4 s) := by
  symm; dsimp only [lanePairOut]; simp only [BitVec.add_zero]
  rw [show keccakExtractPrefix 4 s = lanePairBytes s 0 ++ lanePairBytes s 2 from rfl,
    ptsTo_split_at p .full _ _ 16 (by simp [lanePairBytes, unpackLane64_length])
      (by simp [lanePairBytes, unpackLane64_length])]

private theorem ptsToUninit_split128 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
       ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗
       ptsToUninit (p + 0x50#64) 16 ∗ ptsToUninit (p + 0x60#64) 16 ∗
       ptsToUninit (p + 0x70#64) 16) := by
  rw [show (128 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))) from rfl]
  repeat rw [AtomSep.ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem ptsTo_merge128_16lanes (p : BitVec 64) (s : KeccakState) :
    (lanePairOut p s 0#64 0 ∗ lanePairOut p s 0x10#64 2 ∗ lanePairOut p s 0x20#64 4 ∗
     lanePairOut p s 0x30#64 6 ∗ lanePairOut p s 0x40#64 8 ∗ lanePairOut p s 0x50#64 10 ∗
     lanePairOut p s 0x60#64 12 ∗ lanePairOut p s 0x70#64 14) =
    ptsTo p .full (keccakExtractPrefix 16 s) := by
  have h16 : ∀ k, (lanePairBytes s k).length = 16 := fun _ => by simp [lanePairBytes, unpackLane64_length]
  symm; dsimp only [lanePairOut]; simp only [BitVec.add_zero]
  rw [show keccakExtractPrefix 16 s =
      lanePairBytes s 0 ++ (lanePairBytes s 2 ++ (lanePairBytes s 4 ++ (lanePairBytes s 6 ++
      (lanePairBytes s 8 ++ (lanePairBytes s 10 ++ (lanePairBytes s 12 ++ lanePairBytes s 14)))))) from rfl]
  iterate 7 (
    rw [ptsTo_split_at _ .full _ _ 16 (h16 _) (by simp only [List.length_append, h16]; decide)]
    try simp only [AtomSep.atomAddr_add_off_add])

private theorem squeeze2_chkShape :
    checkFnCallSpecShape mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints
      mlkemKeccakSqueeze2_136IR (CallSig.c 6 0).argLocs (CallSig.c 6 0).retLocs = true := by
  decide

private abbrev squeeze2_136_CallSpec (outLen nLanes : Nat) (dqS : Dfrac)
    (s0 s1 : KeccakState) : CallSpec :=
  CallSpec.fn6_void (stackNeed := 96)
    (pre := fun a0 a1 a2 a3 a4 a5 =>
      ⌜a2 = BitVec.ofNat 64 outLen ∧ a4 = BitVec.ofNat 64 outLen ∧ a5 = BitVec.ofNat 64 outLen⌝ ∗
      ptsTo a0 dqS (packDualState s0 s1) ∗ ptsToUninit a1 outLen ∗ ptsToUninit a3 outLen)
    (post := fun a0 a1 _ a3 _ _ =>
      ptsTo a0 dqS (packDualState s0 s1) ∗
      ptsTo a1 .full (keccakExtractPrefix nLanes s0) ∗
      ptsTo a3 .full (keccakExtractPrefix nLanes s1))

local macro "sqz_br_false" : tactic =>
  `(tactic| (wp_steps; wp_branch __hb; · exfalso; revert __hb; decide))

local macro "sqz_ld_step" hS:ident dqS:term:max s0:term:max s1:term:max
    k0:term:max k1:term:max : tactic =>
  `(tactic| (
    wp_steps
    iApply (wpOps_loadQ_of_ptsTo32 (dq := $dqS) (a := dualLane $s0 $s1 $k0) (b := dualLane $s0 $s1 $k1))
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    iSplitL [$hS:ident]; · iExact $hS:ident
    iIntros $hS:ident
    wp_steps
    simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16,
      Option.getD_some, List.getElem?_nil, Option.getD_none]))

theorem squeeze2_136_32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqS : Dfrac) (s0 s1 : KeccakState) :
    AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (Squeeze2_136Ctx pl)
      (squeeze2_136_32Spec dqS s0 s1) := by
  refine liftFn_abiCallOk_liveVen
    squeeze2_136Atom mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints
    mlkemKeccakSqueeze2_136IR (squeeze2_136_CallSpec 32 4 dqS s0 s1) 0
    Entails.rfl noLiveVen_of_empty mlkemKeccakSqueeze2_136_decompiled ?_
    (hstack := by dsimp [squeeze2_136_CallSpec, CallSpec.fn6_void, CallSig.c]; rfl)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    (hchkShape := squeeze2_chkShape)
  v2_start as [#hctx [%hp hS hu1 hu3]]
  rcases hp with ⟨rfl, rfl, rfl⟩
  have hSsplit := ptsTo_packDualState_eq_dualRateSlots a0 dqS s0 s1
  unfold dualRateSlots at hSsplit
  dsimp only [dualPair] at hSsplit
  simp only [BitVec.add_zero] at hSsplit
  have hu1sp : ptsToUninit a1 32 = (ptsToUninit a1 16 ∗ ptsToUninit (a1 + 16#64) 16) :=
    show ptsToUninit a1 (16 + 16) = _ from AtomSep.ptsToUninit_add (by decide)
  have hu3sp : ptsToUninit a3 32 = (ptsToUninit a3 16 ∗ ptsToUninit (a3 + 16#64) 16) :=
    show ptsToUninit a3 (16 + 16) = _ from AtomSep.ptsToUninit_add (by decide)
  iDestruct (Entails.of_eq hSsplit) with [hS] as [hS01 hS23 hS45 hS67 hS89 hS10 hS12 hS14 hS16 hCap]
  iDestruct (Entails.of_eq hu1sp) with [hu1] as [hu1_0 hu1_1]
  iDestruct (Entails.of_eq hu3sp) with [hu3] as [hu3_0 hu3_1]
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 0) (b := dualLane s0 s1 1))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS01]; · iExact hS01
  iIntros hS01
  sqz_br_false; sqz_br_false; sqz_br_false
  wp_steps
  wp_branch hb3
  · wp_steps; wp_branch hb22
    · wp_steps; wp_branch hb26
      · wp_ret
        simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16,
          Option.getD_some, List.getElem?_nil, Option.getD_none,
          leBytes128_zip1_dual, leBytes128_zip2_dual, leBytes128_ld2_0_dual, leBytes128_ld2_1_dual]
        rw [hSsplit, ← ptsTo_merge32_unpack a1 s0, ← ptsTo_merge32_unpack a3 s1]
        dsimp only [lanePairOut]; simp only [BitVec.add_zero]; iFrame
      · exfalso; revert hb26; decide
    · exfalso; revert hb22; decide
  · exfalso; revert hb3; decide

private abbrev sqzCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints 0

private abbrev sqzGrpIn (a0 a1 a3 : BitVec 64) (dqS : Dfrac) (s0 s1 : KeccakState)
    (s1Off s2Off o1Off o2Off : BitVec 64) (k : Nat) : SepProp :=
  dualPair a0 dqS s0 s1 s1Off k ∗ dualPair a0 dqS s0 s1 s2Off (k + 2) ∗
  ptsToUninit (a1 + o1Off) 16 ∗ ptsToUninit (a1 + o2Off) 16 ∗
  ptsToUninit (a3 + o1Off) 16 ∗ ptsToUninit (a3 + o2Off) 16

private abbrev sqzGrpOut (a0 a1 a3 : BitVec 64) (dqS : Dfrac) (s0 s1 : KeccakState)
    (s1Off s2Off o1Off o2Off : BitVec 64) (k : Nat) : SepProp :=
  dualPair a0 dqS s0 s1 s1Off k ∗ dualPair a0 dqS s0 s1 s2Off (k + 2) ∗
  lanePairOut a1 s0 o1Off k ∗ lanePairOut a1 s0 o2Off (k + 2) ∗
  lanePairOut a3 s1 o1Off k ∗ lanePairOut a3 s1 o2Off (k + 2)

private abbrev sqzMidArgs (a0 a1 a3 : BitVec 64) : List VDec.IR.Val :=
  [.i64 a0, .i64 8#64, .i64 a1, .i64 8#64, .i64 a3, .i64 128#64, .i64 128#64]

private theorem sqz128_b17_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dqS : Dfrac} {a0 a1 a3 : BitVec 64} {s0 s1 : KeccakState} :
    (sqzGrpIn a0 a1 a3 dqS s0 s1 0xc0#64 0xe0#64 0x60#64 0x70#64 12 ∗
     (sqzGrpOut a0 a1 a3 dqS s0 s1 0xc0#64 0xe0#64 0x60#64 0x70#64 12 -∗ post [])) ⊢
    VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 17
      (sqzMidArgs a0 a1 a3) tailPost := by
  dsimp only [sqzGrpIn, sqzGrpOut, dualPair, lanePairOut]
  iStart as [[hS1213 hS1415 hu1_6 hu1_7 hu3_6 hu3_7] hpost]
  sqz_ld_step hS1213 dqS s0 s1 12 13
  wp_branch h17; · exfalso; revert h17; decide
  sqz_br_false; sqz_br_false
  sqz_ld_step hS1415 dqS s0 s1 14 15
  wp_branch h20; · exfalso; revert h20; decide
  wp_steps; wp_jump; wp_steps
  wp_branch hb22
  · wp_steps; wp_branch hb26
    · wp_ret; iApply hpost
      rw [← leBytes128_ld2_0_dual s0 s1 12, ← leBytes128_ld2_0_dual s0 s1 14,
        ← leBytes128_ld2_1_dual s0 s1 12, ← leBytes128_ld2_1_dual s0 s1 14]
      iFrame
    · exfalso; revert hb26; decide
  · exfalso; revert hb22; decide

private theorem sqz128_mid_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dqS : Dfrac} {a0 a1 a3 : BitVec 64} {s0 s1 : KeccakState}
    (bid nextBid k : Nat) (s1Off s2Off o1Off o2Off : BitVec 64)
    (hcase : (bid = 5 ∧ nextBid = 11 ∧ s1Off = 0x40#64 ∧ s2Off = 0x60#64 ∧ o1Off = 0x20#64 ∧ o2Off = 0x30#64) ∨
             (bid = 11 ∧ nextBid = 17 ∧ s1Off = 0x80#64 ∧ s2Off = 0xa0#64 ∧ o1Off = 0x40#64 ∧ o2Off = 0x50#64)) :
    (sqzGrpIn a0 a1 a3 dqS s0 s1 s1Off s2Off o1Off o2Off k ∗
     (sqzGrpOut a0 a1 a3 dqS s0 s1 s1Off s2Off o1Off o2Off k -∗
       VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post nextBid
         (sqzMidArgs a0 a1 a3) tailPost)) ⊢
    VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post bid
      (sqzMidArgs a0 a1 a3) tailPost := by
  rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> (
    dsimp only [sqzGrpIn, sqzGrpOut, dualPair, lanePairOut]
    iStart as [[hSa hSb hu1a hu1b hu3a hu3b] hnext]
    sqz_ld_step hSa dqS s0 s1 k (k + 1)
    wp_branch ha; · exfalso; revert ha; decide
    sqz_br_false; sqz_br_false
    sqz_ld_step hSb dqS s0 s1 (k + 2) (k + 2 + 1)
    wp_branch hb; · exfalso; revert hb; decide
    sqz_br_false; sqz_br_false
    iApply hnext
    rw [← leBytes128_ld2_0_dual s0 s1 k, ← leBytes128_ld2_0_dual s0 s1 (k + 2),
      ← leBytes128_ld2_1_dual s0 s1 k, ← leBytes128_ld2_1_dual s0 s1 (k + 2)]
    iFrame)

private theorem sqz128_b0_to_b5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dqS : Dfrac} {a0 a1 a3 : BitVec 64} {s0 s1 : KeccakState} :
    (sqzGrpIn a0 a1 a3 dqS s0 s1 0#64 0x20#64 0#64 0x10#64 0 ∗
     (sqzGrpOut a0 a1 a3 dqS s0 s1 0#64 0x20#64 0#64 0x10#64 0 -∗
       VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 5
         (sqzMidArgs a0 a1 a3) tailPost)) ⊢
    VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 0
      [.i64 a0, .i64 a1, .i64 128#64, .i64 a3, .i64 128#64, .i64 128#64] tailPost := by
  dsimp only [sqzGrpIn, sqzGrpOut, dualPair, lanePairOut]; simp only [BitVec.add_zero]
  iStart as [[hS01 hS23 hu1_0 hu1_1 hu3_0 hu3_1] hnext]
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 0) (b := dualLane s0 s1 1))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS01]; · iExact hS01
  iIntros hS01
  sqz_br_false; sqz_br_false
  wp_steps
  simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16,
    Option.getD_some, List.getElem?_nil, Option.getD_none]
  wp_branch hb2; · exfalso; revert hb2; decide
  sqz_br_false; sqz_br_false
  rw [show (128#64 >>> 4) = 8#64 from rfl]
  iApply hnext
  rw [← leBytes128_zip1_dual s0 s1 0, ← leBytes128_ld2_0_dual s0 s1 2,
    ← leBytes128_zip2_dual s0 s1 0, ← leBytes128_ld2_1_dual s0 s1 2]
  iFrame

theorem squeeze2_136_128_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqS : Dfrac) (s0 s1 : KeccakState) :
    AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (Squeeze2_136Ctx pl)
      (squeeze2_136_128Spec dqS s0 s1) := by
  refine liftFn_abiCallOk_liveVen
    squeeze2_136Atom mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints
    mlkemKeccakSqueeze2_136IR (squeeze2_136_CallSpec 128 16 dqS s0 s1) 0
    Entails.rfl noLiveVen_of_empty mlkemKeccakSqueeze2_136_decompiled ?_
    (hstack := by dsimp [squeeze2_136_CallSpec, CallSpec.fn6_void, CallSig.c]; rfl)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    (hchkShape := squeeze2_chkShape)
  v2_start as [#hctx [%hp hS hu1 hu3]]
  rcases hp with ⟨rfl, rfl, rfl⟩
  have hsp : (ptsTo a0 dqS (packDualState s0 s1) ∗ ptsToUninit a1 128 ∗ ptsToUninit a3 128) ⊢
      (sqzGrpIn a0 a1 a3 dqS s0 s1 0#64 0x20#64 0#64 0x10#64 0 ∗
       sqzGrpIn a0 a1 a3 dqS s0 s1 0x40#64 0x60#64 0x20#64 0x30#64 4 ∗
       sqzGrpIn a0 a1 a3 dqS s0 s1 0x80#64 0xa0#64 0x40#64 0x50#64 8 ∗
       sqzGrpIn a0 a1 a3 dqS s0 s1 0xc0#64 0xe0#64 0x60#64 0x70#64 12 ∗
       ptsTo (a0 + 0x100#64) dqS (leBytes128 (dualLane s0 s1 16)) ∗ dualCapTail17 a0 dqS s0 s1) := by
    rw [ptsTo_packDualState_eq_dualRateSlots, ptsToUninit_split128 a1, ptsToUninit_split128 a3]
    unfold dualRateSlots; dsimp only [sqzGrpIn, dualPair]; simp only [BitVec.add_zero]
    iStart as [[a b c d e f g h i j] [k l m n o p q r] [s t u v w x y z]]; iFrame
  iDestruct (hsp) with [hS hu1 hu3] as [hg0 hg1 hg2 hg3 h16 hcap]
  iApply (sqz128_b0_to_b5 (pl := pl) (dqS := dqS) (a0 := a0) (a1 := a1) (a3 := a3) (s0 := s0) (s1 := s1))
  iSplitL [hg0]; · iExact hg0
  iIntros hg0
  iApply (sqz128_mid_step (dqS := dqS) (s0 := s0) (s1 := s1) 5 11 4 0x40#64 0x60#64 0x20#64 0x30#64
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  iSplitL [hg1]; · iExact hg1
  iIntros hg1
  iApply (sqz128_mid_step (dqS := dqS) (s0 := s0) (s1 := s1) 11 17 8 0x80#64 0xa0#64 0x40#64 0x50#64
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  iSplitL [hg2]; · iExact hg2
  iIntros hg2
  iApply (sqz128_b17_to_end (pl := pl) (dqS := dqS) (a0 := a0) (a1 := a1) (a3 := a3) (s0 := s0) (s1 := s1))
  iSplitL [hg3]; · iExact hg3
  iIntros hg3
  rw [AtomSep.sepConj_emp, ptsTo_packDualState_eq_dualRateSlots,
    ← ptsTo_merge128_16lanes a1 s0, ← ptsTo_merge128_16lanes a3 s1]
  unfold dualRateSlots; dsimp only [sqzGrpOut, dualPair, lanePairOut]
  iDestruct hg0 as [a b k l s t]; iDestruct hg1 as [c d m n u v]
  iDestruct hg2 as [e f o p w x]; iDestruct hg3 as [g h q r y z]
  iFrame

/-! ## 3. `load_block<136>` (`136`-Byte Dual-Slice Block Absorption) -/

/-- Persistent loaded context for `load_block<136>`. -/
@[expose] def LoadBlock136Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded loadBlock136Atom pl

instance instSepPersistentLoadBlock136Ctx (pl : LinkPlacement) :
    SepPersistent (LoadBlock136Ctx pl) := by
  unfold LoadBlock136Ctx; infer_instance

/-- AAPCS64 contract for `load_block<136>`: absorbs `136`-byte blocks `blk0`, `blk1`. -/
@[expose] def loadBlock136Spec (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x2 = BitVec.ofNat 64 off ∧ blk0.length = 136 ∧ blk1.length = 136 ∧
      off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧ len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
      p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full (packDualState s0 s1) ∗
    ptsTo rb.x1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
    ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1
  post := fun rb _ =>
    ptsTo rb.x0 .full (packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)) ∗
    ptsTo rb.x1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
    ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1

private theorem getD_keccakXorBlock17_lt {s : KeccakState} {blk : List (BitVec 8)} {idx : Nat}
    (hidx : idx < 17) :
    (keccakXorBlock 17 s blk).getD idx 0#64 = s.getD idx 0#64 ^^^ packLane64 blk (8 * idx) := by
  unfold keccakXorBlock Array.getD; simp [show idx < 25 by omega, hidx]

private theorem dualCapTail17_xorBlock (base : BitVec 64) (dq : Dfrac)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    dualCapTail17 base dq s0 s1 =
      dualCapTail17 base dq (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) := by
  unfold dualCapTail17
  refine congrArg (ptsTo (base + 0x110#64) dq) (congrArg List.flatten (List.map_congr_left ?_))
  intro i hi; rw [List.mem_range] at hi; refine congrArg leBytes128 ?_
  have hge : ∀ s blk, (keccakXorBlock 17 s blk).getD (17 + i) 0#64 = s.getD (17 + i) 0#64 := by
    intro s blk; unfold keccakXorBlock Array.getD
    simp [show 17 + i < 25 by omega, show ¬ (17 + i < 17) by omega]
  apply ext_lane64 <;> rw [lane64_dualLane, lane64_dualLane, hge, hge]

theorem lane64_word128 (bs : List (BitVec 8)) (off : Nat) (idx : Fin 2) :
    lane64 (word128OfBytesLE bs off) idx = packLane64 bs (off + 8 * idx.val) := by
  rw [← word64OfBytesLE_eq_packLane64]; unfold lane64 word128OfBytesLE
  fin_cases idx <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [-BitVec.getLsbD_eq_getElem, hk])

private theorem xor_zip_word128_eq_dualLane (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8))
    (offBytes idx : Nat) (hidx : idx < 17) :
    (8 * idx = offBytes →
      VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
        (VDec.IR.evalSimdPermuteVal true 3#2 3#3
          (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes))
        (dualLane s0 s1 idx) 0#128 =
      dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) idx) ∧
    (8 * idx = offBytes + 8 →
      VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
        (dualLane s0 s1 idx)
        (VDec.IR.evalSimdPermuteVal true 3#2 7#3
          (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes)) 0#128 =
      dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) idx) := by
  refine ⟨fun hoff => ?_, fun hoff => ?_⟩
  · change AtomSep.evalSimdPermuteVal true 3#2 3#3 _ _ ^^^ dualLane s0 s1 idx = _
    apply ext_lane64 <;>
      (rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
       simp [lane64_word128, getD_keccakXorBlock17_lt hidx, hoff, BitVec.xor_comm])
  · change dualLane s0 s1 idx ^^^ AtomSep.evalSimdPermuteVal true 3#2 7#3 _ _ = _
    apply ext_lane64 <;>
      (rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
       simp [lane64_word128, getD_keccakXorBlock17_lt hidx, hoff])

private theorem xor_ld1_word64_eq_dualLane16 (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (Arm64.setSimdLane ((word64OfBytesLE blk0 128).zeroExtend 128) 64 1
        ((word64OfBytesLE blk1 128).zeroExtend 128))
      (dualLane s0 s1 16) 0#128 =
    dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 16 := by
  change Arm64.setSimdLane _ 64 1 _ ^^^ dualLane s0 s1 16 = _
  apply ext_lane64 <;>
    (rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
     simp [word64OfBytesLE_eq_packLane64, getD_keccakXorBlock17_lt (by decide : 16 < 17),
       show 8 * 16 = 128 from rfl, BitVec.xor_comm])

private theorem not_hi_of_le {off k len : Nat} (hk : k ≤ 136) (hle : off + 136 ≤ len)
    (hlen : len < 2 ^ 32)
    (hbr : Arm64.ConditionHolds .HI
      (AtomSep.subPState (BitVec.ofNat 64 off + BitVec.ofNat 64 k) (BitVec.ofNat 64 len)) = true) :
    False := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_c, AtomSep.subPState_z, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne] at hbr
  have hL : (BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = off + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hR : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega
  have hge : len ≤ off + k := by have hc := hbr.1; rwa [BitVec.le_def, hL, hR] at hc
  exact hbr.2 (BitVec.eq_of_toNat_eq (by omega))

private theorem slicePair_word64 (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 0 = p0 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 8 = BitVec.ofNat 64 len0 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 16 = p1 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 24 = BitVec.ofNat 64 len1 := by
  have h8 : ∀ w : BitVec 64, (Arm64.leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length
  have hstep : ∀ (xs ys : List (BitVec 8)) (w : BitVec 64) (off : Nat), xs.length = off →
      word64OfBytesLE (xs ++ Arm64.leBytes64 w ++ ys) off = w := fun xs ys w off hoff => by
    subst hoff
    rw [← LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs.word64OfBytesLE_drop_take8,
      List.append_assoc, List.drop_left, List.take_left' (h8 w), AtomSep.Pure.word64OfBytesLE_leBytes64]
  unfold keccakSlicePairBytes
  refine ⟨hstep [] _ p0 0 rfl, ?_, ?_, ?_⟩
  · have h := hstep (Arm64.leBytes64 p0)
      (Arm64.leBytes64 p1 ++ Arm64.leBytes64 (BitVec.ofNat 64 len1)) (BitVec.ofNat 64 len0) 8 (h8 p0)
    simp only [List.append_assoc] at h; exact h
  · have h := hstep (Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0))
      (Arm64.leBytes64 (BitVec.ofNat 64 len1)) p1 16 (by simp [h8])
    simp only [List.append_assoc] at h; exact h
  · have h := hstep (Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0) ++ Arm64.leBytes64 p1)
      [] (BitVec.ofNat 64 len1) 24 (by simp [h8])
    simp only [List.append_assoc] at h; exact h

private theorem loadBlock136_chkShape :
    checkFnCallSpecShape mlkemKeccakLoadBlock136MachCFG mlkemKeccakLoadBlock136Hints
      mlkemKeccakLoadBlock136IR (CallSig.c 3 0).argLocs (CallSig.c 3 0).retLocs = true := by
  decide

private abbrev loadBlock136CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3_void (stackNeed := 16)
    (pre := fun a0 a1 a2 =>
      ⌜a2 = BitVec.ofNat 64 off ∧ blk0.length = 136 ∧ blk1.length = 136 ∧
        off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧ len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
        p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
      ptsTo a0 .full (packDualState s0 s1) ∗
      ptsTo a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
      ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
      ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1)
    (post := fun a0 a1 _ =>
      ptsTo a0 .full (packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)) ∗
      ptsTo a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
      ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
      ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1)

private abbrev lbCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl mlkemKeccakLoadBlock136MachCFG mlkemKeccakLoadBlock136Hints 0

local macro "lb_step_pair" hS:ident hb0:ident hb1:ident
    p0:term:max p1:term:max dq0:term:max dq1:term:max blk0:term:max blk1:term:max
    off:term:max s0:term:max s1:term:max hle0:term:max hlt0:term:max
    boff:term:max k0:term:max k1:term:max : tactic =>
  `(tactic| (
    wp_steps
    iApply (wpOps_loadQ_slice (base := $p0 + BitVec.ofNat 64 $off) (dq := $dq0) (bs := $blk0) (off := $boff)
      (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; first | rw [BitVec.add_zero] | rw [BitVec.add_assoc])
      (by omega) (by omega))
    iSplitL [$hb0:ident]; · iExact $hb0:ident
    iIntros $hb0:ident
    wp_steps
    iApply (wpOps_loadQ_slice (base := $p1 + BitVec.ofNat 64 $off) (dq := $dq1) (bs := $blk1) (off := $boff)
      (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; first | rw [BitVec.add_zero] | rw [BitVec.add_assoc])
      (by omega) (by omega))
    iSplitL [$hb1:ident]; · iExact $hb1:ident
    iIntros $hb1:ident
    wp_steps
    iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane $s0 $s1 $k0) (b := dualLane $s0 $s1 $k1))
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    iSplitL [$hS:ident]; · iExact $hS:ident
    iIntros $hS:ident
    wp_steps
    iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane $s0 $s1 $k0) (b := dualLane $s0 $s1 $k1))
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    iSplitL [$hS:ident]; · iExact $hS:ident
    iIntros $hS:ident
    wp_steps
    wp_branch __hhi0; · exact False.elim (not_hi_of_le (by decide) $hle0 $hlt0 __hhi0)))

local macro "lb_check1" hle1:term:max hlt1:term:max : tactic =>
  `(tactic| (wp_steps; wp_branch __hhi1; · exact False.elim (not_hi_of_le (by decide) $hle1 $hlt1 __hhi1)))

local macro "lb_cstep" hS:ident hb0:ident hb1:ident
    p0:term:max p1:term:max dq0:term:max dq1:term:max blk0:term:max blk1:term:max
    off:term:max s0:term:max s1:term:max hle0:term:max hlt0:term:max hle1:term:max hlt1:term:max
    boff:term:max k0:term:max k1:term:max : tactic =>
  `(tactic| (
    lb_check1 $hle1 $hlt1
    lb_step_pair $hS:ident $hb0:ident $hb1:ident $p0 $p1 $dq0 $dq1 $blk0 $blk1 $off $s0 $s1 $hle0 $hlt0 $boff $k0 $k1))

local macro "lb_load_desc" hdesc:ident a1:term:max dqDesc:term:max
    p0:term:max len0:term:max p1:term:max len1:term:max offD:term:max hsp:ident : tactic =>
  `(tactic| (
    iApply (wpOps_load64_slice (base := $a1) (dq := $dqDesc)
      (bs := keccakSlicePairBytes $p0 $len0 $p1 $len1) (off := $offD)
      (by first | rfl | (dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_zero]))
      (by omega) (by omega))
    iSplitL [$hdesc:ident]; · iExact $hdesc:ident
    iIntros $hdesc:ident; rw [$hsp:ident]))

private theorem loadBlock136_b9_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dq0 dq1 : Dfrac} {a0 p0 p1 : BitVec 64} {len0 len1 off : Nat}
    {s0 s1 : KeccakState} {blk0 blk1 : List (BitVec 8)} (R : SepProp)
    (hblk0 : blk0.length = 136) (hblk1 : blk1.length = 136)
    (hle0 : off + 136 ≤ len0) (hle1 : off + 136 ≤ len1)
    (hlt0 : len0 < 2 ^ 32) (hlt1 : len1 < 2 ^ 32)
    (hpost :
      let s0' := keccakXorBlock 17 s0 blk0
      let s1' := keccakXorBlock 17 s1 blk1
      (dualPair a0 .full s0' s1' 0x80#64 8 ∗ dualPair a0 .full s0' s1' 0xa0#64 10 ∗
       dualPair a0 .full s0' s1' 0xc0#64 12 ∗ dualPair a0 .full s0' s1' 0xe0#64 14 ∗
       ptsTo (a0 + 0x100#64) .full (leBytes128 (dualLane s0' s1' 16)) ∗
       ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
       ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1 ∗ R) ⊢ post []) :
    (dualPair a0 .full s0 s1 0x80#64 8 ∗ dualPair a0 .full s0 s1 0xa0#64 10 ∗
     dualPair a0 .full s0 s1 0xc0#64 12 ∗ dualPair a0 .full s0 s1 0xe0#64 14 ∗
     ptsTo (a0 + 0x100#64) .full (leBytes128 (dualLane s0 s1 16)) ∗
     ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
     ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1 ∗ R) ⊢
    VDec.V2.wpBlock onExit (lbCfg pl) mlkemKeccakLoadBlock136IR ab post 9
      [.i64 (BitVec.ofNat 64 off + 0x50#64), .i64 (BitVec.ofNat 64 len1), .i64 p0,
       .i64 (BitVec.ofNat 64 off + 0x40#64), .i64 p1, .i64 (BitVec.ofNat 64 off),
       .i64 (BitVec.ofNat 64 len0), .i64 a0] tailPost := by
  iStart as [hS89 hS1011 hS1213 hS1415 hS16 hb0 hb1 hR]
  lb_cstep hS89 hb0 hb1 p0 p1 dq0 dq1 blk0 blk1 off s0 s1 hle0 hlt0 hle1 hlt1 64 8 9
  lb_cstep hS1011 hb0 hb1 p0 p1 dq0 dq1 blk0 blk1 off s0 s1 hle0 hlt0 hle1 hlt1 80 10 11
  lb_cstep hS1213 hb0 hb1 p0 p1 dq0 dq1 blk0 blk1 off s0 s1 hle0 hlt0 hle1 hlt1 96 12 13
  lb_cstep hS1415 hb0 hb1 p0 p1 dq0 dq1 blk0 blk1 off s0 s1 hle0 hlt0 hle1 hlt1 112 14 15
  lb_check1 hle1 hlt1; wp_steps
  iApply (wpOps_loadD_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 128)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0; wp_steps
  iApply (wpOps_load64_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 128)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1; wp_steps; wp_ret; iApply (hpost)
  dsimp only [dualPair, dualPairBytes]
  have hx := xor_zip_word128_eq_dualLane s0 s1 blk0 blk1
  rw [← (hx 64 8 (by decide)).1 rfl, ← (hx 64 9 (by decide)).2 rfl,
    ← (hx 80 10 (by decide)).1 rfl, ← (hx 80 11 (by decide)).2 rfl,
    ← (hx 96 12 (by decide)).1 rfl, ← (hx 96 13 (by decide)).2 rfl,
    ← (hx 112 14 (by decide)).1 rfl, ← (hx 112 15 (by decide)).2 rfl,
    ← xor_ld1_word64_eq_dualLane16 s0 s1 blk0 blk1]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]; iFrame

private theorem loadBlock136_b5_to_b9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dq0 dq1 : Dfrac} {a0 p0 p1 : BitVec 64} {len0 len1 off : Nat}
    {s0 s1 : KeccakState} {blk0 blk1 : List (BitVec 8)}
    (hblk0 : blk0.length = 136) (hblk1 : blk1.length = 136)
    (hle0 : off + 136 ≤ len0) (hle1 : off + 136 ≤ len1)
    (hlt0 : len0 < 2 ^ 32) (hlt1 : len1 < 2 ^ 32) :
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    ((dualPair a0 .full s0 s1 0x40#64 4 ∗ dualPair a0 .full s0 s1 0x60#64 6 ∗
      ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗ ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1) ∗
     ((dualPair a0 .full s0' s1' 0x40#64 4 ∗ dualPair a0 .full s0' s1' 0x60#64 6 ∗
       ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗ ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1) -∗
      VDec.V2.wpBlock onExit (lbCfg pl) mlkemKeccakLoadBlock136IR ab post 9
        [.i64 (BitVec.ofNat 64 off + 0x50#64), .i64 (BitVec.ofNat 64 len1), .i64 p0,
         .i64 (BitVec.ofNat 64 off + 0x40#64), .i64 p1, .i64 (BitVec.ofNat 64 off),
         .i64 (BitVec.ofNat 64 len0), .i64 a0] tailPost)) ⊢
    VDec.V2.wpBlock onExit (lbCfg pl) mlkemKeccakLoadBlock136IR ab post 5
      [.i64 (BitVec.ofNat 64 off + 0x30#64), .i64 (BitVec.ofNat 64 len1), .i64 p0,
       .i64 (BitVec.ofNat 64 off + 0x20#64), .i64 p1, .i64 (BitVec.ofNat 64 off),
       .i64 (BitVec.ofNat 64 len0), .i64 a0] tailPost := by
  iStart as [[hS45 hS67 hb0 hb1] hnext]
  lb_cstep hS45 hb0 hb1 p0 p1 dq0 dq1 blk0 blk1 off s0 s1 hle0 hlt0 hle1 hlt1 32 4 5
  lb_cstep hS67 hb0 hb1 p0 p1 dq0 dq1 blk0 blk1 off s0 s1 hle0 hlt0 hle1 hlt1 48 6 7
  iApply hnext
  dsimp only [dualPair, dualPairBytes]
  have hx := xor_zip_word128_eq_dualLane s0 s1 blk0 blk1
  rw [← (hx 32 4 (by decide)).1 rfl, ← (hx 32 5 (by decide)).2 rfl,
    ← (hx 48 6 (by decide)).1 rfl, ← (hx 48 7 (by decide)).2 rfl]
  iFrame

theorem load_block_136_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr loadBlock136Atom.id) (LoadBlock136Ctx pl)
      (loadBlock136Spec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) := by
  refine liftFn_abiCallOk_liveVen
    loadBlock136Atom mlkemKeccakLoadBlock136MachCFG mlkemKeccakLoadBlock136Hints
    mlkemKeccakLoadBlock136IR (loadBlock136CallSpec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) 0
    Entails.rfl noLiveVen_of_empty mlkemKeccakLoadBlock136_decompiled ?_
    (hstack := by dsimp [loadBlock136CallSpec, CallSpec.fn3_void, CallSig.c]; rfl)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    (hchkShape := loadBlock136_chkShape)
  v2_start as [#hctx [%hp hS hdesc hb0 hb1]]
  rcases hp with ⟨rfl, hblk0, hblk1, hle0, hle1, hlt0, hlt1, _hp0, _hp1⟩
  have ⟨hsp0, hsp8, hsp16, hsp24⟩ := slicePair_word64 p0 len0 p1 len1
  have hdescLen := keccakSlicePairBytes_length p0 len0 p1 len1
  have hSsplit := ptsTo_packDualState_eq_dualRateSlots a0 .full s0 s1
  unfold dualRateSlots at hSsplit
  dsimp only [dualPair] at hSsplit
  simp only [BitVec.add_zero] at hSsplit
  iDestruct (Entails.of_eq hSsplit) with [hS] as
    [hS01 hS23 hS45 hS67 hS89 hS1011 hS1213 hS1415 hS16 hCap]
  wp_steps; lb_load_desc hdesc a1 dqDesc p0 len0 p1 len1 8 hsp8
  wp_steps; wp_branch hhi0; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 hhi0)
  wp_steps; lb_load_desc hdesc a1 dqDesc p0 len0 p1 len1 24 hsp24
  wp_steps; wp_branch hhi1; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 hhi1)
  wp_steps; lb_load_desc hdesc a1 dqDesc p0 len0 p1 len1 16 hsp16
  lb_load_desc hdesc a1 dqDesc p0 len0 p1 len1 0 hsp0
  lb_step_pair hS01 hb0 hb1 p0 p1 dq0 dq1 blk0 blk1 off s0 s1 hle0 hlt0 0 0 1
  lb_check1 hle1 hlt1; lb_step_pair hS23 hb0 hb1 p0 p1 dq0 dq1 blk0 blk1 off s0 s1 hle0 hlt0 16 2 3
  iApply (loadBlock136_b5_to_b9 (pl := pl) (dq0 := dq0) (dq1 := dq1) (a0 := a0) (p0 := p0) (p1 := p1)
    (len0 := len0) (len1 := len1) (off := off) (s0 := s0) (s1 := s1) (blk0 := blk0) (blk1 := blk1)
    hblk0 hblk1 hle0 hle1 hlt0 hlt1)
  iSplitL [hS45 hS67 hb0 hb1]; · iFrame
  iIntros [hS45 hS67 hb0 hb1]
  set s0' := keccakXorBlock 17 s0 blk0
  set s1' := keccakXorBlock 17 s1 blk1
  iApply (loadBlock136_b9_to_end (pl := pl) (dq0 := dq0) (dq1 := dq1) (a0 := a0) (p0 := p0) (p1 := p1)
    (len0 := len0) (len1 := len1) (off := off) (s0 := s0) (s1 := s1) (blk0 := blk0) (blk1 := blk1)
    (dualPair a0 .full s0' s1' 0#64 0 ∗ dualPair a0 .full s0' s1' 0x20#64 2 ∗
     dualPair a0 .full s0' s1' 0x40#64 4 ∗ dualPair a0 .full s0' s1' 0x60#64 6 ∗
     dualCapTail17 a0 .full s0 s1 ∗ ptsTo a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1))
    hblk0 hblk1 hle0 hle1 hlt0 hlt1 ?_)
  · dsimp only [dualPair, dualPairBytes, s0', s1']; simp only [BitVec.add_zero]
    have hx := xor_zip_word128_eq_dualLane s0 s1 blk0 blk1
    rw [← (hx 0 0 (by decide)).1 rfl, ← (hx 0 1 (by decide)).2 rfl,
      ← (hx 16 2 (by decide)).1 rfl, ← (hx 16 3 (by decide)).2 rfl]
    iFrame
  · iStart as [hS89 hS1011 hS1213 hS1415 hS16 hb0 hb1 [hS01 hS23 hS45 hS67 hCap hdesc]]
    rw [ptsTo_packDualState_eq_dualRateSlots a0 .full s0' s1']
    unfold dualRateSlots
    rw [← dualCapTail17_xorBlock a0 .full s0 s1 blk0 blk1]
    iFrame

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze
