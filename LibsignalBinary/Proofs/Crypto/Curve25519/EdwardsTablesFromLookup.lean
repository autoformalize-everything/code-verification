/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Contracts -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Loop
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.EdwardsLookupFromDecomp

/-!
# Verification of `LookupTable<ProjectiveNielsPoint>::from` (`EdwardsTablesFromLookup`)

Proves `proj_lookup_from_atom_ok` (`0-sorry`) for constructing the 8-entry radix-16
`ProjectiveNielsPoint` lookup table `[1·P, 2·P, ..., 8·P]` via `ProofLib.VDec` `LowIR` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromLookup

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edAdd edSmul)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Generated.Crypto (
  rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes length_fe51Bytes fe51Add fe51Sub fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edAddProjNielsSym edAddProjNielsSpec
  ProjNielsTable8 projNielsTableBytes projLookupFromSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51EdD2 fe51EdD2_tight bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (lit_bias16_k lit_mask51)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (bupd_uninit)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase (
  roData_edD2_ent ed51Valid_onCurve ed51Valid_T_wide
  edAsProjNiels_addXY_valid edSmul_one_eq edAdd_edSmul_succ ab_slot_bnd
  bv64_mul160_succ mul160_ne_1120_true mul160_ne_1120_false bias16_0_lit_eq mod64_51_eq zext64_19_eq
  ptsTo_fe51_u64x5 ptsTo_projNiels51_10u128 ptsTo_ed51_init_view
  length_projNielsTableBytes projNielsTableBytes_singleton
  projNielsTable_split_last projNielsTable_rem_split projNielsTable_join_10u128
  irFnOk_abiSret1 irReaches_nat_loop_tail
  wpOps_call_fe51Mul wpOps_call_edAddProjNiels wpOps_call_memcpy1280 wpOps_completed_to_ed51
)
open GeneratedLean.VDec.EdwardsLookupFromDecomp (
  edwardsLookupFromMachCFG edwardsLookupFromHints edwardsLookupFromIR
  edwardsLookupFrom_decompiled edwardsLookupFrom_all64
)

/-- Call-site byte offsets in `LookupTable<ProjectiveNielsPoint>::from`. -/
@[expose] def projLookupFromCallOffsets : List Nat :=
  [0xe4, 0x320, 0x334, 0x348, 0x358, 0x368, 0x43c, 0x4e8]

attribute [local irreducible]
  Ed51Valid Completed51Valid ProjNiels51Valid ProjNielsTable8 edSmul edOnCurve

private abbrev lookupFromAtom :=
  rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom

private def lookupCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl edwardsLookupFromMachCFG.symSigs [
    fun s => ∃ dst pA pB dA dB a b, s = VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = VDec.Lift.abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dq srcBs, s = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun _ => False
  ]

private theorem lookup_relocs_mem :
    ∀ r ∈ lookupFromAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ projLookupFromCallOffsets := by
  decide

private theorem lookup_blk2_loop {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (a8 a0 : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (hpt : Ed51Valid pt P)
    (hout_bnd : a8.toNat + 1280 ≤ 2 ^ 64) (hself_bnd : a0.toNat + 160 ≤ 2 ^ 64)
    (hd2_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 1776 ≤ 2 ^ 48) (n0 : ProjNiels51) (hn0 : ProjNiels51Valid n0 P)
    (Qpost Qtail : List VDec.IR.Val → SepProp)
    (hQ : Qpost [] =
      ((sepExists fun ns : List ProjNiels51 =>
          ⌜ProjNielsTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns)) ∗
        ptsTo a0 dqSelf (ed51Bytes pt)) ∗ ptsToUninit (ab 0) 1776 ∗ emp) :
    let d2Addr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id
    VDec.IR.IRReaches edwardsLookupFromIR (lookupCallees pl) ab Qpost 2
      [.i64 0#64, .i64 a0, .i64 a8]
      (ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
       ptsToUninit (ab 0 + 160#64) 1120 ∗ ptsToUninit (ab 0 + 1280#64) 496 ∗
       ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
       ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt)) Qtail := by
  intro d2Addr
  have hP := ed51Valid_onCurve hpt
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜1 ≤ ([n0] : List ProjNiels51).length ∧ ([n0] : List ProjNiels51).length ≤ 7 ∧
        ∀ j (hj : j < ([n0] : List ProjNiels51).length),
          ProjNiels51Valid ([n0] : List ProjNiels51)[j] (edSmul (j + 1) P)⌝ ∗
      ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ([n0] : List ProjNiels51).length)) (160 * (8 - ([n0] : List ProjNiels51).length)) ∗
      ptsToUninit (ab 0 + 1280#64) 496 ∗ ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (AtomSep.pure_sepConj_intro_left
      ⟨by simp, by simp, fun j hj => by
        have : j = 0 := by simp at hj; omega
        subst this; simpa [edSmul_one_eq hP] using hn0⟩ Entails.rfl) ?_
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (160 * (([n0] : List ProjNiels51).length - 1)) from rfl]
  refine irReaches_nat_loop_tail (α := List ProjNiels51)
    (measure := fun ns => 7 - ns.length)
    (argsOf := fun ns => [.i64 (BitVec.ofNat 64 (160 * (ns.length - 1))), .i64 a0, .i64 a8])
    (invOf := fun ns =>
      ⌜1 ≤ ns.length ∧ ns.length ≤ 7 ∧
        ∀ j (hj : j < ns.length), ProjNiels51Valid ns[j] (edSmul (j + 1) P)⌝ ∗
      ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ns.length)) (160 * (8 - ns.length)) ∗
      ptsToUninit (ab 0 + 1280#64) 496 ∗ ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt)) ?_ [n0]
  intro ns ih
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hge1, hle7, hvalid⟩
  let k := ns.length - 1
  have hk_len : ns.length = k + 1 := by omega
  let prev := ns[k]'(by omega)
  have hprev : ProjNiels51Valid prev (edSmul (k + 1) P) := hvalid k (by omega)
  ir_enter
  ir_alloca_split (ab 0 + 1280#64) [8, 16, 16, 16, 16, 16, 16, 16, 8, 40, 160, 160, 8]
  conv => arg 5; rw [projNielsTable_split_last hge1 hle7, projNielsTable_rem_split hge1 hle7]
  ir_alloca_split (ab 0 + BitVec.ofNat 64 (160 * (ns.length - 1)) + 160#64) [32, 32, 32, 32, 32]
  conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  apply wpOps_call_edAddProjNiels hpt hprev
    (ab_slot_bnd hab_bnd (off := 1608) (sz := 160) (by decide)) hself_bnd
    (ab_slot_bnd hab_bnd (off := 160 * k) (sz := 160) (by omega))
    (hargs := by simp only [VDec.IR.envGetList, VDec.IR.envGet, k])
    (hent := by sep_frame; exact Entails.rfl)
  intro c hc; ir_steps
  refine wpOps_completed_to_ed51 (dstOff := 1448) (compOff := 1608) hab_bnd (by decide) (by decide) hc
    (fun _ _ _ _ _ _ _ => ⟨_, _, _, _, _, _, _, rfl⟩) (by sep_frame; exact Entails.rfl) ?_
  intro ed' hed'
  have hpt' : Ed51Valid ed' (edSmul (k + 2) P) := by rwa [edAdd_edSmul_succ hP k (by omega)] at hed'
  ir_sep_rw [ptsTo_ed51_init_view (ab 0 + 1448#64) .full ed']
  conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  ir_alloca_reclaim (ab 0 + 1448#64) 120
  apply wpOps_call_fe51Mul (ed51Valid_T_wide hpt') fe51EdD2_tight.toWide
    (ab_slot_bnd hab_bnd (off := 1408) (by decide)) (ab_slot_bnd hab_bnd (off := 1568) (by decide)) hd2_bnd
    (hargs := by
      simp only [VDec.IR.envGetList, VDec.IR.envGet, lookupCallees, VDec.Lift.calleeEnvOfList,
        VDec.Lift.symAddrOfSigs, edwardsLookupFromMachCFG, LinkPlacement.targetBase,
        List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero]
      rfl)
    (hent := by sep_frame; exact Entails.rfl)
  intro T2d' hT2d'_t hT2d'_fp
  let nNext : ProjNiels51 := ⟨fe51Add ed'.X ed'.Y, fe51Sub ed'.Y ed'.X, ed'.Z, T2d'⟩
  have hnNext : ProjNiels51Valid nNext (edSmul (k + 2) P) := edAsProjNiels_addXY_valid hpt' hT2d'_t hT2d'_fp
  ir_sep_rw [ptsTo_fe51_u64x5 (ab 0 + 1408#64) .full T2d']
  repeat ir_step_mem
  conv =>
    arg 5
    simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero, AtomSep.Pure.word128OfBytesLE_leBytes128,
      bias16_0_lit_eq, lit_bias16_k, lit_mask51, mod64_51_eq, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_19_eq]
    dsimp only [k, prev]
  have hjoin := projNielsTable_join_10u128 (p := ab 0) hge1 hle7 nNext
  dsimp only [ptsToU128, nNext, fe51Add, fe51Sub, Field51Base.fe51WeakReduce] at hjoin
  simp only [BitVec.add_assoc] at hjoin
  ir_sep_rw [hjoin]
  ir_sep_apply (bupd_uninit (ab 0 + 1568#64) (fe51Bytes ed'.T) 40 (length_fe51Bytes _))
  ir_alloca_reclaim (ab 0 + 1280#64) 496
  ir_steps
  have hns'_len : (ns ++ [nNext]).length = ns.length + 1 := by simp
  have hvalid' : ∀ j (hj : j < (ns ++ [nNext]).length),
      ProjNiels51Valid (ns ++ [nNext])[j] (edSmul (j + 1) P) := fun j hj => by
    by_cases hlt : j < ns.length
    · simpa [List.getElem_append_left hlt] using hvalid j hlt
    · have : j = ns.length := by simp at hj; omega
      subst this; simpa [hk_len] using hnNext
  constructor
  · intro hbr
    have hlt6 := mul160_ne_1120_true (by omega) hbr
    rw [show BitVec.ofNat 64 (160 * (ns.length - 1)) + 160#64 =
          BitVec.ofNat 64 (160 * ((ns ++ [nNext]).length - 1)) by
        rw [hns'_len, hk_len, bv64_mul160_succ]; simp [k]]
    refine VDec.IR.IRReaches.conseq ?_ (ih (ns ++ [nNext]) (by simp; omega))
    simp only [hns'_len]
    exact Entails.trans (by sep_perm)
      (AtomSep.pure_sepConj_intro_left ⟨by omega, by omega, by simpa [hns'_len] using hvalid'⟩ Entails.rfl)
  · intro hbr
    have hlen7 : ns.length = 7 := by have := mul160_ne_1120_false (by omega) hbr; omega
    let ns8 := ns ++ [nNext]
    have hns8_len : ns8.length = 8 := by simp [ns8, hlen7]
    have htab8 : ProjNielsTable8 ns8 P := by
      unfold ProjNielsTable8; refine ⟨hns8_len, fun j hj => ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hvalid' j (by omega)
    ir_enter; ir_steps
    apply wpOps_call_memcpy1280 hns8_len hout_bnd
      (by simpa [BitVec.add_zero] using ab_slot_bnd hab_bnd (off := 0) (sz := 1280) (by decide))
      rfl (hent := by sep_frame; exact Entails.rfl)
    intro r0
    ir_sep_apply (bupd_uninit (ab 0) (projNielsTableBytes ns8) 1280 (by rw [length_projNielsTableBytes, hns8_len]))
    ir_alloca_reclaim (ab 0)
    apply VDec.IR.wpOps_nil_ret_intro; rw [hQ]
    have hex : ptsTo a8 .full (projNielsTableBytes ns8) ⊢
        sepExists fun ns : List ProjNiels51 => ⌜ProjNielsTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns) :=
      Entails.trans (AtomSep.pure_sepConj_intro_left htab8 Entails.rfl)
        (AtomSep.sepExists_intro (fun ns => ⌜ProjNielsTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns)) ns8)
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hex))
    sep_cancel

/-- Unified-`ctx` `AbiCallOk` contract for `LookupTable<ProjectiveNielsPoint>::from`. -/
theorem proj_lookup_from_atom_ok_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
      pl)
    (hro_d2 : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
    (hmul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hadd_proj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ projLookupFromCallOffsets,
      pl.veneerAt
        rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      ctx
      (projLookupFromSpec outPtr selfPtr dqSelf pt P) := by
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hro_d2)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcallees : VDec.Lift.CalleeAbiEnv onExit lookupFromAtom pl ctx 576
      edwardsLookupFromMachCFG.symSigs (lookupCallees pl) edwardsLookupFromMachCFG.sretSyms :=
    VDec.Lift.calleeAbiEnv_4
      (VDec.Lift.calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (lookup_relocs_mem r hr hk))
        (fun _ ⟨_, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [fe51MulSpec]; decide, hmul _ _ _ _ _ _ _⟩))
      (VDec.Lift.calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (lookup_relocs_mem r hr hk))
        (fun _ ⟨_, _, _, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [edAddProjNielsSpec]; decide, hadd_proj _ _ _ _ _ _ _ _ _⟩))
      (VDec.Lift.calleeEntryOk_abi rfl (fun r hr hk _ => hven r.offset (lookup_relocs_mem r hr hk))
        (fun _ ⟨_, _, hs⟩ => ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; decide, hmemcpy _ _⟩))
      VDec.Lift.calleeEntryOk_data
  refine VDec.Lift.liftFnAtom_abi_sret_sound
    lookupFromAtom edwardsLookupFromMachCFG
    { edwardsLookupFromHints with layout := { edwardsLookupFromHints.layout with maxCalleeStack := 576 } }
    edwardsLookupFromIR (lookupCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
      (projLookupFromSpec outPtr selfPtr dqSelf pt P))
    1 0 hcode
    (VDec.Lift.checkFnDecompiled_withMaxCalleeStack 576 edwardsLookupFrom_decompiled)
    (VDec.Lift.allBlockIn64_withMaxCalleeStack 576 edwardsLookupFrom_all64)
    rfl rfl rfl (by dsimp [AbiSpec.withPersCtx, projLookupFromSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret1; intro ab a8 a0
  have halloc : VDec.IR.allocasUninit ab edwardsLookupFromIR.allocas 0 = ptsToUninit (ab 0) 1776 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, projLookupFromSpec]; rw [halloc]
  ir_pure_left ⟨rfl, rfl, hpt, hout_bnd, hself_bnd⟩
  let d2Addr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id
  ir_sep_apply (roData_edD2_ent pl); ir_pure_left hd2_bnd
  refine VDec.IR.IRReaches.conseq (P' := ptsToUninit (ab 0) 1776 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗ ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (by sep_perm) (VDec.IR.IRReaches.ptsToUninit_va_bound (len := 1776) (by decide) fun hab_bnd => ?_)
  have hself120_bnd : (a0 + 120#64).toNat + 40 ≤ 2 ^ 64 := by
    have := a0.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  ir_enter
  ir_alloca_split (ab 0) [1280, 328, 120, 40, 8]
  ir_sep_rw [ptsTo_ed51_init_view a0 dqSelf pt]
  ir_steps
  apply wpOps_call_fe51Mul (ed51Valid_T_wide hpt) fe51EdD2_tight.toWide
    (ab_slot_bnd hab_bnd (off := 1728) (by decide)) hself120_bnd hd2_bnd
    (hargs := by
      simp only [VDec.IR.envGetList, VDec.IR.envGet, lookupCallees, VDec.Lift.calleeEnvOfList,
        VDec.Lift.symAddrOfSigs, edwardsLookupFromMachCFG, LinkPlacement.targetBase,
        List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero]
      rfl)
    (hent := by sep_frame; exact Entails.rfl)
  intro T2d0 hT2d0_t hT2d0_fp
  let n0 : ProjNiels51 := ⟨fe51Add pt.X pt.Y, fe51Sub pt.Y pt.X, pt.Z, T2d0⟩
  have hn0 : ProjNiels51Valid n0 P := edAsProjNiels_addXY_valid hpt hT2d0_t hT2d0_fp
  ir_sep_rw [ptsTo_fe51_u64x5 (ab 0 + 1728#64) .full T2d0]
  ir_steps; ir_enter; ir_steps
  conv =>
    arg 7
    simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero, AtomSep.Pure.word128OfBytesLE_leBytes128,
      bias16_0_lit_eq, lit_bias16_k, lit_mask51, mod64_51_eq, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_19_eq,
      BitVec.add_comm pt.Y.l0 pt.X.l0, BitVec.add_comm pt.Y.l1 pt.X.l1,
      BitVec.add_comm pt.Y.l2 pt.X.l2, BitVec.add_comm pt.Y.l3 pt.X.l3, BitVec.add_comm pt.Y.l4 pt.X.l4]
  ir_alloca_reclaim (ab 0 + 160#64) 1120
  ir_alloca_reclaim (ab 0 + 1280#64) 496
  have h0_fold := (ptsTo_projNiels51_10u128 (ab 0) .full n0).symm
  rw [← projNielsTableBytes_singleton n0] at h0_fold
  dsimp only [ptsToU128, n0, fe51Add, fe51Sub, Field51Base.fe51WeakReduce] at h0_fold
  ir_sep_rw [h0_fold, ← ptsTo_ed51_init_view a0 dqSelf pt]
  exact VDec.IR.IRReaches.conseq (by sep_perm)
    (lookup_blk2_loop ab a8 a0 dqSelf pt P hpt hout_bnd hself_bnd
      hd2_bnd hab_bnd n0 hn0 _ _ (by dsimp only [VDec.Lift.abiCallPostSret, AbiSpec.withPersCtx, projLookupFromSpec]; rfl))

/-- Separated-`ctx` `AbiCallOk` contract for `LookupTable<ProjectiveNielsPoint>::from`. -/
theorem proj_lookup_from_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul ctxAdd ctxMemcpy : SepProp}
    [SepPersistent ctxMul] [SepPersistent ctxAdd] [SepPersistent ctxMemcpy]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hAddProj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctxAdd
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hMemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMemcpy (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ projLookupFromCallOffsets,
      pl.veneerAt
        rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      (CodeAtomLoaded
          rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
          pl ∗
        RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
        ctxMul ∗ ctxAdd ∗ ctxMemcpy)
      (projLookupFromSpec outPtr selfPtr dqSelf pt P) :=
  proj_lookup_from_atom_ok_ctx outPtr selfPtr dqSelf pt P
    (by sep_cancel) (by sep_cancel)
    (fun _ _ _ _ _ _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hMul _ _ _ _ _ _ _))
    (fun _ _ _ _ _ _ _ _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hAddProj _ _ _ _ _ _ _ _ _))
    (fun _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hMemcpy _ _))
    hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromLookup
