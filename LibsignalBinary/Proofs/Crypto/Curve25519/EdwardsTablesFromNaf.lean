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
import GeneratedLean.VDec.EdwardsNaf5FromDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `NafLookupTable5<ProjectiveNielsPoint>::from` (`EdwardsTablesFromNaf`)

Proves `naf_lookup5_from_atom_ok_ctx` and `naf_lookup5_from_atom_ok` (`0-sorry`) for
constructing the 8-entry width-5 NAF `ProjectiveNielsPoint` lookup table `[1·P, 3·P, ..., 15·P]`
in `LibsignalBinary` via VDec (`GeneratedLean.VDec.EdwardsNaf5FromDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromNaf

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk AbiSpec Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 sepConj_mono_left sepConj_mono_right sepExists
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edAdd edSmul edOnCurve)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Generated.Crypto (
  rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom
)
open GeneratedLean.VDec.EdwardsNaf5FromDecomp (
  edwardsNaf5FromIR edwardsNaf5FromMachCFG edwardsNaf5FromHints
  edwardsNaf5From_decompiled edwardsNaf5From_all64
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes length_fe51Bytes fe51Add fe51Sub fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes length_ed51Bytes Proj51Point Proj51Valid proj51Bytes length_proj51Bytes
  Completed51Point Completed51Valid completed51Bytes ProjNiels51 ProjNiels51Valid projNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSym projDoubleSpec edAddProjNielsSym edAddProjNielsSpec
  ProjNielsNafTable8 projNielsTableBytes nafLookup5FromSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51EdD2 fe51EdD2_tight bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (lit_bias16_k lit_mask51)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  ed51Valid_to_proj51Valid bupd_uninit ptsTo_proj51_fields fe51Bytes_ptsTo16_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase (
  roData_edD2_ent ed51Valid_onCurve ed51Valid_T_wide
  edAsProjNiels_addXY_valid edSmul_one_eq edAdd_two_edSmul_naf ab_slot_bnd
  bv64_mul160_succ mul160_ne_1120_true mul160_ne_1120_false bias16_0_lit_eq mod64_51_eq zext64_19_eq
  ptsTo_fe51_u64x5 ptsTo_projNiels51_10u128 ptsTo_z4_fe51_3le128 ptsTo_2u64_le128
  ptsTo_ed51_init_view ptsTo_ed51_u128_view
  length_projNielsTableBytes projNielsTableBytes_singleton
  projNielsTable_split_last projNielsTable_rem_split projNielsTable_join_10u128
  irFnOk_abiSret1 irReaches_nat_loop_tail
  wpOps_call_fe51Mul wpOps_call_edAddProjNiels wpOps_call_projDouble wpOps_call_memcpy1280
  wpOps_completed_to_ed51
)

/-- Call-site byte offsets in `NafLookupTable5<ProjectiveNielsPoint>::from` (13 calls). -/
@[expose] def nafLookup5FromCallOffsets : List Nat :=
  [0xf0, 0x2cc, 0x2e0, 0x2f0, 0x300, 0x310, 0x32c, 0x340, 0x354, 0x364, 0x374, 0x44c, 0x4d0]

attribute [local irreducible]
  Ed51Valid Proj51Valid Completed51Valid ProjNiels51Valid ProjNielsNafTable8 edSmul edOnCurve

private abbrev nafAtom :=
  rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom

private def nafCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl edwardsNaf5FromMachCFG.symSigs [
    fun s => ∃ dst src dIn p Q, s = VDec.Lift.abiCallSpecSret 1 0 (projDoubleSpec dst src dIn p Q),
    fun s => ∃ dst pA pB dA dB a b, s = VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = VDec.Lift.abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dq srcBs, s = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun _ => False
  ]

private theorem naf_relocs_mem :
    ∀ r ∈ nafAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ nafLookup5FromCallOffsets := by
  decide

private theorem naf_blk2_loop {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (a8 a0 : BitVec 64) (dqSelf : Dfrac)
    (pt pt2 : Ed51Point) (P : EdPoint) (hP : edOnCurve P = true) (hpt2 : Ed51Valid pt2 (edAdd P P))
    (hout_bnd : a8.toNat + 1280 ≤ 2 ^ 64)
    (hd2_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 1936 ≤ 2 ^ 48) (n0 : ProjNiels51) (hn0 : ProjNiels51Valid n0 P)
    (Qpost Qtail : List VDec.IR.Val → SepProp)
    (hQ : Qpost [] =
      ((sepExists fun ns : List ProjNiels51 =>
          ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns)) ∗
        ptsTo a0 dqSelf (ed51Bytes pt)) ∗ ptsToUninit (ab 0) 1936 ∗ emp) :
    let d2Addr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id
    VDec.IR.IRReaches edwardsNaf5FromIR (nafCallees pl) ab Qpost 2 [.i64 0#64, .i64 a8]
      (ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
       ptsToUninit (ab 0 + 160#64) 1120 ∗ ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗
       ptsToUninit (ab 0 + 1440#64) 496 ∗ ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
       ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt)) Qtail := by
  intro d2Addr
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜1 ≤ ([n0] : List ProjNiels51).length ∧ ([n0] : List ProjNiels51).length ≤ 7 ∧
        ∀ j (hj : j < ([n0] : List ProjNiels51).length),
          ProjNiels51Valid ([n0] : List ProjNiels51)[j] (edSmul (2 * j + 1) P)⌝ ∗
      ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ([n0] : List ProjNiels51).length)) (160 * (8 - ([n0] : List ProjNiels51).length)) ∗
      ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗ ptsToUninit (ab 0 + 1440#64) 496 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗ ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (AtomSep.pure_sepConj_intro_left
      ⟨by simp, by simp, fun j hj => by
        have : j = 0 := by simp at hj; omega
        subst this; simpa [edSmul_one_eq hP] using hn0⟩ Entails.rfl) ?_
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (160 * (([n0] : List ProjNiels51).length - 1)) from rfl]
  refine irReaches_nat_loop_tail (α := List ProjNiels51)
    (measure := fun ns => 7 - ns.length)
    (argsOf := fun ns => [.i64 (BitVec.ofNat 64 (160 * (ns.length - 1))), .i64 a8])
    (invOf := fun ns =>
      ⌜1 ≤ ns.length ∧ ns.length ≤ 7 ∧
        ∀ j (hj : j < ns.length), ProjNiels51Valid ns[j] (edSmul (2 * j + 1) P)⌝ ∗
      ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ns.length)) (160 * (8 - ns.length)) ∗
      ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗ ptsToUninit (ab 0 + 1440#64) 496 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗ ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    ?_ [n0]
  intro ns ih
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hge1, hle7, hvalid⟩
  let k := ns.length - 1
  have hk_len : ns.length = k + 1 := by omega
  let prev := ns[k]'(by omega)
  have hprev : ProjNiels51Valid prev (edSmul (2 * k + 1) P) := hvalid k (by omega)
  ir_enter
  ir_alloca_split (ab 0 + 1440#64) [16, 16, 16, 16, 16, 16, 16, 8, 40, 160, 160, 16]
  conv => arg 5; rw [projNielsTable_split_last hge1 hle7, projNielsTable_rem_split hge1 hle7]
  ir_alloca_split (ab 0 + BitVec.ofNat 64 (160 * (ns.length - 1)) + 160#64) [32, 32, 32, 32, 32]
  conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  apply wpOps_call_edAddProjNiels hpt2 hprev
    (ab_slot_bnd hab_bnd (off := 1760) (sz := 160) (by decide))
    (ab_slot_bnd hab_bnd (off := 1280) (sz := 160) (by decide))
    (ab_slot_bnd hab_bnd (off := 160 * k) (sz := 160) (by omega))
    (hargs := by simp only [VDec.IR.envGetList, VDec.IR.envGet, k]) (hent := by sep_frame; exact Entails.rfl)
  intro c hc; ir_steps
  refine wpOps_completed_to_ed51 (dstOff := 1600) (compOff := 1760) hab_bnd (by decide) (by decide) hc
    (fun _ _ _ _ _ _ _ => ⟨_, _, _, _, _, _, _, rfl⟩) (by sep_frame; exact Entails.rfl) ?_
  intro ed' hed'
  have hpt' : Ed51Valid ed' (edSmul (2 * (k + 1) + 1) P) := by
    rwa [edAdd_two_edSmul_naf hP k (by omega)] at hed'
  ir_sep_rw [ptsTo_ed51_init_view (ab 0 + 1600#64) .full ed']
  conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  ir_alloca_reclaim (ab 0 + 1600#64) 120
  apply wpOps_call_fe51Mul (ed51Valid_T_wide hpt') fe51EdD2_tight.toWide
    (ab_slot_bnd hab_bnd (off := 1560) (by decide)) (ab_slot_bnd hab_bnd (off := 1720) (by decide)) hd2_bnd
    (hargs := by
      simp only [VDec.IR.envGetList, VDec.IR.envGet, nafCallees, VDec.Lift.calleeEnvOfList,
        VDec.Lift.symAddrOfSigs, edwardsNaf5FromMachCFG, LinkPlacement.targetBase,
        List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero]
      rfl)
    (hent := by sep_frame; exact Entails.rfl)
  intro T2d' hT2d'_t hT2d'_fp
  let nNext : ProjNiels51 := ⟨fe51Add ed'.X ed'.Y, fe51Sub ed'.Y ed'.X, ed'.Z, T2d'⟩
  have hnNext : ProjNiels51Valid nNext (edSmul (2 * (k + 1) + 1) P) :=
    edAsProjNiels_addXY_valid hpt' hT2d'_t hT2d'_fp
  ir_sep_rw [ptsTo_fe51_u64x5 (ab 0 + 1560#64) .full T2d']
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
  ir_sep_apply (bupd_uninit (ab 0 + 1720#64) (fe51Bytes ed'.T) 40 (length_fe51Bytes _))
  ir_alloca_reclaim (ab 0 + 1440#64) 496
  ir_steps
  have hns'_len : (ns ++ [nNext]).length = ns.length + 1 := by simp
  have hvalid' : ∀ j (hj : j < (ns ++ [nNext]).length),
      ProjNiels51Valid (ns ++ [nNext])[j] (edSmul (2 * j + 1) P) := fun j hj => by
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
    have htab8 : ProjNielsNafTable8 ns8 P := by
      unfold ProjNielsNafTable8; refine ⟨hns8_len, fun j hj => ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hvalid' j (by omega)
    ir_enter; ir_steps
    apply wpOps_call_memcpy1280 hns8_len hout_bnd
      (by simpa [BitVec.add_zero] using ab_slot_bnd hab_bnd (off := 0) (sz := 1280) (by decide))
      rfl (hent := by sep_frame; exact Entails.rfl)
    intro r0
    ir_sep_apply (bupd_uninit (ab 0) (projNielsTableBytes ns8) 1280 (by rw [length_projNielsTableBytes, hns8_len]))
    ir_sep_apply (bupd_uninit (ab 0 + 1280#64) (ed51Bytes pt2) 160 (length_ed51Bytes pt2))
    ir_alloca_reclaim (ab 0)
    apply VDec.IR.wpOps_nil_ret_intro; rw [hQ]
    have hex : ptsTo a8 .full (projNielsTableBytes ns8) ⊢
        sepExists fun ns : List ProjNiels51 => ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns) :=
      Entails.trans (AtomSep.pure_sepConj_intro_left htab8 Entails.rfl)
        (AtomSep.sepExists_intro (fun ns => ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns)) ns8)
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hex))
    sep_cancel

/-- Unified-`ctx` `AbiCallOk` contract for `NafLookupTable5<ProjectiveNielsPoint>::from`. -/
theorem naf_lookup5_from_atom_ok_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
      pl)
    (hro_d2 : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
    (hmul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdouble : ∀ (dst src : BitVec 64) (dIn : Dfrac) (p : Proj51Point) (Q : EdPoint),
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hadd_proj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ nafLookup5FromCallOffsets,
      pl.veneerAt
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      ctx
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P) := by
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hro_d2)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcallees : VDec.Lift.CalleeAbiEnv onExit nafAtom pl ctx 576
      edwardsNaf5FromMachCFG.symSigs (nafCallees pl) edwardsNaf5FromMachCFG.sretSyms :=
    VDec.Lift.calleeAbiEnv_ofList fun i _ h => by
      match i with
      | 0 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (naf_relocs_mem r hr hk))
          (fun _ ⟨_, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [projDoubleSpec]; decide, hdouble _ _ _ _ _⟩)
      | 1 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (naf_relocs_mem r hr hk))
          (fun _ ⟨_, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [fe51MulSpec]; decide, hmul _ _ _ _ _ _ _⟩)
      | 2 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (naf_relocs_mem r hr hk))
          (fun _ ⟨_, _, _, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [edAddProjNielsSpec]; decide, hadd_proj _ _ _ _ _ _ _ _ _⟩)
      | 3 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi rfl (fun r hr hk _ => hven r.offset (naf_relocs_mem r hr hk))
          (fun _ ⟨_, _, hs⟩ => ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; decide, hmemcpy _ _⟩)
      | 4 => cases h; exact VDec.Lift.calleeEntryOk_data
      | _ + 5 => cases h
  refine VDec.Lift.liftFnAtom_abi_sret_sound
    nafAtom edwardsNaf5FromMachCFG
    { edwardsNaf5FromHints with layout := { edwardsNaf5FromHints.layout with maxCalleeStack := 576 } }
    edwardsNaf5FromIR (nafCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P))
    1 0 hcode
    (VDec.Lift.checkFnDecompiled_withMaxCalleeStack 576 edwardsNaf5From_decompiled)
    (VDec.Lift.allBlockIn64_withMaxCalleeStack 576 edwardsNaf5From_all64)
    rfl rfl rfl (by dsimp [AbiSpec.withPersCtx, nafLookup5FromSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret1; intro ab a8 a0
  have halloc : VDec.IR.allocasUninit ab edwardsNaf5FromIR.allocas 0 = ptsToUninit (ab 0) 1936 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, nafLookup5FromSpec]; rw [halloc]
  ir_pure_left ⟨rfl, rfl, hpt, hout_bnd, hself_bnd⟩
  have hP := ed51Valid_onCurve hpt
  let d2Addr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id
  ir_sep_apply (roData_edD2_ent pl); ir_pure_left hd2_bnd
  refine VDec.IR.IRReaches.conseq (P' := ptsToUninit (ab 0) 1936 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗ ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (by sep_perm) (VDec.IR.IRReaches.ptsToUninit_va_bound (len := 1936) (by decide) fun hab_bnd => ?_)
  have hself120_bnd : (a0 + 120#64).toNat + 40 ≤ 2 ^ 64 := by
    have := a0.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  ir_enter
  ir_alloca_split (ab 0) [1280, 160, 160, 120, 40, 120, 40, 16]
  ir_sep_rw [ptsTo_ed51_init_view a0 dqSelf pt]
  ir_steps
  apply wpOps_call_fe51Mul (ed51Valid_T_wide hpt) fe51EdD2_tight.toWide
    (ab_slot_bnd hab_bnd (off := 1880) (by decide)) hself120_bnd hd2_bnd
    (hargs := by
      simp only [VDec.IR.envGetList, VDec.IR.envGet, nafCallees, VDec.Lift.calleeEnvOfList,
        VDec.Lift.symAddrOfSigs, edwardsNaf5FromMachCFG, LinkPlacement.targetBase,
        List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero]
      rfl)
    (hent := by sep_frame; exact Entails.rfl)
  intro T2d0 hT2d0_t hT2d0_fp
  let n0 : ProjNiels51 := ⟨fe51Add pt.X pt.Y, fe51Sub pt.Y pt.X, pt.Z, T2d0⟩
  have hn0 : ProjNiels51Valid n0 P := edAsProjNiels_addXY_valid hpt hT2d0_t hT2d0_fp
  conv => arg 5; simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [ptsTo_z4_fe51_3le128 (ab 0 + 1872#64) pt.Z.l4 T2d0]
  ir_steps
  conv => arg 5; simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  ir_sep_rw [ptsTo_2u64_le128 (ab 0 + 1760#64) .full, ptsTo_2u64_le128 (ab 0 + 1776#64) .full,
    ptsTo_2u64_le128 (ab 0 + 1792#64) .full, ptsTo_2u64_le128 (ab 0 + 1808#64) .full,
    ptsTo_2u64_le128 (ab 0 + 1824#64) .full,
    ← ptsTo_ed51_init_view a0 dqSelf pt, ptsTo_ed51_u128_view a0 dqSelf pt]
  ir_steps; ir_enter; ir_steps
  conv =>
    arg 5
    simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero, AtomSep.Pure.word128OfBytesLE_leBytes128,
      bias16_0_lit_eq, lit_bias16_k, lit_mask51, mod64_51_eq, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_19_eq,
      BitVec.add_comm pt.Y.l0 pt.X.l0, BitVec.add_comm pt.Y.l1 pt.X.l1,
      BitVec.add_comm pt.Y.l2 pt.X.l2, BitVec.add_comm pt.Y.l3 pt.X.l3, BitVec.add_comm pt.Y.l4 pt.X.l4]
  ir_alloca_reclaim (ab 0 + 160#64) 1120
  ir_alloca_reclaim (ab 0 + 1760#64) 160
  let pProj : Proj51Point := ⟨pt.X, pt.Y, pt.Z⟩
  have h0_fold := (ptsTo_projNiels51_10u128 (ab 0) .full n0).symm
  rw [← projNielsTableBytes_singleton n0] at h0_fold
  dsimp only [ptsToU128, n0, fe51Add, fe51Sub, Field51Base.fe51WeakReduce] at h0_fold
  have hp_fold := (ptsTo_proj51_fields (ab 0 + 1600#64) .full pProj).symm
  rw [fe51Bytes_ptsTo16_eq (ab 0 + 1600#64), fe51Bytes_ptsTo16_eq (ab 0 + 1600#64 + 40#64),
      fe51Bytes_ptsTo16_eq (ab 0 + 1600#64 + 80#64)] at hp_fold
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] at hp_fold
  ir_sep_rw [h0_fold, ← ptsTo_ed51_u128_view a0 dqSelf pt, hp_fold]
  apply wpOps_call_projDouble (ed51Valid_to_proj51Valid hpt)
    (ab_slot_bnd hab_bnd (off := 1760) (by decide)) (ab_slot_bnd hab_bnd (off := 1600) (by decide))
    (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro c2 hc2; ir_steps
  refine wpOps_completed_to_ed51 (dstOff := 1280) (compOff := 1760) hab_bnd (by decide) (by decide) hc2
    (fun _ _ _ _ _ _ _ => ⟨_, _, _, _, _, _, _, rfl⟩) (by sep_frame; exact Entails.rfl) ?_
  intro pt2 hpt2
  ir_sep_apply (bupd_uninit (ab 0 + 1600#64) (proj51Bytes pProj) 120 (length_proj51Bytes pProj))
  ir_alloca_reclaim (ab 0 + 1440#64) 496
  ir_steps
  exact VDec.IR.IRReaches.conseq (by sep_perm)
    (naf_blk2_loop ab a8 a0 dqSelf pt pt2 P hP hpt2 hout_bnd
      hd2_bnd hab_bnd n0 hn0 _ _ (by dsimp only [VDec.Lift.abiCallPostSret, AbiSpec.withPersCtx, nafLookup5FromSpec]; rfl))

/-- Separated-`ctx` `AbiCallOk` contract for `NafLookupTable5<ProjectiveNielsPoint>::from`. -/
theorem naf_lookup5_from_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul ctxDouble ctxAdd ctxMemcpy : SepProp}
    [SepPersistent ctxMul] [SepPersistent ctxDouble] [SepPersistent ctxAdd] [SepPersistent ctxMemcpy]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hDouble : ∀ (dst src : BitVec 64) (dIn : Dfrac) (p : Proj51Point) (Q : EdPoint),
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctxDouble (projDoubleSpec dst src dIn p Q))
    (hAddProj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctxAdd
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hMemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMemcpy (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ nafLookup5FromCallOffsets,
      pl.veneerAt
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      (CodeAtomLoaded
          rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
          pl ∗
        RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
        ctxMul ∗ ctxDouble ∗ ctxAdd ∗ ctxMemcpy)
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P) :=
  naf_lookup5_from_atom_ok_ctx outPtr selfPtr dqSelf pt P
    (by sep_cancel) (by sep_cancel)
    (fun _ _ _ _ _ _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hMul _ _ _ _ _ _ _))
    (fun _ _ _ _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hDouble _ _ _ _ _))
    (fun _ _ _ _ _ _ _ _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hAddProj _ _ _ _ _ _ _ _ _))
    (fun _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hMemcpy _ _))
    hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromNaf
