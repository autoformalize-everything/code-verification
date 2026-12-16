/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group4
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group5
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6

/-!
# SPQR v1.6.0 `States::from_pb` Top-Level `AbiCallOk` Contracts (**EXPORT 30**, `StatesFromPb`)

Assembles the `none` branch and all 11 jump-table arms (`0..10`, including untagged Arm `7`
`Ct1Sampled`) of `_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb`
(`spqrStatesFromPbSym`, `2,886` instructions) via `ProofLib.VDec.V2` into `0-sorry` atom-level
and symbol-level `AbiCallOk` contracts against `statesFromPbSpec` for [SPQR](.).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPb

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails AbiCallOk ptsTo ptsToU64 ptsToUninit
  sepConj_elim_left sepConj_elim_right
  sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open LibsignalBinary.Proofs.Spqr.Defs (spqrStatesFromPbSym)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn ChunkedKeysUnsampledPBOwn ChunkedCt1SampledPBOwn
  OptPolyEncoderPBOwn OptPolyDecoderPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (statesFromPbSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ct1SentFromPbAtom ekSentCt1RecvFromPbAtom
  statesFromPbAtom statesFromPbJtAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps
  V1StateAuthMaxOk leBytes64_length
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  SWP spqrStatesFromPb_v2_sound v1StateAuthMaxOk_of_budget
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1 (
  tagged2ArgBlock wp_entry_none wp_entry_arm0 wp_entry_tagged_2arg wp_entry_arm7
  wp_arm0_keysUnsampled wp_arm3_ct1Received wp_arm10_ct2Sampled
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2 (wp_arm5_noHeaderReceived wp_arm9_ct1Acknowledged)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3 (wp_arm4_ekSentCt1Received wp_arm6_headerReceived)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group4 (wp_arm1_keysSampled wp_arm8_ekReceivedCt1Sampled)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group5 (wp_arm2_headerSent)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6 (Arm7UcPBHeap unpack_arm7_uc_pb wp_arm7_ct1Sampled)

section TopContracts

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)
  (deps : SpqrStatesFromPbDeps F onExit pl ctx m)

private theorem wp_tagged_2arg_arm (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (a1 a2 a3 a4 a5 a6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10)
    (tailOff : BitVec 64) (tailLen : Nat) (Payload : SepProp)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (harm :
      (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗ Payload ∗
        ptsToUninit (pbPtr + tailOff) tailLen ∗ m.Heap physAvail slotsAvail ∗
        ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail
          (tagged2ArgBlock k) [.i64 pbPtr, .i64 sretPtr]) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      (∃ₛ tail : List (BitVec 8),
        ⌜pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
        ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k) ∗
        Payload ∗ ptsTo (pbPtr + tailOff) .full tail) ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail
        0 [.i64 sretPtr, .i64 pbPtr, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6,
           .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  iStart as [#hctx hsretU hpbOwn hheap ha0 ha1]
  iDestruct hpbOwn as ⟨%tail, %hp, htag, hpay, htail⟩
  iMod (ptsTo_uninit_of_full (pbPtr + tailOff) tail) with [htail] as htailU
  rw [hp.2]
  iApply (wp_entry_tagged_2arg deps allocaBase pbPtr sretPtr a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4 k hk
    (ptsToUninit sretPtr 0x3a0 ∗ Payload ∗ ptsToUninit (pbPtr + tailOff) tailLen ∗
      m.Heap physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8)
    pb physAvail slotsAvail hro ?_)
  · iFrame!
  · iStart as [#hctx htag [hsretU [hpay [htailU [hheap [ha0 ha1]]]]]]
    iMod (ptsTo_uninit_of_full pbPtr _) with [htag] as hpb0
    rw [leBytes64_length]
    iApply (harm)
    iFrame!

variable (hpl : SpqrStatesFromPbPlacement pl)
  (pbPtr sretPtr : BitVec 64)
  (pb : V1State)
  (physAvail slotsAvail : Nat)
include hpl

/-- Exact-budget `AbiCallOk` contract for `statesFromPbAtom` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_atom_ok_exact_of_deps
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb)
        (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl :=
    hctx.trans (sepConj_elim_left _ _)
  have hcode_eks : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _))
  have hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _)))
  have hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))
  refine spqrStatesFromPb_v2_sound m deps hpl pbPtr sretPtr pb physAvail slotsAvail hcode ?_
  intro allocaBase a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4 hab hpb_bnd _hpb_al hsret_bnd _hsret_al hphys hslots
  have hmax : V1StateAuthMaxOk pb := v1StateAuthMaxOk_of_budget deps pb physAvail hphys hmax_or
  rcases hpb : pb.innerState with _ | st
  · exact wp_entry_none deps allocaBase pbPtr sretPtr a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4
      pb physAvail slotsAvail hsret_bnd hpb hphys hslots
  · dsimp only [V1StatePBOwn]; rw [hpb]
    let go := wp_tagged_2arg_arm m deps allocaBase pbPtr sretPtr a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4
      pb physAvail slotsAvail
    cases st with
    | keysUnsampled v =>
      dsimp only
      iStart as [#hctx hsretU hpbOwn hheap ha0 ha1]
      iDestruct hpbOwn as ⟨%tail, %hp, htag, hv, htail⟩
      iApply (wp_entry_arm0 deps allocaBase pbPtr sretPtr a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4
        (ptsToUninit sretPtr 0x3a0 ∗ ChunkedKeysUnsampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
          (∃ₛ t : List (BitVec 8), ⌜t.length = 160⌝ ∗ ptsTo (pbPtr + 0x40#64) .full t) ∗
          m.Heap physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8)
        pb physAvail slotsAvail hro ?_)
      · iFrame!; iExists tail; iSplitL []; · iPureIntro; exact hp.2
        iExact htail
      · intro u1 u2
        iStart as [#hctx htag [hsretU [hv [htailE [hheap [ha0 ha1]]]]]]
        iApply (wp_arm0_keysUnsampled deps allocaBase pbPtr sretPtr a1 a2 a3 a4 a5 a6 u1 u2 v3 v4
          pb v physAvail slotsAvail hab hsret_bnd hpb hphys hslots hmax)
        iFrame!
    | keysSampled v =>
      exact go 1 (by decide) 0xa8#64 56 _ hro
        (wp_arm1_keysSampled deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
          hab hsret_bnd hpb hmax_or hphys hslots)
    | headerSent v =>
      exact go 2 (by decide) 0xb8#64 40 _ hro
        (wp_arm2_headerSent deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
          hab hsret_bnd hpb hmax_or hphys hslots)
    | ct1Received v =>
      exact go 3 (by decide) 0xa8#64 56 _ hro
        (wp_arm3_ct1Received deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail
          hpl hctx hab hsret_bnd hpb hmax hphys hslots)
    | ekSentCt1Received v =>
      exact go 4 (by decide) 0x98#64 72 _ hro
        (wp_arm4_ekSentCt1Received deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
          hpl hcode_eks hab hsret_bnd hpb hmax_or hphys hslots)
    | noHeaderReceived v =>
      exact go 5 (by decide) 0x68#64 120 _ hro
        (wp_arm5_noHeaderReceived deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
          hab hsret_bnd hpb hmax hphys hslots)
    | headerReceived v =>
      exact go 6 (by decide) 0x80#64 96 _ hro
        (wp_arm6_headerReceived deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
          hab hsret_bnd hpb hmax_or hphys hslots)
    | ct1Sampled v =>
      dsimp only [ChunkedCt1SampledPBOwn]
      iStart as [#hctx hsretU [%_hpb2 [huc [henc hdec]]] hheap ha0 ha1]
      iDestruct (unpack_arm7_uc_pb m pbPtr v.uc) with [huc] as ⟨%w0, %mid120, %hp7, hw0, hmid, hucH⟩
      rcases hp7 with ⟨hne2, hge11, h120⟩
      iApply (wp_entry_arm7 deps allocaBase pbPtr sretPtr w0 a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4
        (ptsToUninit sretPtr 0x3a0 ∗ ptsTo (pbPtr + 8#64) .full mid120 ∗
          Arm7UcPBHeap m v.uc w0 mid120 ∗
          OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn m.Block (pbPtr + 0xb8#64) .full v.receivingEk ∗
          m.Heap physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8)
        pb physAvail slotsAvail hro hne2 hge11 ?_)
      · iFrame!
      · iStart as [#hctx hw0 [hsretU [hmid [hucH [henc [hdec [hheap [ha0 ha1]]]]]]]]
        iApply (wp_arm7_ct1Sampled deps allocaBase pbPtr sretPtr pb physAvail slotsAvail
          hpl hcode_ct1 v w0 mid120 hab hsret_bnd hpb_bnd hpb hmax_or hphys hslots h120)
        iFrame!
    | ekReceivedCt1Sampled v =>
      exact go 8 (by decide) 0xc0#64 32 _ hro
        (wp_arm8_ekReceivedCt1Sampled deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
          hab hsret_bnd hpb hmax_or hphys hslots)
    | ct1Acknowledged v =>
      exact go 9 (by decide) 0xb0#64 48 _ hro
        (wp_arm9_ct1Acknowledged deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
          hpl hcode_ct1 hab hsret_bnd hpb hmax hphys hslots)
    | ct2Sampled v =>
      exact go 10 (by decide) 0x78#64 104 _ hro
        (wp_arm10_ct2Sampled deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail
          hab hpb_bnd hsret_bnd hpb hmax hphys hslots)

/-- Monotone-budget `AbiCallOk` contract for `statesFromPbAtom` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_atom_ok_of_deps
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesFromPbStackNeed deps))
    hstk_le (fun rb => ?_) (fun _ _ => ?_)
    (states_from_pb_atom_ok_exact_of_deps m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx)
  · dsimp only [statesFromPbSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, hx8, hb0, ha0, hb8, ha8, hp, hs⟩ =>
      pure_sepConj_intro_left
        ⟨hx0, hx8, hb0, ha0, hb8, ha8, Nat.le_trans hphys_le hp, Nat.le_trans hslots_le hs⟩
        Entails.rfl
  · dsimp only [statesFromPbSpec]
    refine sepExists_elim fun pa => Entails.trans ?_ (sepExists_intro _ pa)
    refine sepExists_elim fun sa => Entails.trans ?_ (sepExists_intro _ sa)
    exact pure_sepConj_elim_left fun ⟨hp, hs⟩ =>
      pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Symbol-level `AbiCallOk` contract for **EXPORT 30** `spqrStatesFromPbSym` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_sym_ok_of_deps
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_states_from_pb]
  exact states_from_pb_atom_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed hmax_or hphys_le hslots_le hstk_le hctx

/-- Unbundled atom-level `AbiCallOk` contract for `States::from_pb` (`statesFromPbAtom`). -/
theorem states_from_pb_atom_ok
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_atom_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed hmax_or hphys_le hslots_le hstk_le hctx

/-- Symbol-level `@[fn_spec]` `AbiCallOk` contract for **EXPORT 30** `spqrStatesFromPbSym`
(`_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb`). -/
@[fn_spec "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb"]
theorem states_from_pb_sym_ok
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_sym_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed hmax_or hphys_le hslots_le hstk_le hctx

/-- Alias of `states_from_pb_sym_ok` matching the `spqr_*_sym_ok` top-level export convention. -/
theorem spqr_states_from_pb_sym_ok
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_sym_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed hmax_or hphys_le hslots_le hstk_le hctx

end TopContracts

end LibsignalBinary.Proofs.Spqr.StatesFromPb
