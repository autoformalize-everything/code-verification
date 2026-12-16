/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.IPM -- proof-setup: allow-public-import
public import ProofLib.VDec.V2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import

/-!
# Shared VDec V2 Call Configuration, Tactics, & Spatial Helpers (`Protocol.VDecV2Base`)

Consolidates repeated VDec V2 `CallCfg` / `checkCall` / `checkTailCall` boilerplate, register-list
abbreviations (`g0..g6`, `gs0..gs4`), `v2_call_abi` / `v2_tail_abi` call macros, and common
`ptsTo` forgetting/splitting helpers across `LibsignalBinary/Proofs/Protocol/`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.VDecV2Base

open Arm64 (leBytes32 leBytes64)
open AtomSep (
  AbiFlavor Entails SepProp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add length_leBytes64
  bupd_mono bupd_frame_r pure_sepConj_elim_left sepConj_mono_left
)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal fnSpecAt_of_abiCallOk_ofAbiSpec)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open VDec.Lift (FnHints FnMachCFG)

/-! ## 1. Register-List Abbreviations & Parametric O(1) V2 `CallCfg` -/

abbrev g0 : List RegLoc := []
abbrev g1 : List RegLoc := [.x 0]
abbrev g2 : List RegLoc := [.x 0, .x 1]
abbrev g3 : List RegLoc := [.x 0, .x 1, .x 2]
abbrev g4 : List RegLoc := [.x 0, .x 1, .x 2, .x 3]
abbrev g5 : List RegLoc := [.x 0, .x 1, .x 2, .x 3, .x 4]
abbrev g6 : List RegLoc := [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5]

abbrev gs0 : List RegLoc := [.sret]
abbrev gs1 : List RegLoc := [.sret, .x 0]
abbrev gs2 : List RegLoc := [.sret, .x 0, .x 1]
abbrev gs3 : List RegLoc := [.sret, .x 0, .x 1, .x 2]
abbrev gs4 : List RegLoc := [.sret, .x 0, .x 1, .x 2, .x 3]

abbrev v2Cfg (pl : LinkPlacement) (m : FnMachCFG) (hints : FnHints)
    (mcs : Nat) (flavor : AbiFlavor := .sysv) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl m hints mcs flavor

abbrev v2StaticCfg (m : FnMachCFG) (hints : FnHints) : VDec.V2.CallCfg :=
  { symAddr := fun _ => 0#64
    symSig? := VDec.V2.symSigOfSigs m.symSigs
    maxCalleeStack := 0, maxTailStack := 0
    sretSyms := m.sretSyms
    retCount := hints.retRegs.length
    symSimdSig := VDec.Lift.symSimdSigOf m.symSimdSigs
    vretCount := hints.retVRegs.length }

abbrev v2Target (pl : LinkPlacement) (m : FnMachCFG) (sym : Nat) : BitVec 64 :=
  match m.symSigs[sym]? with
  | some (.sym s _, _, _) => pl.symAddr s
  | some (.atom id _, _, _) => pl.atomAddr id
  | none => 0#64

theorem v2CheckCall (m : FnMachCFG) (hints : FnHints) (pl : LinkPlacement)
    {mcs sym st : Nat} {aLocs rLocs : List RegLoc} {flavor : AbiFlavor}
    (h0 : (v2StaticCfg m hints).checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0, flavor := flavor } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkCall (v2Cfg pl m hints mcs flavor) (some sym)
      aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st, flavor := flavor }
      false 0 0 = true := by
  dsimp only [VDec.V2.arm64V2Arch, v2Cfg, v2StaticCfg, VDec.V2.CallCfg.ofFn,
    VDec.V2.CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨⟨h0.2.1.1, hle⟩, by cases flavor <;> rfl⟩⟩

theorem v2CheckTailCall (m : FnMachCFG) (hints : FnHints) (pl : LinkPlacement)
    {mcs sym st : Nat} {aLocs rLocs : List RegLoc} {flavor : AbiFlavor}
    (h0 : (v2StaticCfg m hints).checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0, flavor := flavor } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkTailCall (v2Cfg pl m hints mcs flavor) sym
      aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st, flavor := flavor } 0 0 = true :=
  VDec.V2.CallCfg.checkTailCall_of_checkCall (v2CheckCall m hints pl h0 hle)

/-! ## 2. Parametric V2 Call Macros -/

set_option hygiene false in
macro "v2_call_abi" m:ident hints:term:max mcs:term:max sym:num aLocs:ident rLocs:ident
    abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ $mcs := ?_
  swap
  $hst
  have hchk_tmp := VDecV2Base.v2CheckCall $m $hints pl (mcs := $mcs) (sym := $sym) (aLocs := $aLocs)
    (rLocs := $rLocs) (st := ($abi).stackNeed) (flavor := .sysv) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ AtomSep.ABI.V2.FnSpecAt onExit (VDecV2Base.v2Target pl $m $sym)
      (AtomSep.ABI.V2.CallSpec.ofAbiSpec
        { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit)
      { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  unfold VDecV2Base.v2Target $m at hcal_spec_tmp
  dsimp only at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (AtomSep.ABI.V2.CallSpec.ofAbiSpec
    { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [AtomSep.ABI.V2.CallSpec.ofAbiSpec,
    VDecV2Base.g0, VDecV2Base.g1, VDecV2Base.g2, VDecV2Base.g3, VDecV2Base.g4, VDecV2Base.g5, VDecV2Base.g6,
    VDecV2Base.gs0, VDecV2Base.gs1, VDecV2Base.gs2, VDecV2Base.gs3, VDecV2Base.gs4,
    AtomSep.ABI.V2.CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64,
    AtomSep.ABI.V2.writeGpr8]))

/-! ## 3. Shared Spatial Forgetting & Word-Split Helpers -/

theorem ptsTo_forget_u64 (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p (leBytes64 v); rw [length_leBytes64] at h; exact h

theorem ptsTo_forget_bytes (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hl : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  have h := ptsTo_uninit_of_full p bs; rwa [hl] at h

theorem ptsTo_forget_cursor (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) := by
  dsimp only [ProstBufCursorOwn]; refine pure_sepConj_elim_left fun _ => ?_
  have h1 : (ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢ |==> ptsToUninit slicePtr 16 := by
    have heq : (ptsToU64 slicePtr .full dataPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) =
        ptsTo slicePtr .full (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) := by
      rw [ptsTo_append (by simp), length_leBytes64]; rfl
    rw [heq]
    have hu := ptsTo_uninit_of_full slicePtr (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 bs.length))
    rw [List.length_append, length_leBytes64, length_leBytes64] at hu; exact hu
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

theorem ptsTo_forget_sliceRef (slicePtr p : BitVec 64) (len : Nat) :
    SliceRefOwn slicePtr p len ⊢ |==> ptsToUninit slicePtr 16 := by
  dsimp only [SliceRefOwn, ptsToU64]
  have ha := (ptsTo_append (addr := slicePtr) (dq := .full)
    (bs1 := leBytes64 p) (bs2 := leBytes64 (BitVec.ofNat 64 len)) (by simp)).symm
  rw [length_leBytes64] at ha; rw [ha]
  simpa using ptsTo_uninit_of_full slicePtr (leBytes64 p ++ leBytes64 (BitVec.ofNat 64 len))

theorem uninit16_split_8_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) = ptsToUninit p 16 :=
  (ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)).symm

theorem forget_slice16_pair (p d len : BitVec 64) :
    (ptsTo p .full (leBytes64 d) ∗ ptsTo (p + 8#64) .full (leBytes64 len)) ⊢ |==> ptsToUninit p 16 := by
  iStart as [h0 h1]
  iMod (ptsTo_forget_u64 p d) with [h0] as u0
  iMod (ptsTo_forget_u64 (p + 8#64) len) with [h1] as u1
  iModIntro; iDestruct (Entails.of_eq (uninit16_split_8_8 p)) with [u0 u1] as hu; iExact hu

theorem ptsToU64_zero_split (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 by decide, ptsTo_append (by decide)]; rfl

theorem ptsToU64_one_split (p : BitVec 64) :
    ptsToU64 p .full 1#64 = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 by decide, ptsTo_append (by decide)]; rfl

end LibsignalBinary.Proofs.Protocol.VDecV2Base
