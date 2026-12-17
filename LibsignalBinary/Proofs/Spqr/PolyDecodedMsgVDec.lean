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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Focus
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrPolyDecodedMsgDecomp

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` VDec Core Proof (`PolyDecodedMsgVDec`)

Allocator-parametric VDec proof (`poly_decoder_decoded_msg_vdec_core`) of
`<PolyDecoder as Decoder>::decoded_message` (`polyDecoderDecodedMsgAtom`),
abstracting over `AllocIface` and CPU-feature invariant `cpuInv`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgVDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit emp
  bupd_intro bupd_mono bupd_sepConj bupd_frame_l bupd_frame_r
  sepConj_emp emp_sepConj sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_elim
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rustAllocSym rustDeallocSym rustNoAllocShimSym)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt Poly SortedSetPt PolyDecoder USIZE_MAX u16ToBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord PolyOwn PolyDecoderOwn SortedSetSliceOwn
  SpqrOptByteVecOwn SpqrByteVecOwn SpqrFlatVecOwn
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderDecodedMsgAtom polyLagrangePrepAtom polyLagrangeCompAtom polyComputeAtAtom
  SortedSetPtWf PolyDecoderWf hwBisectLoop hwBinarySearch_eq_spec
  gf16ListLeBytes_cons gf16ListLeBytes_append ptListLeBytes_cons ptListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyEval (
  polyComputeAtVal polyComputeAt_eq_ok
  polyComputeAtPhysNeedGen polyComputeAtPhysCostGen polyComputeAtSlotsCostGen
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  polyLagrangePrepVal polyLagrangePrepVal_length PolyLagrangePrepRawPostGen
)
open LibsignalBinary.Proofs.Spqr.PolyInterp (polyLagrangeCompVal polyLagrangeCompVal_length)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (
  collectPointsVecsPure collectPointsVecs_eq_ok collectPointsVecsPure_true_fst
  collectPointsVecsPure_false_spec expectedPointsVecs expectedPointsVecs_length
  expectedPointsVecs_getD lagrangeInterpLoopPure polyLagrangeInterpVal
  polyLagrangeInterpVal_length lagrangeInterpolate_eq_ok nec_bounds_of_idx_lt
  decodedMsgCallOffsets SpqrPolyDecodedMsgPlacement SpqrDecodedMsgDeps
  SortedSetPtWithPtr SortedSetSliceWithPtrs sortedSetSliceOwn_to_withPtrs
  sortedSetSliceWithPtrs_to_own sortedSetSliceWithPtrs_focus
  PtRefSliceOwn ptRefSliceOwn_append ptRefSliceOwn_focus
  OptPolyOwn OptPolySliceOwn optPolySliceOwn_focus optPolySliceOwn_unfocus_set
  OptPolySlotReady OptPolySliceReady optPolyOwn_to_ready_gen optPolySliceOwn_to_ready_gen
  countNone_set_some
)
open VDec.IR (Val CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnvOn_ofList calleeEntryOkOn_abi calleeEntryOkOn_abi_atom
  calleeEntryOkOn_data abiCallSpec abiCallPost abiCallSpecSret abiCallPostSret
  irFnOkWith_abiSret1 liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_deadBlocks
)
open GeneratedLean.VDec.SpqrPolyDecodedMsgDecomp (
  spqrPolyDecodedMsgMachCFG spqrPolyDecodedMsgHints spqrPolyDecodedMsgIR
  spqrPolyDecodedMsg_decompiled spqrPolyDecodedMsg_all64
)

/-! ## 1. Public Callee & Core `AbiSpec` Contracts -/

public section

@[expose] def prepRawAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx)
    (outPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (pa sa prepSN : Nat) (cpuInv : SepProp) : AbiSpec where
  stackNeed := prepSN
  pre := fun rb =>
    let req := 2 * (pts.length + 1)
    ⌜rb.x0 = outPtr ∧ rb.x1 = ptsPtr ∧ rb.x2 = BitVec.ofNat 64 pts.length ∧
      req ≤ A.maxReq ∧ A.allocPhys req ≤ pa ∧ A.allocSlots req ≤ sa⌝ ∗
    ptsToUninit outPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ A.Heap pa sa ∗ cpuInv
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyLagrangePrepRawPostGen A.Block outPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    A.Heap (pa - A.allocPhys req) (sa - A.allocSlots req) ∗ cpuInv

@[expose] def compStepAbiSpec (workPtr ptsPtr : BitVec 64) (dq : Dfrac)
    (pts : List Pt) (k compSN : Nat) (cpuInv : SepProp) : AbiSpec where
  stackNeed := compSN
  pre := fun rb =>
    ⌜rb.x0 = workPtr ∧ rb.x1 = BitVec.ofNat 64 (pts.length + 1) ∧ rb.x2 = ptsPtr ∧
      rb.x3 = BitVec.ofNat 64 pts.length ∧ rb.x4 = BitVec.ofNat 64 k ∧ k < pts.length⌝ ∗
    ptsTo workPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
    ptsTo ptsPtr dq (ptListLeBytes pts) ∗ cpuInv
  post := fun _ _ =>
    ptsTo workPtr .full (gf16ListLeBytes (polyLagrangeCompVal (polyLagrangePrepVal pts) pts k).coefficients) ∗
    ptsTo ptsPtr dq (ptListLeBytes pts) ∗ cpuInv

@[expose] def evalStepAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx)
    (coeffsPtr : BitVec 64) (p : Poly) (x : GF16)
    (pa sa evalSN : Nat) (cpuInv : SepProp) : AbiSpec where
  stackNeed := evalSN
  pre := fun rb =>
    let len := p.coefficients.length
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 16 = x.value ∧
      coeffsPtr.toNat + 2 * len ≤ 2 ^ 64 ∧ 8 ≤ A.maxReq ∧ 2 * len ≤ A.maxReq ∧
      polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys len ≤ pa ∧
      polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots len ≤ sa⌝ ∗
    ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗ cpuInv ∗ A.Heap pa sa
  post := fun _ rb' =>
    let len := p.coefficients.length
    ⌜rb'.x0.truncate 16 = (polyComputeAtVal p x).value⌝ ∗
    ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗ cpuInv ∗
    A.Heap (pa - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund len)
      (sa - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots len)

@[expose] def dmCoreSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail totalPhys totalSlots mcs : Nat)
    (cpuInv : SepProp) : AbiSpec where
  stackNeed := 720 + mcs
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      dec.decodedMessage = .ok optMsg ∧ PolyDecoderWf dec ∧
      2 * dec.ptsNeeded ≤ A.maxReq ∧
      selfPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      totalPhys ≤ physAvail ∧ totalSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ PolyDecoderOwn A.Block selfPtr dqDec dec ∗
    A.Heap physAvail slotsAvail ∗ cpuInv
  post := fun _ _ =>
    SpqrOptByteVecOwn A.Block sretPtr .full optMsg ∗
    PolyDecoderOwn A.Block selfPtr dqDec dec ∗
    A.Heap (physAvail - totalPhys) (slotsAvail - totalSlots) ∗ cpuInv

end

/-! ## 2. Private VDec Setup & Pure/Slice Helpers -/

private def dmDeadBids : List Nat := [9, 58, 62, 65, 67, 68]
private def dmIR : VDec.IR.IRFn := spqrPolyDecodedMsgIR.markDeadBlocks dmDeadBids

private theorem dmIR_allocas : dmIR.allocas = [588] := rfl

private theorem dmLiveCallOffsets_subset :
    ∀ off ∈ (spqrPolyDecodedMsgMachCFG.markDeadBlocks dmDeadBids).liveCallOffsets,
      off ∈ decodedMsgCallOffsets := by decide

private def dmCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp) : CalleeEnv :=
  calleeEnvOfList pl spqrPolyDecodedMsgMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa sa A.allocStackNeed),
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (unifiedRdlDeallocNoRefundSpec A.Heap A.Block ptr req pa sa A.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False,
    fun _ => False,
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun _ => False,
    fun s => ∃ coeffsPtr p x pa sa, s = abiCallSpec 3 1 (evalStepAbiSpec A coeffsPtr p x pa sa evalSN cpuInv),
    fun s => ∃ outPtr ptsPtr pts pa sa, s = abiCallSpec 3 1 (prepRawAbiSpec A outPtr ptsPtr dqDec pts pa sa prepSN cpuInv),
    fun s => ∃ workPtr ptsPtr pts k, k < pts.length ∧ s = abiCallSpec 5 0 (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN cpuInv)
  ]

private theorem bv_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem ptsToU64_to_uninit (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 v)

private theorem ptsToU32_to_uninit (p : BitVec 64) (v : BitVec 32) : ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  unfold ptsToU32; simpa [AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full p (leBytes32 v)

private theorem ptsTo_pts_split_prefix (base : BitVec 64) (dq : Dfrac) (xs : List Pt) (k : Nat)
    (hk : k ≤ xs.length) (hbnd : 4 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (ptListLeBytes xs) =
      (ptsTo base dq (ptListLeBytes (xs.take k)) ∗
        ptsTo (base + BitVec.ofNat 64 (4 * k)) dq (ptListLeBytes (xs.drop k))) := by
  have hlen : (ptListLeBytes (xs.take k)).length = 4 * k := by
    rw [ptListLeBytes_length, List.length_take_of_le hk]; omega
  have htot : (ptListLeBytes (xs.take k)).length + (ptListLeBytes (xs.drop k)).length ≤ 2 ^ 64 := by
    rw [ptListLeBytes_length, ptListLeBytes_length, List.length_take_of_le hk, List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [ptListLeBytes_append, ptsTo_append htot, hlen]

private theorem ptsTo_pt_at (base : BitVec 64) (dq : Dfrac) (xs : List Pt) (idx : Nat)
    (hlt : idx < xs.length) (hbnd : 4 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (ptListLeBytes xs) =
      (ptsTo base dq (ptListLeBytes (xs.take idx)) ∗
        ptsToU16 (base + BitVec.ofNat 64 (4 * idx)) dq (xs[idx]'hlt).x.value ∗
        ptsToU16 (base + BitVec.ofNat 64 (4 * idx) + 2#64) dq (xs[idx]'hlt).y.value ∗
        ptsTo (base + BitVec.ofNat 64 (4 * (idx + 1))) dq (ptListLeBytes (xs.drop (idx + 1)))) := by
  rw [ptsTo_pts_split_prefix base dq xs idx (by omega) hbnd]
  have hdrop : xs.drop idx = (xs[idx]'hlt) :: xs.drop (idx + 1) := List.drop_eq_getElem_cons hlt
  rw [hdrop, ptListLeBytes_cons]
  have h1 : (leBytes16 (xs[idx]'hlt).x.value ++ leBytes16 (xs[idx]'hlt).y.value).length = 4 := by
    simp [leBytes16]
  have h2 : (ptListLeBytes (xs.drop (idx + 1))).length = 4 * (xs.length - (idx + 1)) := by
    rw [ptListLeBytes_length, List.length_drop]; omega
  rw [ptsTo_append (by rw [h1, h2]; omega), h1, bv_add_ofNat_add,
    show 4 * idx + 4 = 4 * (idx + 1) by omega,
    ptsTo_append (by simp [leBytes16]), show (leBytes16 (xs[idx]'hlt).x.value).length = 2 by simp [leBytes16]]
  unfold ptsToU16; sep_perm

private theorem u16_be_bytes_eq (v : BitVec 16) :
    u16ToBeBytes v =
      [(BitVec.zeroExtend 32 v >>> 8).truncate 8, (BitVec.zeroExtend 32 v).truncate 8] := by
  unfold u16ToBeBytes
  have h1 : BitVec.setWidth 8 (v >>> 8) = (BitVec.zeroExtend 32 v >>> 8).truncate 8 := by bv_omega
  have h2 : BitVec.setWidth 8 v = (BitVec.zeroExtend 32 v).truncate 8 := by bv_omega
  rw [h1, h2]

private theorem lsr4_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem and15_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) &&& 15#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64),
    show 15 % 2 ^ 64 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem shl1_ofNat64 {n : Nat} (_hn : 2 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem shl2_ofNat64 {n : Nat} (_hn : 4 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 2 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem shl4_ofNat64 {n : Nat} (_hn : n * 16 < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 4 = BitVec.ofNat 64 (n * 16) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem lsr1_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem condHolds_CS_subPState_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (b ≤ a) := by
  rw [AtomSep.conditionHolds_CS_subPState]; simp; omega

private theorem condHolds_CC_subPState_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (a < b) := by
  rw [AtomSep.conditionHolds_CC_subPState]; simp; omega

private theorem condHolds_EQ_subPState_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (a = b) := by
  rw [AtomSep.conditionHolds_EQ_subPState]
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he => by
      have := congrArg BitVec.toNat he; simp at this; omega
    simp [h, hne]

private theorem condHolds_NE_subPState_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (a ≠ b) := by
  rw [AtomSep.conditionHolds_NE_subPState]
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he => by
      have := congrArg BitVec.toNat he; simp at this; omega
    simp [h, hne]

private theorem condHolds_HI_subPState_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (b < a) := by
  rw [AtomSep.conditionHolds_HI_subPState]; simp; omega

private theorem condHolds_HI_subPState_u16 (a b : BitVec 16) :
    ConditionHolds .HI (AtomSep.subPState (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) =
      decide (b.toNat < a.toNat) := by
  rw [AtomSep.conditionHolds_HI_subPState]
  have h1 : (BitVec.zeroExtend 32 a).toNat = a.toNat := by
    unfold BitVec.zeroExtend; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))
  have h2 : (BitVec.zeroExtend 32 b).toNat = b.toNat := by
    unfold BitVec.zeroExtend; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))
  simp [BitVec.lt_def, h1, h2]

private theorem csinc_nec_eq (ptsNeeded i : Nat) (hi : i < 16) :
    (if ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 i) (BitVec.ofNat 64 (ptsNeeded % 16))) = true
     then BitVec.ofNat 64 (ptsNeeded / 16) else BitVec.ofNat 64 (ptsNeeded / 16) + 1#64) =
    BitVec.ofNat 64 (if i < ptsNeeded % 16 then ptsNeeded / 16 + 1 else ptsNeeded / 16) := by
  rw [condHolds_CS_subPState_u64 i (ptsNeeded % 16) (by omega) (by omega)]
  by_cases h : i < ptsNeeded % 16
  · have hle : ¬ (ptsNeeded % 16 ≤ i) := by omega
    simp [h, hle, BitVec.ofNat_add]
  · have hle : ptsNeeded % 16 ≤ i := by omega
    simp [h, hle]

private theorem and_isize_max_ofNat64 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

private theorem extractLsb'_xor {w : Nat} (off len : Nat) (a b : BitVec w) :
    BitVec.extractLsb' off len (a ^^^ b) =
      BitVec.extractLsb' off len a ^^^ BitVec.extractLsb' off len b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem leBytes16_xor (a b : BitVec 16) :
    leBytes16 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes16 a) (leBytes16 b) := by
  unfold Arm64.leBytes16; simp [extractLsb'_xor]

private theorem leBytes32_xor (a b : BitVec 32) :
    leBytes32 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes32 a) (leBytes32 b) := by
  unfold Arm64.leBytes32; simp [extractLsb'_xor]

private theorem leBytes64_xor (a b : BitVec 64) :
    leBytes64 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes64 a) (leBytes64 b) := by
  unfold Arm64.leBytes64; simp [extractLsb'_xor]

private theorem leBytes128_xor (a b : BitVec 128) :
    leBytes128 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes128 a) (leBytes128 b) := by
  unfold Arm64.leBytes128
  rw [extractLsb'_xor, extractLsb'_xor, leBytes64_xor, leBytes64_xor, ← List.zipWith_append (by simp)]

private theorem gf16ListLeBytes_zipWith_add :
    ∀ (xs ys : List GF16), xs.length = ys.length →
      gf16ListLeBytes (List.zipWith GF16.add xs ys) =
        List.zipWith (· ^^^ ·) (gf16ListLeBytes xs) (gf16ListLeBytes ys)
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.zipWith_cons_cons, gf16ListLeBytes_cons, GF16.add]
    rw [leBytes16_xor, gf16ListLeBytes_zipWith_add xs ys (by simp at h; exact h),
      ← List.zipWith_append (by rfl)]

private theorem simd_xor32_gf16_eq (xs ys : List GF16) (hx16 : xs.length = 16) (hy16 : ys.length = 16) :
    leBytes128 (word128OfBytesLE (gf16ListLeBytes xs) 0 ^^^ word128OfBytesLE (gf16ListLeBytes ys) 0) ++
      leBytes128 (word128OfBytesLE (gf16ListLeBytes xs) 16 ^^^ word128OfBytesLE (gf16ListLeBytes ys) 16) =
      gf16ListLeBytes (List.zipWith GF16.add xs ys) := by
  have hlenX : (gf16ListLeBytes xs).length = 32 := by rw [gf16ListLeBytes_length, hx16]
  have hlenY : (gf16ListLeBytes ys).length = 32 := by rw [gf16ListLeBytes_length, hy16]
  rw [leBytes128_xor, leBytes128_xor,
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    ← List.zipWith_append (by simp [hlenX, hlenY]),
    List.drop_zero, List.drop_zero, ← List.take_add, ← List.take_add,
    show 16 + 16 = 32 from rfl,
    List.take_of_length_le (by omega : (gf16ListLeBytes xs).length ≤ 32),
    List.take_of_length_le (by omega : (gf16ListLeBytes ys).length ≤ 32)]
  exact (gf16ListLeBytes_zipWith_add xs ys (by omega)).symm

private theorem zipWith_take_step {α β : Type} (f : α → β → α) (xs : List α) (ys : List β) (j s : Nat)
    (hlen : xs.length = ys.length) :
    List.zipWith f (xs.take j) (ys.take j) ++
      List.zipWith f ((xs.drop j).take s) ((ys.drop j).take s) ++ xs.drop (j + s) =
    List.zipWith f (xs.take (j + s)) (ys.take (j + s)) ++ xs.drop (j + s) := by
  rw [← List.zipWith_append (by simp [hlen]), ← List.take_add, ← List.take_add]

private theorem ptsTo_gf16_window (base : BitVec 64) (xs : List GF16) (j s : Nat)
    (hjs : j + s ≤ xs.length) (hbnd : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes xs) =
      (ptsTo base .full (gf16ListLeBytes (xs.take j)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * j)) .full (gf16ListLeBytes ((xs.drop j).take s)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * (j + s))) .full (gf16ListLeBytes (xs.drop (j + s)))) := by
  have hsplit : xs = xs.take j ++ (((xs.drop j).take s) ++ xs.drop (j + s)) := by
    rw [← List.append_assoc, ← List.take_add, List.take_append_drop]
  have hl1 : (gf16ListLeBytes (xs.take j)).length = 2 * j := by
    rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
  have hl2 : (gf16ListLeBytes ((xs.drop j).take s)).length = 2 * s := by
    rw [gf16ListLeBytes_length, List.length_take_of_le (by simp; omega)]; omega
  have hl3 : (gf16ListLeBytes (xs.drop (j + s))).length = 2 * (xs.length - (j + s)) := by
    rw [gf16ListLeBytes_length, List.length_drop]; omega
  conv => lhs; rw [hsplit]
  rw [gf16ListLeBytes_append, gf16ListLeBytes_append,
    ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1,
    ptsTo_append (by rw [hl2, hl3]; omega), hl2, bv_add_ofNat_add,
    show 2 * j + 2 * s = 2 * (j + s) by omega]

private theorem ptsTo_gf16_at (base : BitVec 64) (xs : List GF16) (j : Nat)
    (hj : j < xs.length) (hbnd : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes xs) =
      (ptsTo base .full (gf16ListLeBytes (xs.take j)) ∗
        ptsToU16 (base + BitVec.ofNat 64 (2 * j)) .full (xs[j]'hj).value ∗
        ptsTo (base + BitVec.ofNat 64 (2 * (j + 1))) .full (gf16ListLeBytes (xs.drop (j + 1)))) := by
  rw [ptsTo_gf16_window base xs j 1 (by omega) hbnd]
  have htake1 : (xs.drop j).take 1 = [xs[j]'hj] := by
    rw [List.drop_eq_getElem_cons hj]; rfl
  rw [htake1]; simp only [gf16ListLeBytes]; rfl

private theorem ptsTo_gf16_head_tail (base : BitVec 64) (w0 : GF16) (tail : List GF16)
    (hbnd : 2 * (tail.length + 1) ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes (w0 :: tail)) =
      (ptsToU16 base .full w0.value ∗ ptsTo (base + 2#64) .full (gf16ListLeBytes tail)) := by
  rw [gf16ListLeBytes_cons, ptsTo_append (by rw [gf16ListLeBytes_length]; change 2 + _ ≤ _; omega)]; rfl

private theorem ptRefSliceOwn_to_uninit (base : BitVec 64) :
    ∀ (xs : List (BitVec 64 × Nat)),
      xs.length * 16 ≤ 2 ^ 64 → PtRefSliceOwn base xs ⊢ |==> ptsToUninit base (xs.length * 16)
  | [], _ => by simp [PtRefSliceOwn, ptsToUninit_zero]; exact bupd_intro _
  | (p, n) :: rest, hbnd => by
    simp only [PtRefSliceOwn, List.length_cons] at hbnd ⊢
    have hu1 := ptsToU64_to_uninit base p
    have hu2 := ptsToU64_to_uninit (base + 8#64) (BitVec.ofNat 64 n)
    have hrec := ptRefSliceOwn_to_uninit (base + 16#64) rest (by omega)
    refine Entails.trans (sepConj_mono hu1 (Entails.trans (sepConj_mono hu2 hrec) (bupd_sepConj _ _)))
      (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    have ha1 : base + 8#64 = base + BitVec.ofNat 64 8 := rfl
    have ha2 : base + 16#64 = (base + BitVec.ofNat 64 8) + BitVec.ofNat 64 8 := by rw [bv_add_ofNat_add]
    rw [ha2, ← sepConj_assoc, ha1, ← ptsToUninit_add (by omega : 8 + 8 ≤ 2 ^ 64),
      show base + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = base + BitVec.ofNat 64 16 from by rw [bv_add_ofNat_add],
      ← ptsToUninit_add (by omega : 16 + rest.length * 16 ≤ 2 ^ 64),
      show 16 + rest.length * 16 = (rest.length + 1) * 16 by omega]
    exact Entails.rfl

private theorem simd_eor128_eq (a b : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 a b 0#128 = a ^^^ b := rfl

private theorem ptsTo_u64_pair_to_ptsTo16 (p v1 v2 : BitVec 64) :
    (ptsToU64 p .full v1 ∗ ptsToU64 (p + 8#64) .full v2) =
      ptsTo p .full (leBytes64 v1 ++ leBytes64 v2) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 v1).length = 8 by simp [leBytes64]]

private theorem word128_of_pair64 (v1 v2 : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 v1 ++ leBytes64 v2) 0) = leBytes64 v1 ++ leBytes64 v2 := by
  have hlen : (leBytes64 v1 ++ leBytes64 v2).length = 16 := by simp [leBytes64]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem umaddl_idx24 (idx : Nat) (h : idx < 16) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = BitVec.ofNat 64 (idx * 24) := by
  interval_cases idx <;> decide

private theorem mul24_idx (i : Nat) (h : i < 16) :
    BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (i * 24) := by
  interval_cases i <;> decide

private theorem mul24_add16_idx (i : Nat) (h : i < 16) :
    0x28#64 + BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 ((i + 1) * 24 + 16) := by
  interval_cases i <;> decide

private theorem word128_take16 (bs : List (BitVec 8)) :
    word128OfBytesLE (bs.take 16) 0 = word128OfBytesLE bs 0 := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
  simp [List.getD_eq_getElem?_getD]

private theorem word128_drop16 (bs : List (BitVec 8)) :
    word128OfBytesLE (bs.drop 16) 0 = word128OfBytesLE bs 16 := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ## 3. Exit, Drop, & Binary Search IR Lemmas -/

private theorem ir_exit_from_14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (pvPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hpv_ne : pvPtr ≠ 0#64)
    (hret : (A.Heap pa sa ∗ R) ⊢ post []) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
      (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 14 [.i64 16#64]
      (ptsToUninit (ab 0) 60 ∗
        ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
        ptsToUninit (ab 0 + 76#64) 512 ∗
        ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗ A.Heap pa sa ∗ R) := by
  let a0 := ab 0
  ir_enter; ir_steps
  ir_call (abiCallSpec 3 0 (unifiedRdlDeallocNoRefundSpec A.Heap A.Block pvPtr 256 pa sa A.freeStackNeed))
  ir_steps
  have hreclaim :
      (ptsToUninit a0 60 ∗ ptsToU64 (a0 + 60#64) .full 16#64 ∗
        ptsToU64 (a0 + 68#64) .full pvPtr ∗ ptsToUninit (a0 + 76#64) 512) ⊢
      |==> ptsToUninit a0 588 := by
    have hu1 := ptsToU64_to_uninit (a0 + 60#64) 16#64
    have hu2 := ptsToU64_to_uninit (a0 + 68#64) pvPtr
    refine Entails.trans
      (sepConj_mono_right _ (Entails.trans (sepConj_mono hu1 (Entails.trans (sepConj_mono_left _ hu2) (bupd_frame_r _ _))) (bupd_sepConj _ _)))
      (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [← sepConj_assoc, ← sepConj_assoc,
      show a0 + 60#64 = a0 + BitVec.ofNat 64 60 from rfl, ← ptsToUninit_add (by decide : 60 + 8 ≤ 2 ^ 64),
      show a0 + 68#64 = a0 + BitVec.ofNat 64 68 from rfl, ← ptsToUninit_add (by decide : 68 + 8 ≤ 2 ^ 64),
      show a0 + 76#64 = a0 + BitVec.ofNat 64 76 from rfl, ← ptsToUninit_add (by decide : 76 + 512 ≤ 2 ^ 64)]
    exact Entails.rfl
  refine VDec.IR.IRReaches.bupd (P' := post [] ∗ ptsToUninit a0 588) ?_ ?_
  · refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (bupd_intro (A.Heap pa sa ∗ R)) hreclaim)
        (Entails.trans (bupd_sepConj _ _) (bupd_mono (sepConj_mono_left _ hret))))
  · ir_enter; rw [dmIR_allocas]; dsimp only [VDec.IR.allocasUninit]; sep_perm

private theorem ir_drop_poly_slot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (bidChk bidFree bidNext off pa sa : Nat) (R : SepProp)
    (hchk : dmIR.blocks[bidChk]? = some {
      params := [],
      ops := [
        .pure (.allocaAddr 0 off) [], .load .X64 false true 0,
        .pure (.const64 0x1#64) [], .pure .sub64 [1, 0], .pure .subFlags64 [2, 1]
      ],
      term := .condBr (.flags .LT 0) bidNext [] bidFree [3] })
    (hfree : dmIR.blocks[bidFree]? = some {
      params := [.i64],
      ops := [
        .pure (.allocaAddr 0 (off + 8)) [], .load .X64 false true 0,
        .pure (.shl64Imm 1) [2], .pure (.const32 0x2#32) [],
        .pure .zext32to64 [0], .call 1 [3, 2, 0] 0
      ],
      term := .jump bidNext [] })
    (hcont : IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post bidNext []
      (ptsToUninit (ab 0 + BitVec.ofNat 64 off) 24 ∗ A.Heap pa sa ∗ R)) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post bidChk []
      (OptPolySlotReady A.Block (ab 0 + BitVec.ofNat 64 off) ∗ A.Heap pa sa ∗ R) := by
  let a0 := ab 0
  unfold OptPolySlotReady
  ir_exists capW; ir_exists cap; ir_exists bufPtr
  ir_pure_left ⟨h24, hcase⟩
  refine VDec.IR.IRReaches.step hchk ?_
  ir_steps
  ir_branch_nat hlt
  · rcases hcase with ⟨hcap0, _⟩ | ⟨_, _, hcapW, hslt_f, _⟩
    · subst hcap0; simp only [↓reduceIte]
      ir_sep_rw [ptsToU64_to_uninit (ab 0 + BitVec.ofNat 64 off) capW]
      have hjoin : (ptsToUninit (ab 0 + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 off + 8#64) 16) =
          ptsToUninit (ab 0 + BitVec.ofNat 64 off) 24 := by
        rw [show ab 0 + BitVec.ofNat 64 off + 8#64 = (ab 0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 8 from rfl,
          ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
      ir_sep_rw [hjoin]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hcont
    · rw [hcapW, BitVec.slt_eq_decide] at hslt_f; rw [hcapW] at hlt
      simp only [decide_eq_false_iff_not] at hslt_f; exact absurd hlt hslt_f
  · rcases hcase with ⟨_, hslt_t⟩ | ⟨hcap_pos, h2cap, hcapW, _, hbuf_ne⟩
    · rw [BitVec.slt_eq_decide] at hslt_t; simp only [decide_eq_true_eq] at hslt_t; omega
    · have hcap_ne : cap ≠ 0 := by omega
      simp only [hcap_ne, ↓reduceIte]
      refine VDec.IR.IRReaches.step hfree ?_
      have haddr8 : ab 0 + BitVec.ofNat 64 (off + 8) = (ab 0 + BitVec.ofNat 64 off) + 8#64 := by
        rw [bv_add_ofNat_add]
      ir_sep_rw [show ptsToU64 ((ab 0 + BitVec.ofNat 64 off) + 8#64) .full bufPtr =
          ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 8)) .full bufPtr by rw [haddr8]]
      ir_steps
      have hshl : capW <<< 1 = BitVec.ofNat 64 (cap * 2) := by
        rw [hcapW]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hreq_toNat : (capW <<< 1).toNat = cap * 2 := by
        rw [hshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      ir_call (abiCallSpec 3 0 (unifiedRdlDeallocNoRefundSpec A.Heap A.Block bufPtr (cap * 2) pa sa A.freeStackNeed))
      ir_steps
      refine VDec.IR.IRReaches.bupd ?_ hcont
      have hu1 := ptsToU64_to_uninit (a0 + BitVec.ofNat 64 off) capW
      have hu2 := ptsToU64_to_uninit (a0 + BitVec.ofNat 64 (off + 8)) bufPtr
      have hjoin :
          (ptsToU64 (a0 + BitVec.ofNat 64 off) .full capW ∗
            ptsToU64 (a0 + BitVec.ofNat 64 (off + 8)) .full bufPtr ∗
            ptsToUninit ((a0 + BitVec.ofNat 64 off) + 16#64) 8) ⊢
          |==> ptsToUninit (a0 + BitVec.ofNat 64 off) 24 := by
        refine Entails.trans (sepConj_mono hu1 (Entails.trans (sepConj_mono_left _ hu2) (bupd_frame_r _ _)))
          (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
        rw [show a0 + BitVec.ofNat 64 (off + 8) = (a0 + BitVec.ofNat 64 off) + 8#64 from haddr8, ← sepConj_assoc,
          show (a0 + BitVec.ofNat 64 off) + 8#64 = (a0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 8 from rfl,
          ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
          show (a0 + BitVec.ofNat 64 off) + 16#64 = (a0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 16 from rfl,
          ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
        exact Entails.rfl
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hjoin) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

private theorem ir_exit_from_72 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (pvPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hpv_ne : pvPtr ≠ 0#64)
    (hret : (A.Heap pa sa ∗ R) ⊢ post []) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
      (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 72 []
      (ptsToUninit (ab 0) 60 ∗
        ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
        ptsToUninit (ab 0 + 76#64) 32 ∗
        OptPolySliceReady A.Block (ab 0 + 108#64) 15 ∗
        ptsToUninit (ab 0 + 468#64) 120 ∗
        ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗ A.Heap pa sa ∗ R) := by
  let a0 := ab 0
  have hgo : ∀ (bidChk bidFree bidNext off k n : Nat) (F : SepProp),
      n + 24 ≤ 2 ^ 64 → off = 76 + n →
      dmIR.blocks[bidChk]? = some {
        params := [],
        ops := [.pure (.allocaAddr 0 off) [], .load .X64 false true 0, .pure (.const64 0x1#64) [],
          .pure .sub64 [1, 0], .pure .subFlags64 [2, 1]],
        term := .condBr (.flags .LT 0) bidNext [] bidFree [3] } →
      dmIR.blocks[bidFree]? = some {
        params := [.i64],
        ops := [.pure (.allocaAddr 0 (off + 8)) [], .load .X64 false true 0, .pure (.shl64Imm 1) [2],
          .pure (.const32 0x2#32) [], .pure .zext32to64 [0], .call 1 [3, 2, 0] 0],
        term := .jump bidNext [] } →
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
        (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) bidNext []
        (ptsToUninit (a0 + 76#64) (n + 24) ∗
          OptPolySliceReady A.Block (a0 + BitVec.ofNat 64 (off + 24)) k ∗ A.Heap pa sa ∗ F) →
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
        (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) bidChk []
        (ptsToUninit (a0 + 76#64) n ∗
          OptPolySliceReady A.Block (a0 + BitVec.ofNat 64 off) (k + 1) ∗ A.Heap pa sa ∗ F) := by
    intro bidChk bidFree bidNext off k n F hle hoff hchk hfree hnext
    dsimp only [OptPolySliceReady]; rw [bv_add_ofNat_add]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (ir_drop_poly_slot A dqDec prepSN compSN evalSN cpuInv ab _ bidChk bidFree bidNext off pa sa
        (ptsToUninit (a0 + 76#64) n ∗ OptPolySliceReady A.Block (a0 + BitVec.ofNat 64 (off + 24)) k ∗ F)
        hchk hfree ?_)
    refine VDec.IR.IRReaches.conseq ?_ hnext
    have ha : a0 + BitVec.ofNat 64 off = (a0 + 76#64) + BitVec.ofNat 64 n := by
      rw [hoff, ← bv_add_ofNat_add]
    have hmerge : (ptsToUninit (a0 + 76#64) n ∗ ptsToUninit (a0 + BitVec.ofNat 64 off) 24) =
        ptsToUninit (a0 + 76#64) (n + 24) := by rw [ha, ← ptsToUninit_add hle]
    rw [← hmerge]; sep_perm
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (hgo 72 73 74 108 14 32 _ (by decide) rfl rfl rfl
    (hgo 74 75 76 132 13 56 _ (by decide) rfl rfl rfl
    (hgo 76 77 78 156 12 80 _ (by decide) rfl rfl rfl
    (hgo 78 79 80 180 11 104 _ (by decide) rfl rfl rfl
    (hgo 80 81 82 204 10 128 _ (by decide) rfl rfl rfl
    (hgo 82 83 84 228 9 152 _ (by decide) rfl rfl rfl
    (hgo 84 85 86 252 8 176 _ (by decide) rfl rfl rfl
    (hgo 86 87 88 276 7 200 _ (by decide) rfl rfl rfl
    (hgo 88 89 90 300 6 224 _ (by decide) rfl rfl rfl
    (hgo 90 91 92 324 5 248 _ (by decide) rfl rfl rfl
    (hgo 92 93 94 348 4 272 _ (by decide) rfl rfl rfl
    (hgo 94 95 96 372 3 296 _ (by decide) rfl rfl rfl
    (hgo 96 97 98 396 2 320 _ (by decide) rfl rfl rfl
    (hgo 98 99 100 420 1 344 _ (by decide) rfl rfl rfl
    (hgo 100 101 102 444 0 368 _ (by decide) rfl rfl rfl ?_)))))))))))))))
  dsimp only [OptPolySliceReady]
  ir_enter; ir_steps; ir_branch_nat hbr
  refine VDec.IR.IRReaches.conseq ?_ (ir_exit_from_14 A dqDec prepSN compSN evalSN cpuInv ab post pvPtr pa sa R hpv_ne hret)
  have hmerge : (ptsToUninit (a0 + 76#64) 392 ∗ ptsToUninit (a0 + 468#64) 120) = ptsToUninit (a0 + 76#64) 512 := by
    have ha : a0 + 468#64 = (a0 + 76#64) + BitVec.ofNat 64 392 := by rw [BitVec.add_assoc]; rfl
    rw [ha, ← ptsToUninit_add (by decide : 392 + 120 ≤ 2 ^ 64)]
  rw [← hmerge]; sep_perm

private theorem ir_exit_none_from_13 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr pvPtr : BitVec 64) (ptsNeeded : Nat) (refs : List (BitVec 64 × Nat))
    (pa sa : Nat) (R : SepProp)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64) (hpv_ne : pvPtr ≠ 0#64) (hrefs : refs.length ≤ 16)
    (hret : (SpqrOptByteVecOwn A.Block sretPtr .full none ∗ A.Heap pa sa ∗ R) ⊢ post []) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
      (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 13 []
      (ptsToUninit (ab 0) 28 ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
        ptsToUninit (ab 0 + 36#64) 16 ∗
        ptsToU64 (ab 0 + 52#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
        ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 refs.length) ∗
        ptsToUninit (ab 0 + 84#64) 504 ∗
        ptsToUninit sretPtr 24 ∗
        PtRefSliceOwn pvPtr refs ∗
        ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
        A.Block pvPtr 256 ∗ A.Heap pa sa ∗ R) := by
  let a0 := ab 0
  have hsret_split : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
    rw [show sretPtr + 8#64 = sretPtr + BitVec.ofNat 64 8 from rfl, ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
  ir_sep_rw [hsret_split]
  ir_enter; ir_steps; ir_branch_nat hbr
  ir_materialize_uninit (sretPtr + 8#64) tail htail
  have hnone : (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗ ptsTo (sretPtr + 8#64) .full tail) ⊢
      SpqrOptByteVecOwn A.Block sretPtr .full none := by
    unfold SpqrOptByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨hsret_bnd, htail⟩ ?_
    rw [show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord by decide]; exact Entails.rfl
  have hpv_u : (PtRefSliceOwn pvPtr refs ∗
      ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16)) ⊢
      |==> ptsToUninit pvPtr 256 := by
    refine Entails.trans (sepConj_mono_left _ (ptRefSliceOwn_to_uninit pvPtr refs (by omega)))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [← ptsToUninit_add (by omega : refs.length * 16 + (16 - refs.length) * 16 ≤ 2 ^ 64),
      show refs.length * 16 + (16 - refs.length) * 16 = 256 by omega]; exact Entails.rfl
  have ha0_lo : (ptsToUninit a0 28 ∗ ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToUninit (a0 + 36#64) 16 ∗ ptsToU64 (a0 + 52#64) .full sretPtr) ⊢
      |==> ptsToUninit a0 60 := by
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
      (Entails.trans (sepConj_mono_right _ (ptsToU64_to_uninit _ _)) (bupd_frame_l _ _))) (bupd_sepConj _ _)))
      (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [← sepConj_assoc, ← sepConj_assoc,
      show a0 + 28#64 = a0 + BitVec.ofNat 64 28 from rfl, ← ptsToUninit_add (by decide : 28 + 8 ≤ 2 ^ 64),
      show a0 + 36#64 = a0 + BitVec.ofNat 64 36 from rfl, ← ptsToUninit_add (by decide : 36 + 16 ≤ 2 ^ 64),
      show a0 + 52#64 = a0 + BitVec.ofNat 64 52 from rfl, ← ptsToUninit_add (by decide : 52 + 8 ≤ 2 ^ 64)]
    exact Entails.rfl
  have ha0_hi : (ptsToU64 (a0 + 76#64) .full (BitVec.ofNat 64 refs.length) ∗ ptsToUninit (a0 + 84#64) 504) ⊢
      |==> ptsToUninit (a0 + 76#64) 512 := by
    refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [show a0 + 84#64 = (a0 + 76#64) + BitVec.ofNat 64 8 from by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 8 + 504 ≤ 2 ^ 64)]; exact Entails.rfl
  ir_sep_rw [ha0_lo, ha0_hi, hpv_u, hnone]
  exact VDec.IR.IRReaches.conseq (by sep_perm)
    (ir_exit_from_14 A dqDec prepSN compSN evalSN cpuInv ab post pvPtr pa sa
      (SpqrOptByteVecOwn A.Block sretPtr .full none ∗ R) hpv_ne (Entails.trans (by sep_perm) hret))

private theorem ir_bsearch_from_28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (vecPtr : BitVec 64) (vec : List Pt) (targetW : BitVec 64) (targetX : BitVec 16)
    (v3 v4 v5 v6 v7 v8 : Val) (R : SepProp)
    (htrunc16 : targetW.truncate 16 = targetX)
    (hne : 2 ≤ vec.length) (h4len : 4 * vec.length < 2 ^ 64)
    (hcont :
      let bIdx := hwBisectLoop vec targetX 0 vec.length
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 31
        [.i64 (vecPtr + BitVec.ofNat 64 (4 * bIdx)), .i64 targetW,
          v3, v4, v5, v6, v7, v8]
        (ptsTo vecPtr dqDec (ptListLeBytes vec) ∗ R)) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 28
      [.i64 (BitVec.ofNat 64 vec.length), .i64 vecPtr, .i64 targetW,
        v3, v4, v5, v6, v7, v8]
      (ptsTo vecPtr dqDec (ptListLeBytes vec) ∗ R) := by
  ir_enter
  suffices hloop : ∀ (size base : Nat), 2 ≤ size → base + size ≤ vec.length →
      (let bIdx := hwBisectLoop vec targetX base size
       IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 31
        [.i64 (vecPtr + BitVec.ofNat 64 (4 * bIdx)), .i64 targetW,
          v3, v4, v5, v6, v7, v8]
        (ptsTo vecPtr dqDec (ptListLeBytes vec) ∗ R)) →
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 29
        [.i64 (BitVec.ofNat 64 size), .i64 (BitVec.ofNat 64 base), .i64 vecPtr,
          .i64 targetW, v3, v4, v5, v6, v7, v8]
        (ptsTo vecPtr dqDec (ptListLeBytes vec) ∗ R) by
    exact hloop vec.length 0 hne (by omega) hcont
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base hsz2 hle hfin
    ir_enter
    set half := size / 2
    set mid := base + half
    set rest := size - half
    have hmid_lt : mid < vec.length := by omega
    have hlsr : (BitVec.ofNat 64 size) >>> 1 = BitVec.ofNat 64 half := lsr1_ofNat64 (by omega)
    have hmid_bv : BitVec.ofNat 64 half + BitVec.ofNat 64 base = BitVec.ofNat 64 mid := by
      rw [← BitVec.ofNat_add, Nat.add_comm]
    have hrest_bv : BitVec.ofNat 64 size - BitVec.ofNat 64 half = BitVec.ofNat 64 rest := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    have hshl2 : (BitVec.ofNat 64 mid) <<< 2 = BitVec.ofNat 64 (4 * mid) := shl2_ofNat64 (by omega)
    ir_sep_rw [ptsTo_pt_at vecPtr dqDec vec mid hmid_lt (by omega)]
    ir_steps
    set ptX := (vec[mid]'hmid_lt).x.value
    have htrunc : BitVec.truncate 16 (BitVec.truncate 32 targetW) = targetX := by
      rw [← htrunc16]; bv_omega
    have hhi := condHolds_HI_subPState_u16 ptX targetX
    have hbase'_eq :
        (if ConditionHolds .HI (AtomSep.subPState (BitVec.zeroExtend 32 ptX) (BitVec.zeroExtend 32 targetX)) = true
         then BitVec.ofNat 64 base else BitVec.ofNat 64 mid) =
        BitVec.ofNat 64 (if targetX.toNat < ptX.toNat then base else mid) := by
      rw [hhi]; by_cases h : targetX.toNat < ptX.toNat <;> simp [h]
    have hbisect_step : hwBisectLoop vec targetX base size =
        hwBisectLoop vec targetX (if targetX.toNat < ptX.toNat then base else mid) rest := by
      conv => lhs; unfold hwBisectLoop
      simp only [show 1 < size by omega, ↓reduceDIte]
      have hget : (vec.getD (base + size / 2) default).x.value = ptX := by
        simp [ptX, mid, half, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt]
      rw [hget]
    have hgt1_eq := condHolds_HI_subPState_u64 rest 1 (by omega) (by decide)
    constructor
    · intro hgt1
      rw [hlsr, hrest_bv, hgt1_eq] at hgt1
      have hrest_ge2 : 2 ≤ rest := by simp only [decide_eq_true_eq] at hgt1; omega
      rw [hbisect_step] at hfin
      have hrec := ih rest (by omega) (if targetX.toNat < ptX.toNat then base else mid) hrest_ge2 (by split <;> omega) hfin
      rw [hlsr, hmid_bv, hrest_bv, htrunc, hbase'_eq]
      refine VDec.IR.IRReaches.conseq ?_ hrec
      rw [ptsTo_pt_at vecPtr dqDec vec mid hmid_lt (by omega)]; sep_perm
    · intro hgt1
      rw [hlsr, hrest_bv, hgt1_eq] at hgt1
      have hrest1 : rest = 1 := by simp only [decide_eq_false_iff_not] at hgt1; omega
      have hbisect_fin : hwBisectLoop vec targetX base size =
          (if targetX.toNat < ptX.toNat then base else mid) := by
        rw [hbisect_step, hrest1]; unfold hwBisectLoop; simp
      rw [hbisect_fin] at hfin
      rw [hlsr, hmid_bv, htrunc, hbase'_eq]
      ir_enter
      have hshl_fin : (BitVec.ofNat 64 (if targetX.toNat < ptX.toNat then base else mid)) <<< 2 =
          BitVec.ofNat 64 (4 * (if targetX.toNat < ptX.toNat then base else mid)) :=
        shl2_ofNat64 (by split <;> omega)
      rw [hshl_fin]
      refine VDec.IR.IRReaches.conseq ?_ hfin
      rw [ptsTo_pt_at vecPtr dqDec vec mid hmid_lt (by omega)]; sep_perm

/-! ## 4. Point-Collection Scan Loop (`blk 4 .. 12`) -/

private theorem ir_scan_from_4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (selfPtr sretPtr pvPtr : BitVec 64) (dec : PolyDecoder) (bps : List (BitVec 64))
    (pa sa : Nat) (R : SepProp)
    (h16 : dec.pts.length = 16) (hbps16 : bps.length = 16)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hpv_ne : pvPtr ≠ 0#64) (hpv_bnd : pvPtr.toNat + 256 ≤ 2 ^ 64)
    (hpn_bnd : dec.ptsNeeded < 2 ^ 63)
    (hnone_ret : (collectPointsVecsPure dec 0 16 false []).1 = true →
      (SpqrOptByteVecOwn A.Block sretPtr .full none ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) ⊢ post [])
    (hsome_cont : (collectPointsVecsPure dec 0 16 false []).1 = false →
      let refs16 : List (BitVec 64 × Nat) := (List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
        (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 16 [.i64 selfPtr]
        (ptsToUninit (ab 0) 28 ∗
          ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (ab 0 + 36#64) 16 ∗
          ptsToU64 (ab 0 + 52#64) .full sretPtr ∗
          ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
          ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
          ptsToU64 (ab 0 + 76#64) .full 16#64 ∗
          ptsToUninit (ab 0 + 84#64) 504 ∗
          ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R)) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
      (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 4
      [.i64 0#64, .i64 24#64, .i64 selfPtr,
        .i64 (BitVec.ofNat 64 (dec.ptsNeeded % 16)), .i64 (BitVec.ofNat 64 (dec.ptsNeeded / 16)),
        .i64 0#64, .i64 (selfPtr + 0x28#64), .i64 pvPtr, .i64 0#64]
      (ptsToUninit (ab 0) 28 ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToUninit (ab 0 + 36#64) 16 ∗
        ptsToU64 (ab 0 + 52#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
        ptsToU64 (ab 0 + 76#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 84#64) 504 ∗
        ptsToUninit sretPtr 24 ∗
        ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) := by
  have hgen : ∀ (a b i : Nat) (rn : Bool) (acc : List (List Pt)),
      collectPointsVecsPure dec i (a + b) rn acc =
        let p := collectPointsVecsPure dec i a rn acc
        collectPointsVecsPure dec (i + a) b p.1 p.2 := by
    intro a; induction a with
    | zero => intro b i rn acc; simp [collectPointsVecsPure]
    | succ a ih =>
      intro b i rn acc
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [collectPointsVecsPure]
      split <;> (rw [ih b (i + 1)]; simp only [Nat.add_assoc, Nat.add_comm 1])
  have hcol_split : ∀ (k : Nat), k ≤ 16 →
      (collectPointsVecsPure dec 0 16 false []).1 =
        (collectPointsVecsPure dec k (16 - k) (collectPointsVecsPure dec 0 k false []).1
          (collectPointsVecsPure dec 0 k false []).2).1 := by
    intro k hk
    have h := congrArg Prod.fst (hgen k (16 - k) 0 false [])
    rw [show k + (16 - k) = 16 by omega, Nat.zero_add] at h; exact h
  have hpush_none : ∀ (k : Nat), k < 16 →
      (dec.pts.getD k SortedSetPt.new).vec.length < dec.necessaryPoints k →
      (collectPointsVecsPure dec 0 16 false []).1 = true := by
    intro k hk hlt
    rw [hcol_split k (by omega), show 16 - k = (15 - k) + 1 by omega]
    simp only [collectPointsVecsPure, SortedSetPt.len, hlt, ↓reduceIte]
    exact collectPointsVecsPure_true_fst dec (15 - k) (k + 1) _
  suffices hmain : ∀ (rem i : Nat) (retNone : Bool) (refs : List (BitVec 64 × Nat)),
      i + rem = 16 → 1 ≤ rem → refs.length ≤ i →
      (retNone = true → (collectPointsVecsPure dec 0 16 false []).1 = true) →
      (retNone = false → (collectPointsVecsPure dec 0 i false []).1 = false ∧
        refs = (List.range i).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)) →
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
        (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 4
        [.i64 (BitVec.ofNat 64 i), .i64 24#64, .i64 selfPtr,
          .i64 (BitVec.ofNat 64 (dec.ptsNeeded % 16)), .i64 (BitVec.ofNat 64 (dec.ptsNeeded / 16)),
          .i64 (BitVec.ofNat 64 refs.length), .i64 (selfPtr + 0x28#64), .i64 pvPtr,
          .i64 (if retNone then 1#64 else 0#64)]
        (ptsToUninit (ab 0) 28 ∗
          ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (ab 0 + 36#64) 16 ∗
          ptsToU64 (ab 0 + 52#64) .full sretPtr ∗
          ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
          ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
          ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 refs.length) ∗
          ptsToUninit (ab 0 + 84#64) 504 ∗
          ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs ∗
          ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
          A.Block pvPtr 256 ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) by
    have h0 := hmain 16 0 false [] rfl (by omega) (by simp) (by simp) (by simp [collectPointsVecsPure])
    simpa [PtRefSliceOwn, emp_sepConj] using h0
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i retNone refs hsum hrem1 hlen_le hrn_true hrn_false
    have hblk11 : ∀ (j : Nat) (rn : Bool) (refs' : List (BitVec 64 × Nat)),
        i ≤ j → j < 16 → refs'.length ≤ j →
        (rn = true → (collectPointsVecsPure dec 0 16 false []).1 = true) →
        (rn = false → (collectPointsVecsPure dec 0 (j + 1) false []).1 = false ∧
          refs' ++ [(bps.getD j 0#64, dec.necessaryPoints j)] =
            (List.range (j + 1)).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)) →
        IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
          (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 11
          [.i64 pvPtr, .i64 (BitVec.ofNat 64 refs'.length), .i64 (BitVec.ofNat 64 (j + 1)),
            .i64 (bps.getD j 0#64), .i64 (BitVec.ofNat 64 (dec.necessaryPoints j)),
            .i64 24#64, .i64 selfPtr,
            .i64 (BitVec.ofNat 64 (dec.ptsNeeded % 16)), .i64 (BitVec.ofNat 64 (dec.ptsNeeded / 16)),
            .i64 (if rn then 1#64 else 0#64), .i64 (selfPtr + 0x28#64)]
          (ptsToUninit (ab 0) 28 ∗
            ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit (ab 0 + 36#64) 16 ∗
            ptsToU64 (ab 0 + 52#64) .full sretPtr ∗
            ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
            ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
            ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 refs'.length) ∗
            ptsToUninit (ab 0 + 84#64) 504 ∗
            ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvPtr refs' ∗
            ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) ((16 - refs'.length) * 16) ∗
            A.Block pvPtr 256 ∗
            SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) := by
      intro j rn refs' hij hj16 hrl hrnt hrnf
      have hshl4 : (BitVec.ofNat 64 refs'.length) <<< 4 = BitVec.ofNat 64 (refs'.length * 16) := shl4_ofNat64 (by omega)
      have hsplit : ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) ((16 - refs'.length) * 16) =
          (ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) 16 ∗
            ptsToUninit (pvPtr + BitVec.ofNat 64 ((refs'.length + 1) * 16)) ((16 - (refs'.length + 1)) * 16)) := by
        rw [show (16 - refs'.length) * 16 = 16 + (16 - (refs'.length + 1)) * 16 by omega,
          ptsToUninit_add (by omega), bv_add_ofNat_add, show refs'.length * 16 + 16 = (refs'.length + 1) * 16 by omega]
      ir_sep_rw [hsplit]
      ir_enter; ir_steps
      have hrl1 : BitVec.ofNat 64 refs'.length + 1#64 = BitVec.ofNat 64 (refs'.length + 1) := by
        rw [BitVec.ofNat_add]
      have hne16 := condHolds_NE_subPState_u64 (j + 1) 16 (by omega) (by decide)
      set refs1 := refs' ++ [(bps.getD j 0#64, dec.necessaryPoints j)]
      have hpt_append :
          (PtRefSliceOwn pvPtr refs' ∗
            ptsToU64 (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) .full (bps.getD j 0#64) ∗
            ptsToU64 (pvPtr + BitVec.ofNat 64 (refs'.length * 16) + 8#64) .full (BitVec.ofNat 64 (dec.necessaryPoints j))) =
          PtRefSliceOwn pvPtr refs1 := by
        dsimp only [refs1]; rw [ptRefSliceOwn_append refs' _ pvPtr (by simp; omega)]; simp [PtRefSliceOwn, sepConj_emp]
      constructor
      · intro hne
        rw [hne16] at hne
        have hj_lt15 : j + 1 < 16 := by simp only [decide_eq_true_eq] at hne; omega
        have hrec := ih (16 - (j + 1)) (by omega) (j + 1) rn refs1 (by omega) (by omega)
          (by simp [refs1]; omega) hrnt hrnf
        have hlen1 : refs1.length = refs'.length + 1 := by simp [refs1]
        rw [hrl1, ← hlen1]
        refine VDec.IR.IRReaches.conseq ?_ hrec
        rw [hlen1, ← hpt_append]; sep_perm
      · intro heq
        rw [hne16] at heq
        have hj15 : j = 15 := by simp only [decide_eq_false_iff_not] at heq; omega
        rw [hrl1]
        ir_enter
        cases rn with
        | true =>
          constructor
          · intro h0; exfalso; exact absurd h0 (by decide)
          · intro _
            refine VDec.IR.IRReaches.conseq ?_
              (ir_exit_none_from_13 A dqDec prepSN compSN evalSN cpuInv ab post sretPtr pvPtr
                dec.ptsNeeded refs1 pa sa (SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ R)
                hsret_bnd hpv_ne (by simp [refs1]; omega) (Entails.trans (by sep_perm) (hnone_ret (hrnt rfl))))
            have hlen1 : refs1.length = refs'.length + 1 := by simp [refs1]
            rw [hlen1, ← hpt_append]; sep_perm
        | false =>
          constructor
          · intro _
            obtain ⟨hf16, hrefs16⟩ := hrnf rfl
            rw [show j + 1 = 16 by omega] at hf16 hrefs16
            have hlen16 : refs1.length = 16 := by rw [hrefs16]; simp
            have hrl15 : refs'.length + 1 = 16 := by simp [refs1] at hlen16; omega
            refine VDec.IR.IRReaches.conseq ?_ (hsome_cont hf16)
            rw [← hrefs16, ← hpt_append, hrl15, show 16 - 16 = 0 by rfl, Nat.zero_mul, ptsToUninit_zero]
            sep_perm
          · intro h1; exfalso; exact absurd h1 (by decide)
    have hi16 : i < 16 := by omega
    ir_enter
    ir_sep_rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr i (by omega) (by omega) (by omega)]
    unfold SortedSetPtWithPtr
    ir_exists cap_i
    dsimp only
    ir_pure_left ⟨h24_i, hle_i, hcap63_i, h4cap_i, hne_i, hal_i, hbnd_i⟩
    have hmul24 : selfPtr + (BitVec.ofNat 64 i) * 24#64 = selfPtr + BitVec.ofNat 64 (i * 24) := by
      rw [mul24_idx i hi16]
    set len_i := (dec.pts.getD i SortedSetPt.new).vec.length
    ir_sep_rw [show ptsToU64 ((selfPtr + BitVec.ofNat 64 (i * 24)) + 16#64) dqDec (BitVec.ofNat 64 len_i) =
        ptsToU64 ((selfPtr + BitVec.ofNat 64 i * 24#64) + 16#64) dqDec (BitVec.ofNat 64 len_i) by rw [hmul24]]
    ir_steps
    set nec_i := dec.necessaryPoints i
    have hnec_eq : (if ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 i) (BitVec.ofNat 64 (dec.ptsNeeded % 16))) = true
        then BitVec.ofNat 64 (dec.ptsNeeded / 16) else BitVec.ofNat 64 (dec.ptsNeeded / 16) + 1#64) =
        BitVec.ofNat 64 nec_i := csinc_nec_eq dec.ptsNeeded i hi16
    have hcs_eq := condHolds_CS_subPState_u64 len_i nec_i (by omega) (by dsimp [nec_i, PolyDecoder.necessaryPoints]; split <;> omega)
    have hclose_i :
        (ptsToU64 (selfPtr + BitVec.ofNat 64 (i * 24)) dqDec (BitVec.ofNat 64 cap_i) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (i * 24) + 8#64) dqDec (bps.getD i 0#64) ∗
          ptsToU64 ((selfPtr + BitVec.ofNat 64 i * 24#64) + 16#64) dqDec (BitVec.ofNat 64 len_i) ∗
          (if cap_i = 0 then emp else ptsTo (bps.getD i 0#64) dqDec (ptListLeBytes (dec.pts.getD i SortedSetPt.new).vec) ∗
            (if dqDec = .full then ptsToUninit (bps.getD i 0#64 + BitVec.ofNat 64 (len_i * 4)) ((cap_i - len_i) * 4) ∗
              A.Block (bps.getD i 0#64) (cap_i * 4) else emp))) ⊢
        SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (i * 24)) dqDec (dec.pts.getD i SortedSetPt.new) (bps.getD i 0#64) := by
      unfold SortedSetPtWithPtr
      refine Entails.trans ?_ (sepExists_intro _ cap_i)
      rw [hmul24]
      exact pure_sepConj_intro_left ⟨h24_i, hle_i, hcap63_i, h4cap_i, hne_i, hal_i, hbnd_i⟩ Entails.rfl
    constructor
    · -- `len_i ≥ nec_i`: `blk 10 -> blk 11`
      intro hcs
      rw [hnec_eq, hcs_eq] at hcs
      have hge : nec_i ≤ len_i := by simp only [decide_eq_true_eq] at hcs; exact hcs
      rw [hnec_eq]
      ir_enter
      ir_sep_rw [show ptsToU64 ((selfPtr + BitVec.ofNat 64 (i * 24)) + 8#64) dqDec (bps.getD i 0#64) =
          ptsToU64 ((selfPtr + BitVec.ofNat 64 i * 24#64) + 8#64) dqDec (bps.getD i 0#64) by rw [hmul24]]
      ir_steps
      have heq16 := condHolds_EQ_subPState_u64 refs.length 16 (by omega) (by decide)
      constructor
      · intro hgrow
        change ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 refs.length) (BitVec.ofNat 64 16)) = true at hgrow
        rw [heq16] at hgrow; simp only [decide_eq_true_eq] at hgrow; omega
      · intro _
        rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by rw [BitVec.ofNat_add]]
        ir_sep_rw [show ptsToU64 ((selfPtr + BitVec.ofNat 64 i * 24#64) + 8#64) dqDec (bps.getD i 0#64) =
            ptsToU64 ((selfPtr + BitVec.ofNat 64 (i * 24)) + 8#64) dqDec (bps.getD i 0#64) by rw [hmul24]]
        ir_sep_rw [hclose_i]
        ir_sep_rw [← sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr i (by omega) (by omega) (by omega)]
        have hstep_f : retNone = false → (collectPointsVecsPure dec 0 (i + 1) false []).1 = false ∧
            refs ++ [(bps.getD i 0#64, nec_i)] =
              (List.range (i + 1)).map fun k => (bps.getD k 0#64, dec.necessaryPoints k) := by
          intro hrf
          obtain ⟨hfi, hrefsi⟩ := hrn_false hrf
          constructor
          · have hsp : collectPointsVecsPure dec 0 (i + 1) false [] =
                let p := collectPointsVecsPure dec 0 i false []
                collectPointsVecsPure dec i 1 p.1 p.2 := by
              simpa using hgen i 1 0 false []
            rw [hsp]; dsimp only; rw [hfi]
            have hnotlt : ¬ (dec.pts.getD i SortedSetPt.new).vec.length < dec.necessaryPoints i := by omega
            simp only [collectPointsVecsPure, SortedSetPt.len, hnotlt, ↓reduceIte]
          · rw [hrefsi, List.range_succ, List.map_append]; rfl
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (hblk11 i retNone refs (Nat.le_refl _) hi16 hlen_le hrn_true hstep_f)
    · -- `len_i < nec_i`: `blk 5 -> blk 6`
      intro hcs
      rw [hnec_eq, hcs_eq] at hcs
      have hlt : len_i < nec_i := by simp only [decide_eq_false_iff_not] at hcs; omega
      have hglob_none : (collectPointsVecsPure dec 0 16 false []).1 = true := hpush_none i hi16 hlt
      ir_sep_rw [hclose_i]
      ir_sep_rw [← sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr i (by omega) (by omega) (by omega)]
      ir_enter
      have hblk6 : ∀ (rem6 j : Nat), i ≤ j → j + rem6 = 15 →
          IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
            (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 6
            [.i64 (BitVec.ofNat 64 j), .i64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16)),
              .i64 (BitVec.ofNat 64 (dec.ptsNeeded % 16)), .i64 (BitVec.ofNat 64 (dec.ptsNeeded / 16)),
              .i64 24#64, .i64 selfPtr, .i64 (BitVec.ofNat 64 refs.length), .i64 pvPtr, .i64 (selfPtr + 0x28#64)]
            (ptsToUninit (ab 0) 28 ∗
              ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToUninit (ab 0 + 36#64) 16 ∗
              ptsToU64 (ab 0 + 52#64) .full sretPtr ∗
              ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
              ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
              ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 refs.length) ∗
              ptsToUninit (ab 0 + 84#64) 504 ∗
              ptsToUninit sretPtr 24 ∗
              PtRefSliceOwn pvPtr refs ∗
              ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
              A.Block pvPtr 256 ∗
              SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) := by
        intro rem6
        induction rem6 with
        | zero =>
          intro j _ hj15
          have hj_eq : j = 15 := by omega
          subst hj_eq
          ir_enter
          constructor
          · intro _
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (ir_exit_none_from_13 A dqDec prepSN compSN evalSN cpuInv ab post sretPtr pvPtr
                dec.ptsNeeded refs pa sa (SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ R)
                hsret_bnd hpv_ne (by omega) (Entails.trans (by sep_perm) (hnone_ret hglob_none)))
          · intro hdead; exfalso; exact absurd hdead (by decide)
        | succ rem6 ih6 =>
          intro j hij hsum6
          have hj15 : j < 15 := by omega
          ir_enter
          have heq15 := condHolds_EQ_subPState_u64 j 15 (by omega) (by decide)
          constructor
          · intro h
            change ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 j) (BitVec.ofNat 64 15)) = true at h
            rw [heq15] at h; simp only [decide_eq_true_eq] at h; omega
          · intro _
            ir_enter
            ir_sep_rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr (j + 1) (by omega) (by omega) (by omega)]
            unfold SortedSetPtWithPtr
            ir_exists cap_j
            dsimp only
            ir_pure_left ⟨h24_j, hle_j, hcap63_j, h4cap_j, hne_j, hal_j, hbnd_j⟩
            have haddr_j : selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16) =
                (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) + 16#64 := by rw [bv_add_ofNat_add]
            set len_j := (dec.pts.getD (j + 1) SortedSetPt.new).vec.length
            ir_sep_rw [show ptsToU64 ((selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) + 16#64) dqDec (BitVec.ofNat 64 len_j) =
                ptsToU64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16)) dqDec (BitVec.ofNat 64 len_j) by rw [haddr_j]]
            ir_steps
            have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
            set nec_j := dec.necessaryPoints (j + 1)
            have hnec_j : (if ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 (dec.ptsNeeded % 16))) = true
                then BitVec.ofNat 64 (dec.ptsNeeded / 16) else BitVec.ofNat 64 (dec.ptsNeeded / 16) + 1#64) =
                BitVec.ofNat 64 nec_j := csinc_nec_eq dec.ptsNeeded (j + 1) (by omega)
            have hclose_j :
                (ptsToU64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) dqDec (BitVec.ofNat 64 cap_j) ∗
                  ptsToU64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24) + 8#64) dqDec (bps.getD (j + 1) 0#64) ∗
                  ptsToU64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16)) dqDec (BitVec.ofNat 64 len_j) ∗
                  (if cap_j = 0 then emp else ptsTo (bps.getD (j + 1) 0#64) dqDec (ptListLeBytes (dec.pts.getD (j + 1) SortedSetPt.new).vec) ∗
                    (if dqDec = .full then ptsToUninit (bps.getD (j + 1) 0#64 + BitVec.ofNat 64 (len_j * 4)) ((cap_j - len_j) * 4) ∗
                      A.Block (bps.getD (j + 1) 0#64) (cap_j * 4) else emp))) ⊢
                SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) dqDec (dec.pts.getD (j + 1) SortedSetPt.new) (bps.getD (j + 1) 0#64) := by
              unfold SortedSetPtWithPtr
              refine Entails.trans ?_ (sepExists_intro _ cap_j)
              rw [haddr_j]
              exact pure_sepConj_intro_left ⟨h24_j, hle_j, hcap63_j, h4cap_j, hne_j, hal_j, hbnd_j⟩ Entails.rfl
            constructor
            · intro _
              rw [hj1, show (selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16)) + 24#64 =
                  selfPtr + BitVec.ofNat 64 ((j + 1 + 1) * 24 + 16) by
                rw [bv_add_ofNat_add]
                exact congrArg (selfPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))]
              ir_sep_rw [hclose_j]
              ir_sep_rw [← sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr (j + 1) (by omega) (by omega) (by omega)]
              exact VDec.IR.IRReaches.conseq (by sep_perm) (ih6 (j + 1) (by omega) (by omega))
            · intro _
              rw [hj1, hnec_j]
              ir_enter
              have hm8 : selfPtr + BitVec.ofNat 64 (j + 1) * 24#64 + 8#64 =
                  (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) + 8#64 := by
                rw [mul24_idx (j + 1) (by omega)]
              ir_sep_rw [show ptsToU64 ((selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) + 8#64) dqDec (bps.getD (j + 1) 0#64) =
                  ptsToU64 (selfPtr + BitVec.ofNat 64 (j + 1) * 24#64 + 8#64) dqDec (bps.getD (j + 1) 0#64) by rw [hm8]]
              ir_steps
              have hne16_pv := condHolds_NE_subPState_u64 refs.length 16 (by omega) (by decide)
              constructor
              · intro _
                rw [show BitVec.ofNat 64 (j + 1) + 1#64 = BitVec.ofNat 64 (j + 1 + 1) by
                  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
                ir_sep_rw [show ptsToU64 (selfPtr + BitVec.ofNat 64 (j + 1) * 24#64 + 8#64) dqDec (bps.getD (j + 1) 0#64) =
                    ptsToU64 ((selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) + 8#64) dqDec (bps.getD (j + 1) 0#64) by rw [hm8]]
                ir_sep_rw [hclose_j]
                ir_sep_rw [← sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr (j + 1) (by omega) (by omega) (by omega)]
                exact VDec.IR.IRReaches.conseq (by sep_perm)
                  (hblk11 (j + 1) true refs (by omega) (by omega) (by omega) (fun _ => hglob_none) (by simp))
              · intro hfalse
                change ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 refs.length) (BitVec.ofNat 64 16)) = false at hfalse
                rw [hne16_pv] at hfalse; simp at hfalse; omega
      have hptr_eq : (selfPtr + 0x28#64) + BitVec.ofNat 64 i * 24#64 =
          selfPtr + BitVec.ofNat 64 ((i + 1) * 24 + 16) := by
        rw [BitVec.add_assoc, mul24_add16_idx i hi16]
      rw [hptr_eq]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk6 (15 - i) i (Nat.le_refl _) (by omega))

/-! ## 5. Lagrange Interpolation + NEON/Scalar XOR (`blk 35 .. 63`) -/

/-- SIMD 16-element XOR loop (`blk 48 -> blk 49 -> blk 50`). -/
private theorem ir_simd_xor_from_48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (polyPtr workPtr : BitVec 64) (acc workRest : List GF16) (nVec : Nat)
    (v4 v5 v7 v8 v9 v10 v11 : Val) (R : SepProp)
    (hlen : acc.length = workRest.length) (hnVec_pos : 16 ≤ nVec) (hnVec_le : nVec ≤ acc.length)
    (hdiv16 : nVec % 16 = 0) (h2len : 2 * acc.length < 2 ^ 64)
    (hcont :
      let acc' := List.zipWith GF16.add (acc.take nVec) (workRest.take nVec) ++ acc.drop nVec
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 50
        [.i64 (BitVec.ofNat 64 nVec), v4, v5, .i64 (workPtr + 2#64), .i64 polyPtr,
          v7, v8, .i64 workPtr, .i64 (0#64 - BitVec.ofNat 64 nVec), v9, v10, v11]
        (ptsTo polyPtr .full (gf16ListLeBytes acc') ∗
          ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R)) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 48
      [.i64 (0#64 - BitVec.ofNat 64 nVec), .i64 polyPtr, .i64 workPtr,
        .i64 (BitVec.ofNat 64 nVec), v4, v5, .i64 (workPtr + 2#64), v7, v8, v9, v10, v11]
      (ptsTo polyPtr .full (gf16ListLeBytes acc) ∗
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) := by
  ir_enter
  suffices hloop : ∀ (k j : Nat), k * 16 + j = nVec → 1 ≤ k →
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 49
        [.i64 (polyPtr + BitVec.ofNat 64 (2 * j + 16)),
          .i64 (0#64 - BitVec.ofNat 64 (k * 16)),
          .i64 (workPtr + BitVec.ofNat 64 (2 * j + 18)),
          .i64 (BitVec.ofNat 64 nVec), v4, v5, .i64 (workPtr + 2#64), .i64 polyPtr,
          v7, v8, .i64 workPtr, .i64 (0#64 - BitVec.ofNat 64 nVec), v9, v10, v11]
        (ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (acc.take j) (workRest.take j) ++ acc.drop j)) ∗
          ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) by
    have h0 := hloop (nVec / 16) 0 (by omega) (by omega)
    rw [show nVec / 16 * 16 = nVec by omega] at h0
    simpa [List.take_zero, List.drop_zero, List.nil_append] using h0
  intro k
  induction k with
  | zero => intro _ _ hk1; omega
  | succ k ih =>
    intro j hsum _
    set curAcc := List.zipWith GF16.add (acc.take j) (workRest.take j) ++ acc.drop j
    have hcur_len : curAcc.length = acc.length := by simp [curAcc, hlen]; omega
    have hcur_take : curAcc.take j = List.zipWith GF16.add (acc.take j) (workRest.take j) := by
      dsimp only [curAcc]
      have hlen_z : (List.zipWith GF16.add (acc.take j) (workRest.take j)).length = j := by simp [hlen]; omega
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_drop : curAcc.drop j = acc.drop j := by
      dsimp only [curAcc]; rw [List.drop_append_of_le_length (by simp [hlen]; omega)]
      simp [hlen]
    have hp_addr : (polyPtr + BitVec.ofNat 64 (2 * j + 16)) + 0xfffffffffffffff0#64 =
        polyPtr + BitVec.ofNat 64 (2 * j) := by
      rw [BitVec.add_assoc]
      exact congrArg (polyPtr + ·) (by
        rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 = 0#64 by decide, BitVec.add_zero])
    have hw_addr : (workPtr + BitVec.ofNat 64 (2 * j + 18)) + 0xfffffffffffffff0#64 =
        (workPtr + 2#64) + BitVec.ofNat 64 (2 * j) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (workPtr + ·) (by
        rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 18 + 0xfffffffffffffff0#64 = 2#64 by decide, BitVec.add_comm])
    ir_enter
    ir_sep_rw [ptsTo_gf16_window polyPtr curAcc j 16 (by omega) (by omega)]
    ir_sep_rw [ptsTo_gf16_window (workPtr + 2#64) workRest j 16 (by omega) (by omega)]
    have hx_len : (gf16ListLeBytes ((curAcc.drop j).take 16)).length = 32 := by
      rw [gf16ListLeBytes_length, hcur_drop, List.length_take_of_le (by simp; omega)]
    have hy_len : (gf16ListLeBytes ((workRest.drop j).take 16)).length = 32 := by
      rw [gf16ListLeBytes_length, List.length_take_of_le (by simp; omega)]
    -- Step `blk 49` ops: `ir_steps` automatically handles loadPairQ, 2x EOR, storePairQ!
    ir_steps
    -- Simplify XORed 32 bytes back into `curAcc'`
    have hxor_eq :
        (leBytes128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
            (word128OfBytesLE (List.take 16 (gf16ListLeBytes ((curAcc.drop j).take 16))) 0)
            (word128OfBytesLE (List.take 16 (gf16ListLeBytes ((workRest.drop j).take 16))) 0) 0#128) ++
          leBytes128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
            (word128OfBytesLE (List.drop 16 (gf16ListLeBytes ((curAcc.drop j).take 16))) 0)
            (word128OfBytesLE (List.drop 16 (gf16ListLeBytes ((workRest.drop j).take 16))) 0) 0#128)) =
        gf16ListLeBytes (List.zipWith GF16.add ((acc.drop j).take 16) ((workRest.drop j).take 16)) := by
      rw [simd_eor128_eq, simd_eor128_eq, word128_take16, word128_take16, word128_drop16, word128_drop16, hcur_drop]
      exact simd_xor32_gf16_eq _ _ (by simp; omega) (by simp; omega)
    set nextAcc := List.zipWith GF16.add (acc.take (j + 16)) (workRest.take (j + 16)) ++ acc.drop (j + 16)
    have hrejoin_poly :
        (ptsTo polyPtr .full (gf16ListLeBytes (curAcc.take j)) ∗
          (ptsTo (polyPtr + BitVec.ofNat 64 (2 * j)) .full (leBytes128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
            (word128OfBytesLE (List.take 16 (gf16ListLeBytes ((curAcc.drop j).take 16))) 0)
            (word128OfBytesLE (List.take 16 (gf16ListLeBytes ((workRest.drop j).take 16))) 0) 0#128)) ∗
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * j) + 16#64) .full (leBytes128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
            (word128OfBytesLE (List.drop 16 (gf16ListLeBytes ((curAcc.drop j).take 16))) 0)
            (word128OfBytesLE (List.drop 16 (gf16ListLeBytes ((workRest.drop j).take 16))) 0) 0#128))) ∗
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * (j + 16))) .full (gf16ListLeBytes (curAcc.drop (j + 16)))) =
        ptsTo polyPtr .full (gf16ListLeBytes nextAcc) := by
      have hpair :
          (ptsTo (polyPtr + BitVec.ofNat 64 (2 * j)) .full (leBytes128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
            (word128OfBytesLE (List.take 16 (gf16ListLeBytes ((curAcc.drop j).take 16))) 0)
            (word128OfBytesLE (List.take 16 (gf16ListLeBytes ((workRest.drop j).take 16))) 0) 0#128)) ∗
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * j) + 16#64) .full (leBytes128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
            (word128OfBytesLE (List.drop 16 (gf16ListLeBytes ((curAcc.drop j).take 16))) 0)
            (word128OfBytesLE (List.drop 16 (gf16ListLeBytes ((workRest.drop j).take 16))) 0) 0#128))) =
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * j)) .full
            (gf16ListLeBytes (List.zipWith GF16.add ((acc.drop j).take 16) ((workRest.drop j).take 16))) := by
        rw [← hxor_eq, ptsTo_append (by simp [leBytes128]), show (leBytes128 _).length = 16 by simp [leBytes128]]
      rw [hpair]
      have hdrop16 : curAcc.drop (j + 16) = acc.drop (j + 16) := by
        rw [← List.drop_drop, hcur_drop, List.drop_drop]
      rw [hcur_take, hdrop16]
      have hnxt_eq : nextAcc = List.zipWith GF16.add (acc.take j) (workRest.take j) ++
          (List.zipWith GF16.add ((acc.drop j).take 16) ((workRest.drop j).take 16) ++ acc.drop (j + 16)) := by
        rw [← List.append_assoc]; exact (zipWith_take_step GF16.add acc workRest j 16 hlen).symm
      rw [hnxt_eq, gf16ListLeBytes_append, gf16ListLeBytes_append]
      have hl1 : (gf16ListLeBytes (List.zipWith GF16.add (acc.take j) (workRest.take j))).length = 2 * j := by
        rw [gf16ListLeBytes_length]; simp [hlen]; omega
      have hl2 : (gf16ListLeBytes (List.zipWith GF16.add ((acc.drop j).take 16) ((workRest.drop j).take 16))).length = 32 := by
        rw [gf16ListLeBytes_length]; simp [hlen]; omega
      have hl3 : (gf16ListLeBytes (acc.drop (j + 16))).length = 2 * (acc.length - (j + 16)) := by
        rw [gf16ListLeBytes_length, List.length_drop]; omega
      rw [ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1,
        ptsTo_append (by rw [hl2, hl3]; omega), hl2, bv_add_ofNat_add,
        show 2 * j + 32 = 2 * (j + 16) by omega]
    have hrem_add : (0#64 - BitVec.ofNat 64 ((k + 1) * 16)) + 16#64 = 0#64 - BitVec.ofNat 64 (k * 16) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hne_cond : ConditionHolds .NE (AtomSep.addPState (0#64 - BitVec.ofNat 64 ((k + 1) * 16)) 16#64) =
        decide (k ≠ 0) := by
      rw [AtomSep.conditionHolds_NE_addPState, hrem_add]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hne0 : BitVec.ofNat 64 (k * 16) ≠ 0#64 := fun he => by
          have := congrArg BitVec.toNat he; simp at this; omega
        rw [decide_eq_true hk0]; simp [bne_iff_ne, hne0]
    constructor
    · intro hne
      rw [hne_cond] at hne
      have hk_pos : 1 ≤ k := by simp only [decide_eq_true_eq] at hne; omega
      rw [hrem_add,
        show (polyPtr + BitVec.ofNat 64 (2 * j + 16)) + 0x20#64 = polyPtr + BitVec.ofNat 64 (2 * (j + 16) + 16) by
          rw [bv_add_ofNat_add]; exact congrArg (polyPtr + ·) (congrArg (BitVec.ofNat 64) (by omega)),
        show (workPtr + BitVec.ofNat 64 (2 * j + 18)) + 0x20#64 = workPtr + BitVec.ofNat 64 (2 * (j + 16) + 18) by
          rw [bv_add_ofNat_add]; exact congrArg (workPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))]
      refine VDec.IR.IRReaches.conseq ?_ (ih (j + 16) (by omega) hk_pos)
      rw [← hrejoin_poly, ptsTo_gf16_window (workPtr + 2#64) workRest j 16 (by omega) (by omega)]; sep_perm
    · intro heq
      rw [hne_cond] at heq
      have hk0 : k = 0 := by simp only [decide_eq_false_iff_not] at heq; omega
      have hj_fin : j + 16 = nVec := by omega
      refine VDec.IR.IRReaches.conseq ?_ hcont
      rw [← hj_fin, ← hrejoin_poly, ptsTo_gf16_window (workPtr + 2#64) workRest j 16 (by omega) (by omega)]; sep_perm

/-- Scalar XOR tail loop (`blk 51 -> blk 52 -> blk 53 -> blk 54`). -/
private theorem ir_scalar_xor_from_51 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (polyPtr workPtr : BitVec 64) (acc workRest : List GF16) (j0 k : Nat)
    (v6 v8 v9 v10 v11 v12 : Val) (R : SepProp)
    (hlen : acc.length = workRest.length) (hj0 : j0 < acc.length)
    (_hk_bnd : k + 1 < 2 ^ 64) (h2len : 2 * acc.length < 2 ^ 64)
    (hcont :
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 54
        [.i64 (BitVec.ofNat 64 (k + 1)), v6, .i64 workPtr, v8, .i64 polyPtr, v9, v10,
          .i64 (BitVec.ofNat 64 acc.length), .i64 (workPtr + 2#64), .i64 (BitVec.ofNat 64 acc.length),
          v11, v12]
        (ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add acc workRest)) ∗
          ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R)) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 51
      [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 acc.length), .i64 (BitVec.ofNat 64 j0),
        .i64 (workPtr + 2#64), .i64 polyPtr, .i64 (BitVec.ofNat 64 acc.length),
        v6, .i64 workPtr, v8, v9, v10, v11, v12]
      (ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (acc.take j0) (workRest.take j0) ++ acc.drop j0)) ∗
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) := by
  ir_enter
  rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by rw [BitVec.ofNat_add]]
  suffices hloop : ∀ (rem j : Nat), j + rem = acc.length → 1 ≤ rem →
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 52
        [.i64 (BitVec.ofNat 64 acc.length), .i64 (BitVec.ofNat 64 j), .i64 (workPtr + 2#64),
          .i64 polyPtr, .i64 (BitVec.ofNat 64 acc.length), .i64 (BitVec.ofNat 64 (k + 1)),
          v6, .i64 workPtr, v8, v9, v10, v11, v12]
        (ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (acc.take j) (workRest.take j) ++ acc.drop j)) ∗
          ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) by
    exact hloop (acc.length - j0) j0 (by omega) (by omega)
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem ih =>
    intro j hsum _
    have hj_lt : j < acc.length := by omega
    set curAcc := List.zipWith GF16.add (acc.take j) (workRest.take j) ++ acc.drop j
    have hcur_len : curAcc.length = acc.length := by simp [curAcc, hlen]; omega
    have hcur_take : curAcc.take j = List.zipWith GF16.add (acc.take j) (workRest.take j) := by
      dsimp only [curAcc]
      have hlen_z : (List.zipWith GF16.add (acc.take j) (workRest.take j)).length = j := by simp [hlen]; omega
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_drop : curAcc.drop j = acc.drop j := by
      dsimp only [curAcc]; rw [List.drop_append_of_le_length (by simp [hlen]; omega)]
      simp [hlen]
    have hcur_get : (curAcc[j]'(by omega)) = acc[j]'hj_lt := by
      have hd := List.drop_eq_getElem_cons (show j < curAcc.length by omega)
      rw [hcur_drop, List.drop_eq_getElem_cons hj_lt] at hd; exact (List.cons.inj hd).1.symm
    ir_enter
    have heq_len := condHolds_EQ_subPState_u64 acc.length j (by omega) (by omega)
    constructor
    · intro h; rw [heq_len] at h; simp at h; omega
    · intro _
      rw [show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by rw [BitVec.ofNat_add]]
      ir_enter
      have hshl1 : (BitVec.ofNat 64 j) <<< 1 = BitVec.ofNat 64 (2 * j) := shl1_ofNat64 (by omega)
      ir_sep_rw [ptsTo_gf16_at polyPtr curAcc j (by omega) (by omega)]
      ir_sep_rw [ptsTo_gf16_at (workPtr + 2#64) workRest j (by omega) (by omega)]
      ir_sep_rw [show ptsToU16 (polyPtr + BitVec.ofNat 64 (2 * j)) .full (curAcc[j]'(by omega)).value =
          ptsToU16 (polyPtr + (BitVec.ofNat 64 j) <<< 1) .full (curAcc[j]'(by omega)).value by rw [hshl1]]
      ir_sep_rw [show ptsToU16 ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) .full (workRest[j]'(by omega)).value =
          ptsToU16 ((workPtr + 2#64) + (BitVec.ofNat 64 j) <<< 1) .full (workRest[j]'(by omega)).value by rw [hshl1]]
      ir_steps
      have hxor16 : (BitVec.zeroExtend 32 (curAcc[j]'(by omega)).value ^^^
          BitVec.zeroExtend 32 (workRest[j]'(by omega)).value).truncate 16 =
          (GF16.add (acc[j]'hj_lt) (workRest[j]'(by omega))).value := by
        rw [hcur_get]; unfold GF16.add BitVec.truncate BitVec.zeroExtend
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [hk]
      set nextAcc := List.zipWith GF16.add (acc.take (j + 1)) (workRest.take (j + 1)) ++ acc.drop (j + 1)
      have hrejoin_poly :
          (ptsTo polyPtr .full (gf16ListLeBytes (curAcc.take j)) ∗
            ptsToU16 (polyPtr + BitVec.ofNat 64 (2 * j)) .full (GF16.add (acc[j]'hj_lt) (workRest[j]'(by omega))).value ∗
            ptsTo (polyPtr + BitVec.ofNat 64 (2 * (j + 1))) .full (gf16ListLeBytes (curAcc.drop (j + 1)))) =
          ptsTo polyPtr .full (gf16ListLeBytes nextAcc) := by
        have hdrop1 : curAcc.drop (j + 1) = acc.drop (j + 1) := by
          rw [← List.drop_drop, hcur_drop, List.drop_drop]
        have hnxt_eq : nextAcc = List.zipWith GF16.add (acc.take j) (workRest.take j) ++
            (GF16.add (acc[j]'hj_lt) (workRest[j]'(by omega)) :: acc.drop (j + 1)) := by
          have hz := zipWith_take_step GF16.add acc workRest j 1 hlen
          have h1 : (acc.drop j).take 1 = [acc[j]'hj_lt] := by rw [List.drop_eq_getElem_cons hj_lt]; rfl
          have h2 : (workRest.drop j).take 1 = [workRest[j]'(by omega)] := by rw [List.drop_eq_getElem_cons (by omega)]; rfl
          rw [h1, h2] at hz; simpa [nextAcc] using hz.symm
        rw [hcur_take, hdrop1, hnxt_eq, gf16ListLeBytes_append, gf16ListLeBytes_cons]
        have hl1 : (gf16ListLeBytes (List.zipWith GF16.add (acc.take j) (workRest.take j))).length = 2 * j := by
          rw [gf16ListLeBytes_length]; simp [hlen]; omega
        have hl2 : (leBytes16 (GF16.add (acc[j]'hj_lt) (workRest[j]'(by omega))).value).length = 2 := by simp [leBytes16]
        have hl3 : (gf16ListLeBytes (acc.drop (j + 1))).length = 2 * (acc.length - (j + 1)) := by
          rw [gf16ListLeBytes_length, List.length_drop]; omega
        rw [ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1,
          ptsTo_append (by rw [hl2, hl3]; omega), hl2, bv_add_ofNat_add,
          show 2 * j + 2 = 2 * (j + 1) by omega]; rfl
      have hne_end := condHolds_NE_subPState_u64 acc.length (j + 1) (by omega) (by omega)
      constructor
      · intro hne
        rw [hne_end] at hne
        have hrem_pos : 1 ≤ rem := by simp only [decide_eq_true_eq] at hne; omega
        rw [hshl1, hxor16]
        refine VDec.IR.IRReaches.conseq ?_ (ih (j + 1) (by omega) hrem_pos)
        rw [← hrejoin_poly, ptsTo_gf16_at (workPtr + 2#64) workRest j (by omega) (by omega)]; sep_perm
      · intro heq
        rw [hne_end] at heq
        have hj_end : j + 1 = acc.length := by simp only [decide_eq_false_iff_not] at heq; omega
        have hnxt_full : nextAcc = List.zipWith GF16.add acc workRest := by
          dsimp only [nextAcc]; rw [hj_end, List.take_length, List.take_of_length_le (by omega),
            List.drop_length, List.append_nil]
        rw [hshl1, hxor16]
        refine VDec.IR.IRReaches.conseq ?_ hcont
        rw [← hnxt_full, ← hrejoin_poly, ptsTo_gf16_at (workPtr + 2#64) workRest j (by omega) (by omega)]; sep_perm

set_option maxHeartbeats 600000 in
/-- Interpolation path (`blk 35 .. blk 63 -> blk 64`): interpolates `pts = pointsVecs[idx]`
    and stores `some (polyLagrangeInterpVal pts)` into `polys[idx]`. -/
private theorem ir_interp_from_35 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (selfPtr pvPtr ptsPtr : BitVec 64) (pts : List Pt)
    (idx x ptsNeeded pa sa : Nat) (R : SepProp)
    (hidx16 : idx < 16) (hpts_pos : 1 ≤ pts.length)
    (hreq_ok : 2 * (pts.length + 1) ≤ A.maxReq)
    (hpa_ok : A.allocPhys (2 * pts.length) + A.allocPhys (2 * (pts.length + 1)) +
      A.allocPhys (2 * (pts.length + 1)) ≤ pa)
    (hsa_ok : A.allocSlots (2 * pts.length) + A.allocSlots (2 * (pts.length + 1)) +
      A.allocSlots (2 * (pts.length + 1)) ≤ sa)
    (_ha0_bnd : (ab 0).toNat + 588 ≤ 2 ^ 64)
    (hcont :
      let pa' := pa - A.allocPhys (2 * pts.length) - A.allocPhys (2 * (pts.length + 1)) - A.allocPhys (2 * (pts.length + 1))
      let sa' := sa - A.allocSlots (2 * pts.length) - A.allocSlots (2 * (pts.length + 1)) - A.allocSlots (2 * (pts.length + 1))
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 64
        [.i64 (ab 0 + BitVec.ofNat 64 (84 + idx * 24)), .i64 (BitVec.ofNat 64 x),
          .i64 (BitVec.ofNat 64 ptsNeeded), .i64 24#64, .i64 selfPtr]
        (ptsToUninit (ab 0) 28 ∗
          ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
          ptsToUninit (ab 0 + 36#64) 16 ∗
          ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
          ptsToU64 (ab 0 + 76#64) .full 16#64 ∗
          ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr ∗
          ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
          PolyOwn A.Block (ab 0 + BitVec.ofNat 64 (84 + idx * 24)) .full (polyLagrangeInterpVal pts) ∗
          ptsToUninit (ab 0 + 492#64) 72 ∗
          ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
          A.Heap pa' sa' ∗ cpuInv ∗ R)) :
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 35
      [.i64 (BitVec.ofNat 64 idx), .i64 (ab 0 + BitVec.ofNat 64 (84 + idx * 24)),
        .i64 (BitVec.ofNat 64 x), .i64 (BitVec.ofNat 64 ptsNeeded), .i64 24#64, .i64 selfPtr]
      (ptsToUninit (ab 0) 28 ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
        ptsToUninit (ab 0 + 36#64) 16 ∗
        ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
        ptsToU64 (ab 0 + 76#64) .full 16#64 ∗
        ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr ∗
        ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
        OptPolyOwn A.Block (ab 0 + BitVec.ofNat 64 (84 + idx * 24)) none ∗
        ptsToUninit (ab 0 + 492#64) 72 ∗
        ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
        A.Heap pa sa ∗ cpuInv ∗ R) := by
  let a0 := ab 0
  have hmax := A.maxReq_le
  have hpts_lt63 : 2 * (pts.length + 1) < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
  have hn_lt63 : pts.length < 2 ^ 63 := by omega
  have hshl4 : (BitVec.ofNat 64 idx) <<< 4 = BitVec.ofNat 64 (idx * 16) := shl4_ofNat64 (by omega)
  have hshl1_n : (BitVec.ofNat 64 pts.length) <<< 1 = BitVec.ofNat 64 (2 * pts.length) := shl1_ofNat64 (by omega)
  have hshl1_n1 : (BitVec.ofNat 64 (pts.length + 1)) <<< 1 = BitVec.ofNat 64 (2 * (pts.length + 1)) := shl1_ofNat64 (by omega)
  -- `blk 35`: bounds check `idx < 16`
  ir_enter; ir_steps
  have hcs16 := condHolds_CS_subPState_u64 idx 16 (by omega) (by decide)
  constructor
  · intro h; rw [hcs16] at h; simp at h; omega
  · intro _
    -- `blk 36`: load `pts.length` from `pvPtr + idx * 16 + 8`
    ir_enter
    ir_sep_rw [show ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) =
        ptsToU64 (pvPtr + (BitVec.ofNat 64 idx) <<< 4 + 8#64) .full (BitVec.ofNat 64 pts.length) by rw [hshl4]]
    ir_steps
    constructor
    · intro h0; exfalso; simp only [beq_iff_eq] at h0; have := congrArg BitVec.toNat h0; simp at this; omega
    · intro _
      -- `blk 37`: load `ptsPtr`, call shim + `__rust_alloc(2 * n, 2)` -> `polyPtr`
      ir_enter
      ir_sep_rw [show ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr =
          ptsToU64 (pvPtr + (BitVec.ofNat 64 idx) <<< 4) .full ptsPtr by rw [hshl4]]
      ir_steps
      ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      ir_steps
      ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa sa A.allocStackNeed)) with polyPtr
      swap
      · rw [hshl1_n]; refine ⟨by simp; omega, by simp; omega, by decide, by simp; omega, ?_, ?_⟩
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * pts.length < 2 ^ 64)]; omega
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * pts.length < 2 ^ 64)]; omega
      ir_pure_left ⟨hpoly_ne, hpoly_al, hpoly_va, hpoly_bnd⟩
      rw [hshl1_n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * pts.length < 2 ^ 64)] at hpoly_va hpoly_bnd ⊢
      ir_steps
      constructor
      · intro h0; simp only [beq_iff_eq] at h0; exact absurd h0 hpoly_ne
      · intro _
        -- `blk 38`: store `poly` header at `a0 + 516..540`, call `lagrange_interpolate_prepare(a0 + 540, ptsPtr, n)`
        ir_enter
        have ha492_split : ptsToUninit (a0 + 492#64) 72 =
            (ptsToUninit (a0 + 492#64) 24 ∗ ptsToUninit (a0 + 516#64) 16 ∗
              ptsToUninit (a0 + 532#64) 8 ∗ ptsToUninit (a0 + 540#64) 24) := by
          rw [show (72 : Nat) = 24 + (16 + (8 + 24)) from rfl,
            ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            show a0 + 492#64 + BitVec.ofNat 64 24 = a0 + 516#64 by rw [BitVec.add_assoc]; rfl,
            show a0 + 516#64 + BitVec.ofNat 64 16 = a0 + 532#64 by rw [BitVec.add_assoc]; rfl,
            show a0 + 532#64 + BitVec.ofNat 64 8 = a0 + 540#64 by rw [BitVec.add_assoc]; rfl]
        have ha516_eq : a0 + 588#64 + 0xffffffffffffffb8#64 = a0 + 516#64 := by rw [BitVec.add_assoc]; rfl
        have ha532_eq : a0 + 588#64 + 0xffffffffffffffc8#64 = a0 + 532#64 := by rw [BitVec.add_assoc]; rfl
        have ha540_eq : a0 + 588#64 + 0xffffffffffffffd0#64 = a0 + 540#64 := by rw [BitVec.add_assoc]; rfl
        have ha548_eq : a0 + 588#64 + 0xffffffffffffffd8#64 = a0 + 548#64 := by rw [BitVec.add_assoc]; rfl
        have ha556_eq : a0 + 588#64 + 0xffffffffffffffe0#64 = a0 + 556#64 := by rw [BitVec.add_assoc]; rfl
        ir_sep_rw [ha492_split]
        ir_sep_rw [show ptsToUninit (a0 + 516#64) 16 = ptsToUninit (a0 + 588#64 + 0xffffffffffffffb8#64) 16 by rw [ha516_eq]]
        ir_sep_rw [show ptsToUninit (a0 + 532#64) 8 = ptsToUninit (a0 + 588#64 + 0xffffffffffffffc8#64) 8 by rw [ha532_eq]]
        ir_steps
        set pa1 := pa - A.allocPhys (2 * pts.length)
        set sa1 := sa - A.allocSlots (2 * pts.length)
        ir_call (abiCallSpec 3 1 (prepRawAbiSpec A (a0 + 540#64) ptsPtr dqDec pts pa1 sa1 prepSN cpuInv)) with _prepRet
        swap
        · exact ⟨rfl, rfl, rfl, hreq_ok, by omega, by omega⟩
        unfold PolyLagrangePrepRawPostGen
        ir_exists prepPtr
        ir_pure_left ⟨_, hprep_ne, _, hprep_bnd⟩
        ir_sep_rw [show ptsToU64 (a0 + 540#64 + 16#64) .full (BitVec.ofNat 64 (pts.length + 1)) =
            ptsToU64 (a0 + 588#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 (pts.length + 1)) by
          rw [ha556_eq, BitVec.add_assoc]; rfl]
        ir_steps
        constructor
        · intro h0; exfalso; simp only [beq_iff_eq] at h0; have := congrArg BitVec.toNat h0; simp at this; omega
        · intro _
          -- `blk 39`: alloc `workPtr` (`2 * (n + 1)` bytes, align 2)
          ir_enter
          ir_sep_rw [show ptsToU64 (a0 + 540#64 + 8#64) .full prepPtr =
              ptsToU64 (a0 + 588#64 + 0xffffffffffffffd8#64) .full prepPtr by
            rw [ha548_eq, BitVec.add_assoc]; rfl]
          ir_steps
          ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
          ir_steps
          set pa2 := pa1 - A.allocPhys (2 * (pts.length + 1))
          set sa2 := sa1 - A.allocSlots (2 * (pts.length + 1))
          ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa2 sa2 A.allocStackNeed)) with workPtr
          swap
          · rw [hshl1_n1]; refine ⟨by simp; omega, by simp; omega, by decide, by simp; omega, ?_, ?_⟩
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (pts.length + 1) < 2 ^ 64)]; omega
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (pts.length + 1) < 2 ^ 64)]; omega
          ir_pure_left ⟨hwork_ne, hwork_al, hwork_va, hwork_bnd⟩
          rw [hshl1_n1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (pts.length + 1) < 2 ^ 64)] at hwork_va hwork_bnd ⊢
          ir_steps
          constructor
          · intro h0; simp only [beq_iff_eq] at h0; exact absurd h0 hwork_ne
          · intro _
            -- `blk 40`: `memcpy(workPtr, prepPtr, 2*(n+1))`, `lagrange_interpolate_complete(workPtr, n+1, ptsPtr, n, 0)`
            ir_enter
            have ha0_split : ptsToUninit a0 28 =
                (ptsToUninit a0 4 ∗ ptsToUninit (a0 + 4#64) 8 ∗ ptsToUninit (a0 + 12#64) 8 ∗ ptsToUninit (a0 + 20#64) 8) := by
              rw [show (28 : Nat) = 4 + (8 + (8 + 8)) from rfl,
                ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                show a0 + BitVec.ofNat 64 4 = a0 + 4#64 from rfl,
                show a0 + 4#64 + BitVec.ofNat 64 8 = a0 + 12#64 by rw [BitVec.add_assoc]; rfl,
                show a0 + 12#64 + BitVec.ofNat 64 8 = a0 + 20#64 by rw [BitVec.add_assoc]; rfl]
            have ha36_split : ptsToUninit (a0 + 36#64) 16 = (ptsToUninit (a0 + 36#64) 8 ∗ ptsToUninit (a0 + 44#64) 8) := by
              rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide),
                show a0 + 36#64 + BitVec.ofNat 64 8 = a0 + 44#64 by rw [BitVec.add_assoc]; rfl]
            ir_sep_rw [ha0_split, ha36_split]
            ir_steps
            have hprep_bytes_len : (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients).length = 2 * (pts.length + 1) := by
              rw [gf16ListLeBytes_length, polyLagrangePrepVal_length]; omega
            have hwork_u_eq : ptsToUninit workPtr (2 * (pts.length + 1)) =
                ptsToUninit workPtr (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (pts.length + 1) < 2 ^ 64)]
            ir_sep_rw [hwork_u_eq]
            ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients))) with _mc0
            swap
            · rw [hprep_bytes_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (pts.length + 1) < 2 ^ 64)]
              exact ⟨rfl, hwork_bnd, hprep_bnd⟩
            ir_steps
            ir_call (abiCallSpec 5 0 (compStepAbiSpec workPtr ptsPtr dqDec pts 0 compSN cpuInv))
            swap
            · exact ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩
            ir_steps
            have hsub1 : BitVec.ofNat 64 (pts.length + 1) - 1#64 = BitVec.ofNat 64 pts.length := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
            have hand_n := and_isize_max_ofNat64 hn_lt63
            rw [hsub1, hand_n]
            have hhi_n := condHolds_HI_subPState_u64 pts.length pts.length (by omega) (by omega)
            constructor
            · intro h; rw [hhi_n] at h; simp at h
            · intro _
              -- `blk 41 -> blk 42 -> blk 43`: copy `work[1..n]` (`rest0`) to `polyPtr`
              ir_enter
              rw [and_isize_max_ofNat64 (by omega : pts.length + 1 < 2 ^ 63)]
              have heq_n1 := condHolds_EQ_subPState_u64 (pts.length + 1) 1 (by omega) (by decide)
              constructor
              · intro h; rw [heq_n1] at h; simp only [decide_eq_true_eq] at h; omega
              · intro _
                -- `blk 42`: `memcpy(polyPtr, workPtr + 2, 2 * n)`
                ir_enter
                set comp0 := (polyLagrangeCompVal (polyLagrangePrepVal pts) pts 0).coefficients
                have hcomp0_len : comp0.length = pts.length + 1 := by
                  rw [polyLagrangeCompVal_length, polyLagrangePrepVal_length]
                rcases hcomp0_eq : comp0 with _ | ⟨w0, rest0⟩
                · rw [hcomp0_eq] at hcomp0_len; simp at hcomp0_len
                · have hrest0_len : rest0.length = pts.length := by
                    rw [hcomp0_eq, List.length_cons] at hcomp0_len; omega
                  ir_sep_rw [ptsTo_gf16_head_tail workPtr w0 rest0 (by omega)]
                  have hrest0_bytes_len : (gf16ListLeBytes rest0).length = 2 * pts.length := by
                    rw [gf16ListLeBytes_length, hrest0_len]; omega
                  have hpoly_u_eq : ptsToUninit polyPtr (2 * pts.length) =
                      ptsToUninit polyPtr (BitVec.ofNat 64 (2 * pts.length)).toNat := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * pts.length < 2 ^ 64)]
                  rw [hshl1_n, show polyPtr + 0#64 <<< 1 = polyPtr by simp]
                  ir_sep_rw [hpoly_u_eq]
                  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (gf16ListLeBytes rest0))) with _mc1
                  swap
                  · rw [hrest0_bytes_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * pts.length < 2 ^ 64)]
                    have hw2_bnd : (workPtr + 2#64).toNat + 2 * pts.length ≤ 2 ^ 64 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega)]; omega
                    exact ⟨rfl, hpoly_bnd, hw2_bnd⟩
                  ir_steps
                  -- Rejoin `workPtr` to full uninit (`2 * (n + 1)` bytes) for cleanup or next iteration
                  have hwork_rejoin :
                      (ptsToU16 workPtr .full w0.value ∗ ptsTo (workPtr + 2#64) .full (gf16ListLeBytes rest0)) ⊢
                        |==> ptsToUninit workPtr (2 * (pts.length + 1)) := by
                    rw [← ptsTo_gf16_head_tail workPtr w0 rest0 (by omega)]
                    have hl : (gf16ListLeBytes (w0 :: rest0)).length = 2 * (pts.length + 1) := by
                      rw [gf16ListLeBytes_length, List.length_cons, hrest0_len]; omega
                    rw [← hl]; exact ptsTo_uninit_of_full workPtr (gf16ListLeBytes (w0 :: rest0))
                  -- Helper: cleanup `blk 59 -> blk 60 -> blk 61 -> blk 63 -> blk 64`
                  have hblk59 : ∀ (finCoeffs : List GF16), finCoeffs.length = pts.length →
                      finCoeffs = (polyLagrangeInterpVal pts).coefficients →
                      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 59
                        [.i64 workPtr, .i64 (a0 + BitVec.ofNat 64 (84 + idx * 24)), .i64 (BitVec.ofNat 64 x), .i64 selfPtr]
                        (ptsToUninit a0 12 ∗
                          ptsToU64 (a0 + 12#64) .full ptsPtr ∗
                          ptsToU64 (a0 + 20#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                          ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
                          ptsToU64 (a0 + 36#64) .full prepPtr ∗
                          ptsToU64 (a0 + 44#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
                          ptsToU64 (a0 + 68#64) .full pvPtr ∗
                          ptsToU64 (a0 + 76#64) .full 16#64 ∗
                          ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr ∗
                          ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
                          OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (84 + idx * 24)) none ∗
                          ptsToUninit (a0 + 492#64) 24 ∗
                          ptsToU64 (a0 + 516#64) .full (BitVec.ofNat 64 pts.length) ∗
                          ptsToU64 (a0 + 524#64) .full polyPtr ∗
                          ptsToU64 (a0 + 532#64) .full (BitVec.ofNat 64 pts.length) ∗
                          ptsToU64 (a0 + 540#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                          ptsToU64 (a0 + 548#64) .full prepPtr ∗
                          ptsToU64 (a0 + 556#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                          ptsTo polyPtr .full (gf16ListLeBytes finCoeffs) ∗ A.Block polyPtr (2 * pts.length) ∗
                          ptsToUninit workPtr (2 * (pts.length + 1)) ∗ A.Block workPtr (2 * (pts.length + 1)) ∗
                          ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
                          A.Block prepPtr (2 * (pts.length + 1)) ∗
                          ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
                          A.Heap (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) ∗
                          cpuInv ∗ R) := by
                    intro finCoeffs hfin_len hfin_eq
                    ir_enter
                    have ha516_pair :
                        (ptsToU64 (a0 + 516#64) .full (BitVec.ofNat 64 pts.length) ∗
                          ptsToU64 (a0 + 524#64) .full polyPtr) =
                        ptsTo (a0 + 468#64 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) := by
                      rw [show a0 + 468#64 + 0x30#64 = a0 + 516#64 by rw [BitVec.add_assoc]; rfl,
                        ← ptsTo_u64_pair_to_ptsTo16, show a0 + 516#64 + 8#64 = a0 + 524#64 by rw [BitVec.add_assoc]; rfl]
                    have ha492_sp : ptsToUninit (a0 + 492#64) 24 =
                        (ptsToUninit (a0 + 588#64 + 0xffffffffffffffa0#64) 16 ∗
                          ptsToUninit (a0 + 588#64 + 0xffffffffffffffb0#64) 8) := by
                      rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
                        show a0 + 588#64 + 0xffffffffffffffa0#64 = a0 + 492#64 by rw [BitVec.add_assoc]; rfl,
                        show a0 + 588#64 + 0xffffffffffffffb0#64 = a0 + 492#64 + BitVec.ofNat 64 16 by
                          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
                    ir_sep_rw [ha516_pair, ha492_sp]
                    ir_sep_rw [show ptsToU64 (a0 + 532#64) .full (BitVec.ofNat 64 pts.length) =
                        ptsToU64 (a0 + 588#64 + 0xffffffffffffffc8#64) .full (BitVec.ofNat 64 pts.length) by rw [ha532_eq]]
                    ir_steps
                    ir_sep_rw [show ptsTo (a0 + 588#64 + 0xffffffffffffffa0#64) .full
                        (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) =
                        ptsTo (a0 + 588#64 + 0xffffffffffffffa0#64) .full (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) by
                      rw [word128_of_pair64]]
                    refine VDec.IR.wpOps_step ⟨abiCallSpec 3 0 (unifiedRdlDeallocNoRefundSpec A.Heap A.Block workPtr (2 * (pts.length + 1))
                        (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) A.freeStackNeed),
                      (ptsTo (a0 + 588#64 + 0xffffffffffffffa0#64) .full (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) ∗
                        ptsToU64 (a0 + 588#64 + 0xffffffffffffffb0#64) .full (BitVec.ofNat 64 pts.length) ∗
                        ptsToU64 (a0 + 588#64 + 0xffffffffffffffc8#64) .full (BitVec.ofNat 64 pts.length) ∗
                        ptsTo (a0 + 468#64 + 48#64) .full (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) ∗
                        ptsToU64 (a0 + 44#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
                        ptsToUninit a0 12 ∗ ptsToU64 (a0 + 12#64) .full ptsPtr ∗
                        ptsToU64 (a0 + 20#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                        ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
                        ptsToU64 (a0 + 36#64) .full prepPtr ∗ ptsToU64 (a0 + 68#64) .full pvPtr ∗
                        ptsToU64 (a0 + 76#64) .full 16#64 ∗
                        ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr ∗
                        ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
                        OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (84 + idx * 24)) none ∗
                        ptsToU64 (a0 + 540#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                        ptsToU64 (a0 + 548#64) .full prepPtr ∗
                        ptsToU64 (a0 + 556#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                        ptsTo polyPtr .full (gf16ListLeBytes finCoeffs) ∗ A.Block polyPtr (2 * pts.length) ∗
                        ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
                        A.Block prepPtr (2 * (pts.length + 1)) ∗
                        ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv ∗ R),
                      ?_, ?_, ?_⟩
                    · simp only [dmCallees, VDec.Lift.calleeEnvOfList]; exact ⟨workPtr, 2 * (pts.length + 1), _, _, rfl⟩
                    · dsimp only [abiCallSpec, VDec.Lift.abiCallPre, unifiedRdlDeallocNoRefundSpec,
                        VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.regsOfArgs]
                      refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hwork_ne⟩ Entails.rfl))
                    intro retVals hrl _
                    cases retVals; swap; · simp at hrl
                    simp only [abiCallSpec, VDec.Lift.abiCallPost, unifiedRdlDeallocNoRefundSpec,
                      List.reverse_nil, List.nil_append]
                    ir_sep_rw [show ptsToU64 (a0 + 540#64) .full (BitVec.ofNat 64 (pts.length + 1)) =
                        ptsToU64 (a0 + 588#64 + 0xffffffffffffffd0#64) .full (BitVec.ofNat 64 (pts.length + 1)) by rw [ha540_eq]]
                    ir_steps
                    constructor
                    · intro h0; exfalso; simp only [beq_iff_eq] at h0; have := congrArg BitVec.toNat h0; simp at this; omega
                    · intro _
                      -- `blk 60`: free `prepPtr`
                      ir_enter; ir_steps
                      have hprep_u : ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ⊢
                          |==> ptsToUninit prepPtr (2 * (pts.length + 1)) := by
                        simpa [hprep_bytes_len] using ptsTo_uninit_of_full prepPtr (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients)
                      ir_sep_rw [hprep_u]
                      ir_call (abiCallSpec 3 0 (unifiedRdlDeallocNoRefundSpec A.Heap A.Block prepPtr (2 * (pts.length + 1))
                        (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) A.freeStackNeed))
                      ir_steps
                      -- `blk 61`: copy temp `a0+492..516` into `a0+540..564`, check `polys[idx]` is `None` (`<s 1`)
                      ir_enter
                      dsimp only [OptPolyOwn]
                      ir_pure_left hslot_bnd
                      have ha540_u : (ptsToU64 (a0 + 588#64 + 0xffffffffffffffd0#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                          ptsToU64 (a0 + 548#64) .full prepPtr ∗
                          ptsToU64 (a0 + 556#64) .full (BitVec.ofNat 64 (pts.length + 1))) ⊢
                          |==> (ptsToUninit (a0 + 588#64 + 0xffffffffffffffd0#64) 16 ∗
                            ptsToUninit (a0 + 588#64 + 0xffffffffffffffe0#64) 8) := by
                        have h1 := ptsToU64_to_uninit (a0 + 588#64 + 0xffffffffffffffd0#64) (BitVec.ofNat 64 (pts.length + 1))
                        have h2 := ptsToU64_to_uninit (a0 + 548#64) prepPtr
                        have h3 := ptsToU64_to_uninit (a0 + 556#64) (BitVec.ofNat 64 (pts.length + 1))
                        refine Entails.trans (sepConj_mono h1 (Entails.trans (sepConj_mono h2 h3) (bupd_sepConj _ _)))
                          (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                        rw [← sepConj_assoc,
                          show a0 + 548#64 = (a0 + 588#64 + 0xffffffffffffffd0#64) + BitVec.ofNat 64 8 by rw [ha540_eq, BitVec.add_assoc]; rfl,
                          ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64), ha556_eq]; exact Entails.rfl
                      ir_sep_rw [ha540_u]
                      ir_steps
                      constructor
                      swap
                      · intro hdead; exfalso; dsimp [vecNoneNicheWord] at hdead; exact absurd hdead (by decide)
                      intro _
                      -- `blk 63`: store `a0+540..564` into `polysSlot`, check `cap != -1`, jump `blk 64`
                      ir_enter
                      have hslot_u : (ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full vecNoneNicheWord ∗
                          ptsToUninit (a0 + BitVec.ofNat 64 (84 + idx * 24) + 8#64) 16) ⊢
                          |==> (ptsToUninit (a0 + BitVec.ofNat 64 (84 + idx * 24)) 16 ∗
                            ptsToUninit (a0 + BitVec.ofNat 64 (84 + idx * 24) + 16#64) 8) := by
                        refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _))
                          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                        rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide),
                          ← sepConj_assoc,
                          show a0 + BitVec.ofNat 64 (84 + idx * 24) + 8#64 =
                            (a0 + BitVec.ofNat 64 (84 + idx * 24)) + BitVec.ofNat 64 8 from rfl,
                          ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
                          show a0 + BitVec.ofNat 64 (84 + idx * 24) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 =
                            a0 + BitVec.ofNat 64 (84 + idx * 24) + 16#64 by rw [BitVec.add_assoc]; rfl]
                        exact Entails.rfl
                      ir_sep_rw [hslot_u]
                      ir_steps
                      have hcap_load :
                          word64OfBytesLE (List.take 8 (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE
                            (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) 0))) 0 =
                          BitVec.ofNat 64 pts.length := by
                        rw [word128_of_pair64, word128_of_pair64, List.take_left' (by simp [leBytes64]),
                          AtomSep.Pure.word64OfBytesLE_leBytes64]
                      have hne_neg1 : ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 pts.length) 1#64) = false := by
                        rw [AtomSep.conditionHolds_EQ_addPState]
                        have hne : BitVec.ofNat 64 pts.length + 1#64 ≠ 0#64 := fun he => by
                          have := congrArg BitVec.toNat he; simp at this; omega
                        simp [hne]
                      constructor
                      · intro h; rw [hcap_load, hne_neg1] at h; exact absurd h (by decide)
                      · intro _
                        have hslot_w128 :
                            ptsTo (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full
                              (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) 0)) =
                            (ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full (BitVec.ofNat 64 pts.length) ∗
                              ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24) + 8#64) .full polyPtr) := by
                          rw [word128_of_pair64, word128_of_pair64, ptsTo_u64_pair_to_ptsTo16]
                        ir_sep_rw [hslot_w128]
                        -- Fold `PolyOwn` at `polysSlot` and reclaim `a0` scratch back to `ptsToUninit`!
                        have hfold_poly :
                            (ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full (BitVec.ofNat 64 pts.length) ∗
                              ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24) + 8#64) .full polyPtr ∗
                              ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24) + 16#64) .full (BitVec.ofNat 64 pts.length) ∗
                              ptsTo polyPtr .full (gf16ListLeBytes finCoeffs) ∗ A.Block polyPtr (2 * pts.length)) ⊢
                            PolyOwn A.Block (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full (polyLagrangeInterpVal pts) := by
                          unfold PolyOwn SpqrFlatVecOwn
                          rw [← hfin_eq]
                          have hlen_bs : (gf16ListLeBytes finCoeffs).length = pts.length * 2 := by
                            rw [gf16ListLeBytes_length, hfin_len]
                          refine Entails.trans ?_ (sepExists_intro _ pts.length)
                          refine Entails.trans ?_ (sepExists_intro _ polyPtr)
                          refine pure_sepConj_intro_left ⟨hslot_bnd, by omega, by omega, by omega, by omega,
                            hpoly_ne, by omega, by omega⟩ ?_
                          have hne0 : pts.length ≠ 0 := by omega
                          simp only [hne0, ↓reduceIte, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero,
                            show (gf16ListLeBytes finCoeffs).length / 2 = pts.length by rw [hlen_bs]; omega,
                            show pts.length * 2 = 2 * pts.length by omega]
                          sep_perm
                        have hrecl_0_28 : (ptsToUninit a0 12 ∗ ptsToU64 (a0 + 12#64) .full ptsPtr ∗
                            ptsToU64 (a0 + 20#64) .full (BitVec.ofNat 64 (pts.length + 1))) ⊢ |==> ptsToUninit a0 28 := by
                          refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)) (bupd_sepConj _ _)))
                            (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
                          rw [← sepConj_assoc,
                            show a0 + 12#64 = a0 + BitVec.ofNat 64 12 from rfl, ← ptsToUninit_add (by decide : 12 + 8 ≤ 2 ^ 64),
                            show a0 + 20#64 = a0 + BitVec.ofNat 64 20 from rfl, ← ptsToUninit_add (by decide : 20 + 8 ≤ 2 ^ 64)]
                          exact Entails.rfl
                        have hrecl_36_16 : (ptsToU64 (a0 + 36#64) .full prepPtr ∗
                            ptsToU64 (a0 + 44#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1)))) ⊢ |==> ptsToUninit (a0 + 36#64) 16 := by
                          refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
                            (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                          rw [show a0 + 44#64 = (a0 + 36#64) + BitVec.ofNat 64 8 by rw [BitVec.add_assoc]; rfl,
                            ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]; exact Entails.rfl
                        have hrecl_492_72 :
                            (ptsTo (a0 + 588#64 + 0xffffffffffffffa0#64) .full (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) ∗
                              ptsToU64 (a0 + 588#64 + 0xffffffffffffffb0#64) .full (BitVec.ofNat 64 pts.length) ∗
                              ptsTo (a0 + 468#64 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) ∗
                              ptsToU64 (a0 + 588#64 + 0xffffffffffffffc8#64) .full (BitVec.ofNat 64 pts.length) ∗
                              ptsTo (a0 + 588#64 + 0xffffffffffffffd0#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) ∗
                              ptsToU64 (a0 + 588#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 pts.length)) ⊢
                            |==> ptsToUninit (a0 + 492#64) 72 := by
                          have h1 : ptsTo (a0 + 588#64 + 0xffffffffffffffa0#64) .full (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) ⊢ |==> ptsToUninit (a0 + 492#64) 16 := by
                            rw [show a0 + 588#64 + 0xffffffffffffffa0#64 = a0 + 492#64 by rw [BitVec.add_assoc]; rfl]
                            simpa [leBytes64] using ptsTo_uninit_of_full (a0 + 492#64) (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr)
                          have h2 : ptsToU64 (a0 + 588#64 + 0xffffffffffffffb0#64) .full (BitVec.ofNat 64 pts.length) ⊢ |==> ptsToUninit (a0 + 508#64) 8 := by
                            rw [show a0 + 588#64 + 0xffffffffffffffb0#64 = a0 + 508#64 by rw [BitVec.add_assoc]; rfl]
                            exact ptsToU64_to_uninit _ _
                          have h3 : ptsTo (a0 + 468#64 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) ⊢ |==> ptsToUninit (a0 + 516#64) 16 := by
                            rw [show a0 + 468#64 + 0x30#64 = a0 + 516#64 by rw [BitVec.add_assoc]; rfl]
                            simpa [leBytes64] using ptsTo_uninit_of_full (a0 + 516#64) (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr)
                          have h4 : ptsToU64 (a0 + 588#64 + 0xffffffffffffffc8#64) .full (BitVec.ofNat 64 pts.length) ⊢ |==> ptsToUninit (a0 + 532#64) 8 := by
                            rw [ha532_eq]; exact ptsToU64_to_uninit _ _
                          have h5 : ptsTo (a0 + 588#64 + 0xffffffffffffffd0#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) ⊢ |==> ptsToUninit (a0 + 540#64) 16 := by
                            rw [ha540_eq]; simpa [leBytes128] using ptsTo_uninit_of_full (a0 + 540#64) (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0))
                          have h6 : ptsToU64 (a0 + 588#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 pts.length) ⊢ |==> ptsToUninit (a0 + 556#64) 8 := by
                            rw [ha556_eq]; exact ptsToU64_to_uninit _ _
                          refine Entails.trans (sepConj_mono h1 (Entails.trans (sepConj_mono h2 (Entails.trans (sepConj_mono h3
                            (Entails.trans (sepConj_mono h4 (Entails.trans (sepConj_mono h5 h6) (bupd_sepConj _ _))) (bupd_sepConj _ _)))
                            (bupd_sepConj _ _))) (bupd_sepConj _ _))) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                          rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
                            show a0 + 508#64 = (a0 + 492#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
                            show a0 + 516#64 = (a0 + 492#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (by decide : 24 + 16 ≤ 2 ^ 64),
                            show a0 + 532#64 = (a0 + 492#64) + BitVec.ofNat 64 40 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (by decide : 40 + 8 ≤ 2 ^ 64),
                            show a0 + 540#64 = (a0 + 492#64) + BitVec.ofNat 64 48 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (by decide : 48 + 16 ≤ 2 ^ 64),
                            show a0 + 556#64 = (a0 + 492#64) + BitVec.ofNat 64 64 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (by decide : 64 + 8 ≤ 2 ^ 64)]
                          exact Entails.rfl
                        ir_sep_rw [hfold_poly, hrecl_0_28, hrecl_36_16, hrecl_492_72]
                        exact VDec.IR.IRReaches.conseq (by sep_perm) hcont
                  -- `blk 43`: store `poly.len = n`, check `n == 1`
                  ir_enter; ir_steps
                  have hadd0_n : 0#64 + BitVec.ofNat 64 pts.length = BitVec.ofNat 64 pts.length := by simp
                  rw [hadd0_n]
                  have heq1 := condHolds_EQ_subPState_u64 pts.length 1 (by omega) (by decide)
                  constructor
                  · -- `pts.length = 1`: done! jump straight to `blk 59`!
                    intro h1
                    rw [heq1] at h1
                    have hn1 : pts.length = 1 := by simp only [decide_eq_true_eq] at h1; exact h1
                    have hfin_eq : rest0 = (polyLagrangeInterpVal pts).coefficients := by
                      have hne_b : pts.isEmpty = false := by cases pts with | nil => simp at hpts_pos | cons _ _ => rfl
                      simp only [polyLagrangeInterpVal, hne_b, Bool.false_eq_true, ↓reduceIte, hn1, Nat.sub_self,
                        lagrangeInterpLoopPure]
                      change rest0 = comp0.drop 1; rw [hcomp0_eq]; rfl
                    ir_sep_rw [hwork_rejoin]
                    have hu12 : (ptsToUninit a0 4 ∗ ptsToUninit (a0 + 4#64) 8) = ptsToUninit a0 12 := by
                      rw [show a0 + 4#64 = a0 + BitVec.ofNat 64 4 from rfl, ← ptsToUninit_add (by decide : 4 + 8 ≤ 2 ^ 64)]
                    ir_sep_rw [hu12, show ptsToU64 (a0 + 588#64 + 0xffffffffffffffb8#64) .full (BitVec.ofNat 64 pts.length) =
                        ptsToU64 (a0 + 516#64) .full (BitVec.ofNat 64 pts.length) by rw [ha516_eq],
                      show ptsToU64 (a0 + 588#64 + 0xffffffffffffffb8#64 + 8#64) .full polyPtr =
                        ptsToU64 (a0 + 524#64) .full polyPtr by rw [ha516_eq, BitVec.add_assoc]; rfl,
                      show ptsToU64 (a0 + 588#64 + 0xffffffffffffffc8#64) .full (BitVec.ofNat 64 pts.length) =
                        ptsToU64 (a0 + 532#64) .full (BitVec.ofNat 64 pts.length) by rw [ha532_eq],
                      show ptsToU64 (a0 + 588#64 + 0xffffffffffffffd8#64) .full prepPtr =
                        ptsToU64 (a0 + 548#64) .full prepPtr by rw [ha548_eq],
                      show ptsToU64 (a0 + 588#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 (pts.length + 1)) =
                        ptsToU64 (a0 + 556#64) .full (BitVec.ofNat 64 (pts.length + 1)) by rw [ha556_eq],
                      show ptsToU64 (pvPtr + (BitVec.ofNat 64 idx) <<< 4) .full ptsPtr =
                        ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr by rw [hshl4],
                      show ptsToU64 (pvPtr + (BitVec.ofNat 64 idx) <<< 4 + 8#64) .full (BitVec.ofNat 64 pts.length) =
                        ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) by rw [hshl4]]
                    exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk59 rest0 hrest0_len hfin_eq)
                  · -- `pts.length ≥ 2`: `blk 44 -> blk 45 -> blk 46` loop (`k = 1 .. pts.length - 1`)
                    intro hne1
                    rw [heq1] at hne1
                    have hn2 : 2 ≤ pts.length := by simp only [decide_eq_false_iff_not] at hne1; omega
                    ir_sep_rw [hwork_rejoin]
                    ir_enter
                    constructor
                    · intro h0; exfalso; simp only [beq_iff_eq] at h0; have := congrArg BitVec.toNat h0; simp at this; omega
                    · intro _
                      -- `blk 45`: compute overlap flag at `a0 + 0`, `n` at `a0 + 4`, `nVec` and `-nVec`
                      ir_enter; ir_steps
                      rw [BitVec.zero_add, show BitVec.zeroExtend 64 1#32 = 1#64 by decide,
                        show BitVec.zeroExtend 64 16#32 = 16#64 by decide]
                      -- Let's simplify the computed `blk 45` values!
                      set rem16 := if pts.length % 16 = 0 then 16 else pts.length % 16
                      have hrem16_le : rem16 ≤ pts.length := by dsimp [rem16]; split <;> omega
                      set nVec := pts.length - rem16
                      have hsub_n : BitVec.ofNat 64 pts.length - 1#64 = BitVec.ofNat 64 (pts.length - 1) := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
                      have hcsel_n :
                          (if ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pts.length - 1#64) (BitVec.ofNat 64 pts.length)) = true
                           then BitVec.ofNat 64 pts.length - 1#64 else BitVec.ofNat 64 pts.length) =
                          BitVec.ofNat 64 (pts.length - 1) := by
                        rw [hsub_n, condHolds_CC_subPState_u64 (pts.length - 1) pts.length (by omega) (by omega)]
                        simp [show pts.length - 1 < pts.length by omega]
                      have hcsel_p1 : BitVec.ofNat 64 (pts.length - 1) + 1#64 = BitVec.ofNat 64 pts.length := by
                        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
                          show pts.length - 1 + 1 = pts.length by omega]
                      have hand15_n : BitVec.ofNat 64 pts.length &&& 15#64 = BitVec.ofNat 64 (pts.length % 16) :=
                        and15_ofNat64 (by omega)
                      have hrem16_eq :
                          (if ConditionHolds .EQ (AtomSep.logicalPState (BitVec.ofNat 64 pts.length &&& 15#64)) = true
                           then 16#64 else BitVec.ofNat 64 pts.length &&& 15#64) = BitVec.ofNat 64 rem16 := by
                        rw [hand15_n, AtomSep.conditionHolds_EQ_logicalPState]
                        by_cases hm : pts.length % 16 = 0
                        · simp [rem16, hm]
                        · have hne0 : BitVec.ofNat 64 (pts.length % 16) ≠ 0#64 := fun he => by
                            have := congrArg BitVec.toNat he; simp at this; omega
                          simp [rem16, hm, hne0]
                      have hnVec_eq : BitVec.ofNat 64 pts.length - BitVec.ofNat 64 rem16 = BitVec.ofNat 64 nVec := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
                      have hneg_nVec_eq :
                          ~~~BitVec.ofNat 64 (pts.length - 1) + BitVec.ofNat 64 rem16 =
                          0#64 - BitVec.ofNat 64 nVec := by
                        have hnot : ~~~BitVec.ofNat 64 (pts.length - 1) = 0#64 - BitVec.ofNat 64 pts.length := by
                          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_not]; omega
                        rw [hnot]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
                      rw [hcsel_n, hcsel_p1, hrem16_eq, hnVec_eq, hneg_nVec_eq]
                      -- Capture the opaque overlap flag `ovFlag : BitVec 32` stored at `a0 + 0`!
                      generalize hov : (if ConditionHolds .CS _ = true then 0#32 else 0#32 + 1#32) = ovFlag
                      -- Main interpolation accumulation loop (`blk 46 .. blk 54`) for `k = 1 .. pts.length - 1`
                      suffices hacc : ∀ (remK k : Nat) (acc : List GF16),
                          k + remK = pts.length → 1 ≤ remK → 1 ≤ k → acc.length = pts.length →
                          lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts k remK acc = (polyLagrangeInterpVal pts).coefficients →
                          IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 46
                            [.i64 workPtr, .i64 (BitVec.ofNat 64 pts.length), .i64 (BitVec.ofNat 64 k),
                              .i64 (0#64 - BitVec.ofNat 64 nVec), .i64 polyPtr, .i64 (BitVec.ofNat 64 nVec),
                              .i64 (BitVec.ofNat 64 pts.length), .i64 (workPtr + 2#64), .i64 (BitVec.ofNat 64 pts.length),
                              .i64 (a0 + BitVec.ofNat 64 (84 + idx * 24)), .i64 (BitVec.ofNat 64 x), .i64 selfPtr]
                            (ptsToU32 a0 .full ovFlag ∗
                              ptsToU64 (a0 + 4#64) .full (BitVec.ofNat 64 pts.length) ∗
                              ptsToU64 (a0 + 12#64) .full ptsPtr ∗
                              ptsToU64 (a0 + 20#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                              ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
                              ptsToU64 (a0 + 36#64) .full prepPtr ∗
                              ptsToU64 (a0 + 44#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
                              ptsToU64 (a0 + 68#64) .full pvPtr ∗
                              ptsToU64 (a0 + 76#64) .full 16#64 ∗
                              ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr ∗
                              ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
                              OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (84 + idx * 24)) none ∗
                              ptsToUninit (a0 + 492#64) 24 ∗
                              ptsToU64 (a0 + 516#64) .full (BitVec.ofNat 64 pts.length) ∗
                              ptsToU64 (a0 + 524#64) .full polyPtr ∗
                              ptsToU64 (a0 + 532#64) .full (BitVec.ofNat 64 pts.length) ∗
                              ptsToU64 (a0 + 540#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                              ptsToU64 (a0 + 548#64) .full prepPtr ∗
                              ptsToU64 (a0 + 556#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                              ptsTo polyPtr .full (gf16ListLeBytes acc) ∗ A.Block polyPtr (2 * pts.length) ∗
                              ptsToUninit workPtr (2 * (pts.length + 1)) ∗ A.Block workPtr (2 * (pts.length + 1)) ∗
                              ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
                              A.Block prepPtr (2 * (pts.length + 1)) ∗
                              ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
                              A.Heap (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) ∗
                              cpuInv ∗ R) by
                        have hinit_eq : lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts 1 (pts.length - 1) rest0 =
                            (polyLagrangeInterpVal pts).coefficients := by
                          have hne_b : pts.isEmpty = false := by cases pts with | nil => simp at hpts_pos | cons _ _ => rfl
                          simp only [polyLagrangeInterpVal, hne_b, Bool.false_eq_true, ↓reduceIte]
                          change lagrangeInterpLoopPure _ _ _ _ rest0 = lagrangeInterpLoopPure _ _ _ _ (comp0.drop 1)
                          rw [hcomp0_eq]; rfl
                        have h0 := hacc (pts.length - 1) 1 rest0 (by omega) (by omega) (by omega) hrest0_len hinit_eq
                        ir_sep_rw [show ptsToU64 (a0 + 588#64 + 0xffffffffffffffb8#64) .full (BitVec.ofNat 64 pts.length) =
                            ptsToU64 (a0 + 516#64) .full (BitVec.ofNat 64 pts.length) by rw [ha516_eq],
                          show ptsToU64 (a0 + 588#64 + 0xffffffffffffffb8#64 + 8#64) .full polyPtr =
                            ptsToU64 (a0 + 524#64) .full polyPtr by rw [ha516_eq, BitVec.add_assoc]; rfl,
                          show ptsToU64 (a0 + 588#64 + 0xffffffffffffffc8#64) .full (BitVec.ofNat 64 pts.length) =
                            ptsToU64 (a0 + 532#64) .full (BitVec.ofNat 64 pts.length) by rw [ha532_eq],
                          show ptsToU64 (a0 + 588#64 + 0xffffffffffffffd8#64) .full prepPtr =
                            ptsToU64 (a0 + 548#64) .full prepPtr by rw [ha548_eq],
                          show ptsToU64 (a0 + 588#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 (pts.length + 1)) =
                            ptsToU64 (a0 + 556#64) .full (BitVec.ofNat 64 (pts.length + 1)) by rw [ha556_eq],
                          show ptsToU64 (pvPtr + (BitVec.ofNat 64 idx) <<< 4) .full ptsPtr =
                            ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr by rw [hshl4],
                          show ptsToU64 (pvPtr + (BitVec.ofNat 64 idx) <<< 4 + 8#64) .full (BitVec.ofNat 64 pts.length) =
                            ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) by rw [hshl4]]
                        exact VDec.IR.IRReaches.conseq (by sep_perm) h0
                      intro remK
                      induction remK with
                      | zero => intro _ _ _ h1; omega
                      | succ remK ihK =>
                        intro k acc hsumK _ hk1 hacc_len hloop_eq
                        ir_enter; ir_steps
                        ir_sep_rw [hwork_u_eq]
                        ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients))) with _mcK
                        swap
                        · rw [hprep_bytes_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (pts.length + 1) < 2 ^ 64)]
                          exact ⟨rfl, hwork_bnd, hprep_bnd⟩
                        ir_steps
                        ir_call (abiCallSpec 5 0 (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN cpuInv))
                        swap
                        · exact ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩
                        set compK := (polyLagrangeCompVal (polyLagrangePrepVal pts) pts k).coefficients
                        have hcompK_len : compK.length = pts.length + 1 := by
                          rw [polyLagrangeCompVal_length, polyLagrangePrepVal_length]
                        rcases hcompK_eq : compK with _ | ⟨wk0, workRest⟩
                        · rw [hcompK_eq] at hcompK_len; simp at hcompK_len
                        · have hwr_len : workRest.length = pts.length := by
                            rw [hcompK_eq, List.length_cons] at hcompK_len; omega
                          ir_sep_rw [ptsTo_gf16_head_tail workPtr wk0 workRest (by omega)]
                          ir_steps
                          -- Shared continuation at `blk 54` after `acc` is XORed with `workRest`!
                          have hblk54 : IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab post 54
                              [.i64 (BitVec.ofNat 64 (k + 1)), .i64 (BitVec.ofNat 64 pts.length),
                                .i64 workPtr, .i64 (0#64 - BitVec.ofNat 64 nVec), .i64 polyPtr,
                                .i64 (a0 + BitVec.ofNat 64 (84 + idx * 24)), .i64 (BitVec.ofNat 64 nVec),
                                .i64 (BitVec.ofNat 64 pts.length), .i64 (workPtr + 2#64), .i64 (BitVec.ofNat 64 pts.length),
                                .i64 (BitVec.ofNat 64 x), .i64 selfPtr]
                              (ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add acc workRest)) ∗
                                ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗
                                ptsToU16 workPtr .full wk0.value ∗
                                ptsToU32 a0 .full ovFlag ∗ ptsToU64 (a0 + 4#64) .full (BitVec.ofNat 64 pts.length) ∗
                                ptsToU64 (a0 + 12#64) .full ptsPtr ∗ ptsToU64 (a0 + 20#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                                ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
                                ptsToU64 (a0 + 36#64) .full prepPtr ∗ ptsToU64 (a0 + 44#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
                                ptsToU64 (a0 + 68#64) .full pvPtr ∗ ptsToU64 (a0 + 76#64) .full 16#64 ∗
                                ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr ∗
                                ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
                                OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (84 + idx * 24)) none ∗
                                ptsToUninit (a0 + 492#64) 24 ∗
                                ptsToU64 (a0 + 516#64) .full (BitVec.ofNat 64 pts.length) ∗
                                ptsToU64 (a0 + 524#64) .full polyPtr ∗
                                ptsToU64 (a0 + 532#64) .full (BitVec.ofNat 64 pts.length) ∗
                                ptsToU64 (a0 + 540#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                                ptsToU64 (a0 + 548#64) .full prepPtr ∗
                                ptsToU64 (a0 + 556#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
                                A.Block polyPtr (2 * pts.length) ∗ A.Block workPtr (2 * (pts.length + 1)) ∗
                                ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
                                A.Block prepPtr (2 * (pts.length + 1)) ∗ ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
                                A.Heap (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) ∗
                                cpuInv ∗ R) := by
                            have hw_rej : (ptsToU16 workPtr .full wk0.value ∗ ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest)) ⊢
                                |==> ptsToUninit workPtr (2 * (pts.length + 1)) := by
                              rw [← ptsTo_gf16_head_tail workPtr wk0 workRest (by omega)]
                              have hl : (gf16ListLeBytes (wk0 :: workRest)).length = 2 * (pts.length + 1) := by
                                rw [gf16ListLeBytes_length, List.length_cons, hwr_len]; omega
                              rw [← hl]; exact ptsTo_uninit_of_full workPtr (gf16ListLeBytes (wk0 :: workRest))
                            ir_sep_rw [hw_rej]
                            ir_enter
                            have hstep_eq : lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts (k + 1) remK
                                (List.zipWith GF16.add acc workRest) = (polyLagrangeInterpVal pts).coefficients := by
                              rw [← hloop_eq]; simp only [lagrangeInterpLoopPure]
                              change _ = lagrangeInterpLoopPure _ _ _ _ (List.zipWith GF16.add acc (compK.drop 1))
                              rw [hcompK_eq]; rfl
                            have hne_k := condHolds_NE_subPState_u64 (k + 1) pts.length (by omega) (by omega)
                            constructor
                            · intro hne
                              rw [hne_k] at hne
                              have hrem_pos : 1 ≤ remK := by simp only [decide_eq_true_eq] at hne; omega
                              exact VDec.IR.IRReaches.conseq (by sep_perm)
                                (ihK (k + 1) (List.zipWith GF16.add acc workRest) (by omega) hrem_pos (by omega)
                                  (by simp [hacc_len, hwr_len]) hstep_eq)
                            · intro heq
                              rw [hne_k] at heq
                              have hrem0 : remK = 0 := by simp only [decide_eq_false_iff_not] at heq; omega
                              subst hrem0
                              simp only [lagrangeInterpLoopPure] at hstep_eq
                              ir_enter
                              have hrecl_12 : (ptsToU32 a0 .full ovFlag ∗ ptsToU64 (a0 + 4#64) .full (BitVec.ofNat 64 pts.length)) ⊢
                                  |==> ptsToUninit a0 12 := by
                                refine Entails.trans (sepConj_mono (ptsToU32_to_uninit _ _) (ptsToU64_to_uninit _ _))
                                  (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                                rw [show a0 + 4#64 = a0 + BitVec.ofNat 64 4 from rfl, ← ptsToUninit_add (by decide : 4 + 8 ≤ 2 ^ 64)]
                                exact Entails.rfl
                              ir_sep_rw [hrecl_12]
                              exact VDec.IR.IRReaches.conseq (by sep_perm)
                                (hblk59 (List.zipWith GF16.add acc workRest) (by simp [hacc_len, hwr_len]) hstep_eq)
                          -- Now branch in `blk 46`: SIMD (`blk 48 -> 49 -> 50 -> 51`) vs Scalar (`blk 47 -> 51`)!
                          have hcs17 := condHolds_CS_subPState_u64 pts.length 17 (by omega) (by decide)
                          constructor
                          · -- SIMD branch (`bit 0 == 0` => `pts.length ≥ 17`, so `16 ≤ nVec < pts.length`!)
                            intro hbit0
                            have hge17 : 17 ≤ pts.length := by
                              by_contra hlt17
                              rw [hcs17, show decide (17 ≤ pts.length) = false by simp; omega] at hbit0
                              simp at hbit0
                            have hnVec_ge16 : 16 ≤ nVec := by dsimp [nVec, rem16]; split <;> omega
                            have hnVec_lt : nVec < pts.length := by dsimp [nVec, rem16]; split <;> omega
                            have hnVec_div : nVec % 16 = 0 := by dsimp [nVec, rem16]; split <;> omega
                            refine VDec.IR.IRReaches.conseq (by sep_perm)
                              (ir_simd_xor_from_48 A dqDec prepSN compSN evalSN cpuInv ab post polyPtr workPtr
                                acc workRest nVec _ _ _ _ _ _ _ _ (by omega) hnVec_ge16 (by omega) hnVec_div (by omega) ?_)
                            ir_enter
                            rw [← hacc_len]
                            exact VDec.IR.IRReaches.conseq (by sep_perm)
                              (ir_scalar_xor_from_51 A dqDec prepSN compSN evalSN cpuInv ab post polyPtr workPtr
                                acc workRest nVec k _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
                                (by rw [hacc_len]; exact VDec.IR.IRReaches.conseq (by sep_perm) hblk54))
                          · -- Scalar-only branch (`blk 47 -> blk 51` starting at `j0 = 0`)
                            intro _
                            ir_enter
                            rw [← hacc_len]
                            have h0_acc : List.zipWith GF16.add (acc.take 0) (workRest.take 0) ++ acc.drop 0 = acc := by simp
                            exact VDec.IR.IRReaches.conseq (by rw [h0_acc]; sep_perm)
                              (ir_scalar_xor_from_51 A dqDec prepSN compSN evalSN cpuInv ab post polyPtr workPtr
                                acc workRest 0 k _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
                                (by rw [hacc_len]; exact VDec.IR.IRReaches.conseq (by sep_perm) hblk54))

/-! ## 6. Main Loop (`blk 26 .. 25`) & Top-Level VDec Core Theorem -/

/-- Main decoding loop (`blk 26 .. 25 -> blk 69 -> blk 72 .. 102 -> blk 14 -> 15`). -/
private theorem ir_main_loop_from_26 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN : Nat) (cpuInv : SepProp)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (selfPtr sretPtr pvPtr outPtr : BitVec 64) (dec : PolyDecoder) (bps : List (BitVec 64))
    (pointsVecs : List (List Pt)) (outFin : List (BitVec 8))
    (interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep : Nat)
    (pa sa : Nat) (R : SepProp)
    (h16 : dec.pts.length = 16) (hbps16 : bps.length = 16) (hwf : PolyDecoderWf dec)
    (hreq : 2 * dec.ptsNeeded ≤ A.maxReq)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (ha0_bnd : (ab 0).toNat + 588 ≤ 2 ^ 64)
    (hpv_ne : pvPtr ≠ 0#64) (hpv_bnd : pvPtr.toNat + 256 ≤ 2 ^ 64)
    (hout_ne : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + 2 * dec.ptsNeeded ≤ 2 ^ 64)
    (hpv_eq : pointsVecs = expectedPointsVecs dec 0 16)
    (hge_all : ∀ k < 16, dec.necessaryPoints k ≤ (dec.pts.getD k SortedSetPt.new).vec.length)
    (hmax_nec : ∀ k < 16, 2 * (dec.necessaryPoints k + 1) ≤ A.maxReq)
    (hinterp_p : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      A.allocPhys (2 * dec.necessaryPoints k) + A.allocPhys (2 * (dec.necessaryPoints k + 1)) +
        A.allocPhys (2 * (dec.necessaryPoints k + 1)) ≤ interpPhysStep)
    (hinterp_s : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      A.allocSlots (2 * dec.necessaryPoints k) + A.allocSlots (2 * (dec.necessaryPoints k + 1)) +
        A.allocSlots (2 * (dec.necessaryPoints k + 1)) ≤ interpSlotsStep)
    (heval_need_p : ∀ k < 16,
      polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys (dec.necessaryPoints k) ≤ evalPhysPeak + evalPhysStep)
    (heval_cost_p : ∀ k < 16,
      polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund (dec.necessaryPoints k) ≤ evalPhysStep)
    (heval_cost_s : ∀ k < 16,
      polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots (dec.necessaryPoints k) ≤ evalSlotsStep)
    (hpn1 : 1 ≤ dec.ptsNeeded) (hmax8 : 8 ≤ A.maxReq)
    (hpa_init : 16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded ≤ pa)
    (hsa_init : interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded ≤ sa)
    (hloop_ok : ∃ pFin, dec.decodedMessageLoop pointsVecs 0 dec.ptsNeeded (List.replicate 16 none) [] = .ok (pFin, outFin))
    (hret : ∀ paFin saFin,
      pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤ paFin →
      sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤ saFin →
      (SpqrOptByteVecOwn A.Block sretPtr .full (some outFin) ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
        A.Heap paFin saFin ∗ cpuInv ∗ R) ⊢ post []) :
    let refs16 : List (BitVec 64 × Nat) := (List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)
    IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
      (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 26
      [.i64 0#64, .i64 24#64, .i64 selfPtr, .i64 0#64, .i64 (BitVec.ofNat 64 dec.ptsNeeded)]
      (ptsToUninit (ab 0) 28 ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToUninit (ab 0 + 36#64) 16 ∗
        ptsToU64 (ab 0 + 52#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 60#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 68#64) .full pvPtr ∗
        ptsToU64 (ab 0 + 76#64) .full 16#64 ∗
        OptPolySliceOwn A.Block (ab 0 + 84#64) (List.replicate 16 none) ∗
        ptsToU64 (ab 0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
        ptsToU64 (ab 0 + 476#64) .full outPtr ∗
        ptsToU64 (ab 0 + 484#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 492#64) 96 ∗
        ptsToUninit sretPtr 24 ∗
        PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
        ptsToUninit outPtr (2 * dec.ptsNeeded) ∗ A.Block outPtr (2 * dec.ptsNeeded) ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
        A.Heap pa sa ∗ cpuInv ∗ R) := by
  let a0 := ab 0
  let refs16 : List (BitVec 64 × Nat) := (List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)
  have hmax := A.maxReq_le
  have hpn_lt63 : 2 * dec.ptsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
  have ha468_eq : a0 + 588#64 + 0xffffffffffffff88#64 = a0 + 468#64 := by rw [BitVec.add_assoc]; rfl
  have ha476_eq : a0 + 588#64 + 0xffffffffffffff90#64 = a0 + 476#64 := by rw [BitVec.add_assoc]; rfl
  have ha484_eq : a0 + 588#64 + 0xffffffffffffff98#64 = a0 + 484#64 := by rw [BitVec.add_assoc]; rfl
  suffices hloop : ∀ (rem x : Nat) (polys : List (Option Poly)) (out : List (BitVec 8)) (paC saC : Nat),
      x + rem = dec.ptsNeeded → 1 ≤ rem →
      polys.length = 16 → out.length = 2 * x →
      (∀ k < 16, ∀ p : Poly, polys.getD k none = some p → p.coefficients.length = dec.necessaryPoints k) →
      (polys.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem ≤ paC →
      (polys.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem ≤ saC →
      pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤
        paC - ((polys.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem) →
      sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤
        saC - ((polys.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem) →
      (∃ pFin, dec.decodedMessageLoop pointsVecs x rem polys out = .ok (pFin, outFin)) →
      IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
        (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 26
        [.i64 (BitVec.ofNat 64 x), .i64 24#64, .i64 selfPtr,
          .i64 (BitVec.ofNat 64 (2 * x)), .i64 (BitVec.ofNat 64 dec.ptsNeeded)]
        (ptsToUninit a0 28 ∗
          ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (a0 + 36#64) 16 ∗
          ptsToU64 (a0 + 52#64) .full sretPtr ∗
          ptsToU64 (a0 + 60#64) .full 16#64 ∗
          ptsToU64 (a0 + 68#64) .full pvPtr ∗
          ptsToU64 (a0 + 76#64) .full 16#64 ∗
          OptPolySliceOwn A.Block (a0 + 84#64) polys ∗
          ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
          ptsToU64 (a0 + 476#64) .full outPtr ∗
          ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * x)) ∗
          ptsToUninit (a0 + 492#64) 96 ∗
          ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
          ptsTo outPtr .full out ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
          A.Block outPtr (2 * dec.ptsNeeded) ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
          A.Heap paC saC ∗ cpuInv ∗ R) by
    have h0 := hloop dec.ptsNeeded 0 (List.replicate 16 none) [] pa sa (by omega) hpn1 (by simp) rfl
      (fun k _ p hp => by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hp; split at hp <;> simp at hp)
      (by simpa using hpa_init) (by simpa [Nat.mul_comm] using hsa_init)
      (by simp) (by simp [Nat.mul_comm]) hloop_ok
    simpa [a0, refs16, ptsTo_nil, emp_sepConj] using h0
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem ih =>
    intro x polys out paC saC hsum _ hpl16 hout_len hpl_inv hpaC hsaC hpa_lb hsa_lb hok
    set idx := x % 16
    have hidx16 : idx < 16 := Nat.mod_lt x (by decide)
    have hnec_b := nec_bounds_of_idx_lt (dec := dec) (idx := x) (by omega) (by dsimp [MAX_MALLOC_REQ] at hmax ⊢; omega)
    have hnec1 : 1 ≤ dec.necessaryPoints idx := hnec_b.1
    -- Shared continuation from `blk 66` pushing `(hiByte, loByte)` of `val16` into `out` and continuing/exiting
    have hblk66 : ∀ (polys' : List (Option Poly)) (val16 : BitVec 16) (hiW loW : BitVec 64) (pa1 sa1 : Nat),
        hiW.truncate 8 = (BitVec.zeroExtend 32 val16 >>> 8).truncate 8 →
        loW.truncate 8 = (BitVec.zeroExtend 32 val16).truncate 8 →
        polys'.length = 16 →
        (∀ k < 16, ∀ p : Poly, polys'.getD k none = some p → p.coefficients.length = dec.necessaryPoints k) →
        (polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem ≤ pa1 →
        (polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem ≤ sa1 →
        pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤
          pa1 - ((polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem) →
        sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤
          sa1 - ((polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem) →
        (∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys' (out ++ u16ToBeBytes val16) = .ok (pFin, outFin)) →
        IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
          (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 66
          [.i64 (BitVec.ofNat 64 (2 * x)), .i64 hiW,
            .i64 (BitVec.ofNat 64 x), .i64 (BitVec.ofNat 64 dec.ptsNeeded), .i64 loW,
            .i64 24#64, .i64 selfPtr]
          (ptsToUninit a0 28 ∗
            ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit (a0 + 36#64) 16 ∗
            ptsToU64 (a0 + 52#64) .full sretPtr ∗
            ptsToU64 (a0 + 60#64) .full 16#64 ∗
            ptsToU64 (a0 + 68#64) .full pvPtr ∗
            ptsToU64 (a0 + 76#64) .full 16#64 ∗
            OptPolySliceOwn A.Block (a0 + 84#64) polys' ∗
            ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToU64 (a0 + 476#64) .full outPtr ∗
            ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * x)) ∗
            ptsToUninit (a0 + 492#64) 96 ∗
            ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
            ptsTo outPtr .full out ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
            A.Block outPtr (2 * dec.ptsNeeded) ∗
            SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
            A.Heap pa1 sa1 ∗ cpuInv ∗ R) := by
      intro polys' val16 hiW loW pa1 sa1 hhi_b hlo_b hpl16' hpl_inv' hpa1 hsa1 hpa_lb1 hsa_lb1 hok'
      have hout_sp : ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) =
          (ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) 1 ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x + 1)) 1 ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (2 * (x + 1))) (2 * dec.ptsNeeded - 2 * (x + 1))) := by
        rw [show 2 * dec.ptsNeeded - 2 * x = 1 + (1 + (2 * dec.ptsNeeded - 2 * (x + 1))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          bv_add_ofNat_add, bv_add_ofNat_add, show 2 * x + 1 + 1 = 2 * (x + 1) by omega]
      ir_sep_rw [hout_sp]
      ir_sep_rw [show ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) =
          ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) by rw [ha468_eq],
        show ptsToU64 (a0 + 476#64) .full outPtr = ptsToU64 (a0 + 588#64 + 0xffffffffffffff90#64) .full outPtr by rw [ha476_eq],
        show ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * x)) =
          ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full (BitVec.ofNat 64 (2 * x)) by rw [ha484_eq]]
      ir_enter; ir_steps
      have hne_out1 := condHolds_NE_subPState_u64 (2 * x + 1) (2 * dec.ptsNeeded) (by omega) (by omega)
      rw [show BitVec.ofNat 64 (2 * x) + 1#64 = BitVec.ofNat 64 (2 * x + 1) by rw [BitVec.ofNat_add]]
      constructor
      · intro _
        -- `blk 25`: store `loByte`, increment `out.len` to `2 * (x + 1)`, check `x + 1 == ptsNeeded`
        ir_enter; ir_steps
        have hout_app :
            (ptsTo outPtr .full out ∗
              ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x)) .full ((BitVec.zeroExtend 32 val16 >>> 8).truncate 8) ∗
              ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x + 1)) .full ((BitVec.zeroExtend 32 val16).truncate 8)) =
            ptsTo outPtr .full (out ++ u16ToBeBytes val16) := by
          rw [u16_be_bytes_eq val16, ptsTo_append (by simp [hout_len]; omega), hout_len]
          have h2 : ptsTo (outPtr + BitVec.ofNat 64 (2 * x)) .full
              [(BitVec.zeroExtend 32 val16 >>> 8).truncate 8, (BitVec.zeroExtend 32 val16).truncate 8] =
              (ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x)) .full ((BitVec.zeroExtend 32 val16 >>> 8).truncate 8) ∗
                ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x + 1)) .full ((BitVec.zeroExtend 32 val16).truncate 8)) := by
            change ptsTo (outPtr + BitVec.ofNat 64 (2 * x)) .full
              ([(BitVec.zeroExtend 32 val16 >>> 8).truncate 8] ++ [(BitVec.zeroExtend 32 val16).truncate 8]) = _
            rw [ptsTo_append (by simp), show ([(BitVec.zeroExtend 32 val16 >>> 8).truncate 8]).length = 1 from rfl,
              bv_add_ofNat_add]; rfl
          rw [h2]
        have h2x2 : BitVec.ofNat 64 (2 * x) + 2#64 = BitVec.ofNat 64 (2 * (x + 1)) := by
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hx1 : BitVec.ofNat 64 x + 1#64 = BitVec.ofNat 64 (x + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        have heq_done := condHolds_EQ_subPState_u64 (x + 1) dec.ptsNeeded (by omega) (by omega)
        constructor
        · -- `x + 1 = dec.ptsNeeded`: EXIT at `blk 69 -> blk 70/72 -> ... -> 102 -> 14 -> 15`!
          intro hdone
          rw [hx1, heq_done] at hdone
          have hrem0 : rem = 0 := by simp only [decide_eq_true_eq] at hdone; omega
          subst hrem0
          rw [h2x2]
          ir_sep_rw [show ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x)) .full (BitVec.truncate 8 hiW) =
              ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x)) .full ((BitVec.zeroExtend 32 val16 >>> 8).truncate 8) by rw [hhi_b],
            show ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x + 1)) .full (BitVec.truncate 8 loW) =
              ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x + 1)) .full ((BitVec.zeroExtend 32 val16).truncate 8) by rw [hlo_b],
            hout_app]
          obtain ⟨pFin, hok_fin⟩ := hok'
          simp only [PolyDecoder.decodedMessageLoop, Except.ok.injEq, Prod.mk.injEq] at hok_fin
          rcases hok_fin with ⟨_, hout_fin_eq⟩
          -- Convert `OptPolySliceOwn polys'` to `OptPolySlotReady` (`polys'[0]`) + `OptPolySliceReady 15`!
          have hpolys_ready : OptPolySliceOwn A.Block (a0 + 84#64) polys' ⊢
              |==> (OptPolySlotReady A.Block (a0 + 84#64) ∗ OptPolySliceReady A.Block (a0 + 108#64) 15) := by
            have h := optPolySliceOwn_to_ready_gen A.Block polys' (a0 + 84#64)
            rw [hpl16'] at h; simpa [OptPolySliceReady, show a0 + 84#64 + 24#64 = a0 + 108#64 by rw [BitVec.add_assoc]; rfl] using h
          ir_sep_rw [hpolys_ready]
          -- Step `blk 69` (write `out` to `sretPtr`, drop `polys'[0]`!)
          ir_enter
          have hout_pair : (ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
              ptsToU64 (a0 + 588#64 + 0xffffffffffffff90#64) .full outPtr) =
              ptsTo (a0 + 468#64) .full (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) := by
            rw [ha468_eq, ha476_eq, ← ptsTo_u64_pair_to_ptsTo16, show a0 + 468#64 + 8#64 = a0 + 476#64 by rw [BitVec.add_assoc]; rfl]
          have hsret_sp : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
            rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide), show sretPtr + BitVec.ofNat 64 16 = sretPtr + 16#64 from rfl]
          ir_sep_rw [hout_pair, hsret_sp]
          unfold OptPolySlotReady
          ir_exists cap0W; ir_exists cap0; ir_exists buf0Ptr
          ir_pure_left ⟨h24_0, hcase0⟩
          ir_steps
          have hsret_w128 : ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) 0)) =
              (ptsToU64 sretPtr .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗ ptsToU64 (sretPtr + 8#64) .full outPtr) := by
            rw [word128_of_pair64, ptsTo_u64_pair_to_ptsTo16]
          -- Fold `SpqrOptByteVecOwn ... (some outFin)` and reclaim `a0` scratch!
          have hout_len_fin : outFin.length = 2 * dec.ptsNeeded := by
            rw [← hout_fin_eq]; simp [hout_len, u16ToBeBytes]; omega
          have hfold_out :
              (ptsToU64 sretPtr .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
                ptsToU64 (sretPtr + 8#64) .full outPtr ∗
                ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ∗
                ptsTo outPtr .full (out ++ u16ToBeBytes val16) ∗
                ptsToUninit (outPtr + BitVec.ofNat 64 (2 * (x + 1))) (2 * dec.ptsNeeded - 2 * (x + 1)) ∗
                A.Block outPtr (2 * dec.ptsNeeded)) ⊢
              SpqrOptByteVecOwn A.Block sretPtr .full (some outFin) := by
            unfold SpqrOptByteVecOwn SpqrByteVecOwn
            rw [hout_fin_eq, show 2 * (x + 1) = 2 * dec.ptsNeeded by omega, Nat.sub_self, ptsToUninit_zero]
            refine Entails.trans ?_ (sepExists_intro _ (2 * dec.ptsNeeded))
            refine Entails.trans ?_ (sepExists_intro _ outPtr)
            refine pure_sepConj_intro_left ⟨hsret_bnd, by omega, by omega, hout_ne, hout_bnd⟩ ?_
            have hne0 : 2 * dec.ptsNeeded ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, hout_len_fin, Nat.sub_self, ptsToUninit_zero]
            sep_perm
          have ha0_60 : (ptsToUninit a0 28 ∗ ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToUninit (a0 + 36#64) 16 ∗ ptsToU64 (a0 + 52#64) .full sretPtr) ⊢ |==> ptsToUninit a0 60 := by
            refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
              (Entails.trans (sepConj_mono_right _ (ptsToU64_to_uninit _ _)) (bupd_frame_l _ _))) (bupd_sepConj _ _)))
              (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
            rw [← sepConj_assoc, ← sepConj_assoc,
              show a0 + 28#64 = a0 + BitVec.ofNat 64 28 from rfl, ← ptsToUninit_add (by decide : 28 + 8 ≤ 2 ^ 64),
              show a0 + 36#64 = a0 + BitVec.ofNat 64 36 from rfl, ← ptsToUninit_add (by decide : 36 + 16 ≤ 2 ^ 64),
              show a0 + 52#64 = a0 + BitVec.ofNat 64 52 from rfl, ← ptsToUninit_add (by decide : 52 + 8 ≤ 2 ^ 64)]
            exact Entails.rfl
          have ha468_120 : (ptsTo (a0 + 468#64) .full (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) ∗
              ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ∗
              ptsToUninit (a0 + 492#64) 96) ⊢ |==> ptsToUninit (a0 + 468#64) 120 := by
            have h1 : ptsTo (a0 + 468#64) .full (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) ⊢
                |==> ptsToUninit (a0 + 468#64) 16 := by
              simpa [leBytes64] using ptsTo_uninit_of_full (a0 + 468#64)
                (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr)
            have h2 : ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ⊢
                |==> ptsToUninit (a0 + 484#64) 8 := by
              rw [ha484_eq]; exact ptsToU64_to_uninit _ _
            refine Entails.trans (sepConj_mono h1 (Entails.trans (sepConj_mono_left _ h2) (bupd_frame_r _ _)))
              (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
            rw [← sepConj_assoc,
              show a0 + 484#64 = (a0 + 468#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
              ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
              show a0 + 492#64 = (a0 + 468#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl,
              ← ptsToUninit_add (by decide : 24 + 96 ≤ 2 ^ 64)]
            exact Entails.rfl
          have hpv_u : PtRefSliceOwn pvPtr refs16 ⊢ |==> ptsToUninit pvPtr 256 := by
            simpa [refs16] using ptRefSliceOwn_to_uninit pvPtr refs16 (by simp [refs16])
          have hfin72 : IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
              (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 72 []
              (ptsToUninit a0 60 ∗ ptsToU64 (a0 + 60#64) .full 16#64 ∗ ptsToU64 (a0 + 68#64) .full pvPtr ∗
                ptsToUninit (a0 + 76#64) 32 ∗ OptPolySliceReady A.Block (a0 + 108#64) 15 ∗
                ptsToUninit (a0 + 468#64) 120 ∗ ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗ A.Heap pa1 sa1 ∗
                (SpqrOptByteVecOwn A.Block sretPtr .full (some outFin) ∗
                  SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ cpuInv ∗ R)) :=
            ir_exit_from_72 A dqDec prepSN compSN evalSN cpuInv ab post pvPtr pa1 sa1 _ hpv_ne
              (Entails.trans (by sep_perm) (hret pa1 sa1 (by omega) (by omega)))
          constructor
          · intro hlt0
            rw [AtomSep.conditionHolds_LT_subPState] at hlt0
            ir_sep_rw [hsret_w128, hfold_out, ha0_60, ha468_120, hpv_u]
            rcases hcase0 with ⟨hc0, _⟩ | ⟨_, _, hcapW0, hslt_f0, _⟩
            · subst hc0; simp only [↓reduceIte]
              have h32 : (ptsToU64 (a0 + 76#64) .full 16#64 ∗ ptsToU64 (a0 + 84#64) .full cap0W ∗
                  ptsToUninit (a0 + 84#64 + 8#64) 16) ⊢ |==> ptsToUninit (a0 + 76#64) 32 := by
                refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                  (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)))
                  (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                rw [← sepConj_assoc,
                  show a0 + 84#64 = (a0 + 76#64) + BitVec.ofNat 64 8 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
                  show a0 + 76#64 + BitVec.ofNat 64 8 + 8#64 = (a0 + 76#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)]
                exact Entails.rfl
              ir_sep_rw [h32]
              exact VDec.IR.IRReaches.conseq (by sep_perm) hfin72
            · rw [hslt_f0] at hlt0; exact Bool.noConfusion hlt0
          · intro hlt0
            rw [AtomSep.conditionHolds_LT_subPState] at hlt0
            ir_sep_rw [hsret_w128, hfold_out, ha0_60, ha468_120, hpv_u]
            rcases hcase0 with ⟨_, hslt_t0⟩ | ⟨hc0_pos, h2c0, hcapW0, _, hbuf0_ne⟩
            · rw [hslt_t0] at hlt0; exact Bool.noConfusion hlt0
            · have hc0_ne : cap0 ≠ 0 := by omega
              simp only [hc0_ne, ↓reduceIte]
              ir_enter
              ir_sep_rw [show ptsToU64 (a0 + 84#64 + 8#64) .full buf0Ptr = ptsToU64 (a0 + 92#64) .full buf0Ptr by rw [BitVec.add_assoc]; rfl]
              ir_steps
              have hshl0 : cap0W <<< 1 = BitVec.ofNat 64 (cap0 * 2) := by
                rw [hcapW0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
              have hreq0 : (cap0W <<< 1).toNat = cap0 * 2 := by
                rw [hshl0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              ir_call (abiCallSpec 3 0 (unifiedRdlDeallocNoRefundSpec A.Heap A.Block buf0Ptr (cap0 * 2) pa1 sa1 A.freeStackNeed))
              ir_steps
              have h32 : (ptsToU64 (a0 + 76#64) .full 16#64 ∗ ptsToU64 (a0 + 84#64) .full cap0W ∗
                  ptsToU64 (a0 + 92#64) .full buf0Ptr ∗ ptsToUninit (a0 + 84#64 + 16#64) 8) ⊢ |==> ptsToUninit (a0 + 76#64) 32 := by
                refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                  (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _))) (bupd_sepConj _ _)))
                  (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                rw [← sepConj_assoc, ← sepConj_assoc,
                  show a0 + 84#64 = (a0 + 76#64) + BitVec.ofNat 64 8 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
                  show a0 + 92#64 = (a0 + 76#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
                  show a0 + 76#64 + BitVec.ofNat 64 8 + 16#64 = (a0 + 76#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64)]
                exact Entails.rfl
              ir_sep_rw [h32]
              exact VDec.IR.IRReaches.conseq (by sep_perm) hfin72
        · -- `x + 1 < dec.ptsNeeded`: loop back to `blk 26` via `ih`!
          intro hnotdone
          rw [hx1, heq_done] at hnotdone
          have hrem_pos : 1 ≤ rem := by simp only [decide_eq_false_iff_not] at hnotdone; omega
          rw [hx1, h2x2]
          ir_sep_rw [show ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x)) .full (BitVec.truncate 8 hiW) =
              ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x)) .full ((BitVec.zeroExtend 32 val16 >>> 8).truncate 8) by rw [hhi_b],
            show ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x + 1)) .full (BitVec.truncate 8 loW) =
              ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x + 1)) .full ((BitVec.zeroExtend 32 val16).truncate 8) by rw [hlo_b],
            hout_app]
          have hrec := ih (x + 1) polys' (out ++ u16ToBeBytes val16) pa1 sa1 (by omega) hrem_pos
            hpl16' (by simp [hout_len, u16ToBeBytes]; omega) hpl_inv' hpa1 hsa1 hpa_lb1 hsa_lb1 hok'
          ir_sep_rw [show ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) =
              ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) by rw [ha468_eq],
            show ptsToU64 (a0 + 588#64 + 0xffffffffffffff90#64) .full outPtr = ptsToU64 (a0 + 476#64) .full outPtr by rw [ha476_eq],
            show ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full (BitVec.ofNat 64 (2 * (x + 1))) =
              ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * (x + 1))) by rw [ha484_eq]]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hrec
      · intro hdead; rw [hne_out1] at hdead; simp at hdead; omega
    -- Now step `blk 26`: look up `self.pts[idx]` and unfold `decodedMessageLoop`!
    set target : Pt := { x := GF16.new (BitVec.ofNat 16 (x / 16)), y := GF16.ZERO }
    have hidx_pts : idx < dec.pts.length := by omega
    have hpts_get : dec.pts[idx]? = some (dec.pts[idx]'hidx_pts) := List.getElem?_eq_getElem hidx_pts
    have hpts_getD : dec.pts.getD idx SortedSetPt.new = dec.pts[idx]'hidx_pts := by
      rw [List.getD_eq_getElem?_getD, hpts_get]; rfl
    have hwf_idx : SortedSetPtWf (dec.pts[idx]'hidx_pts) := hwf _ (List.getElem_mem hidx_pts)
    have hge_idx : dec.necessaryPoints idx ≤ (dec.pts[idx]'hidx_pts).vec.length := by
      rw [← hpts_getD]; exact hge_all idx hidx16
    have hvec_pos : 1 ≤ (dec.pts[idx]'hidx_pts).vec.length := Nat.le_trans hnec1 hge_idx
    obtain ⟨hb_lt, hbs_eq⟩ := hwBinarySearch_eq_spec hwf_idx hvec_pos target
    set vec := (dec.pts[idx]'hidx_pts).vec
    set bIdx := hwBisectLoop vec target.x.value 0 vec.length
    set ptB : Pt := vec[bIdx]'hb_lt
    -- Shared miss continuation at `blk 34`: inspect `polys[idx]`, interpolate if `none`, evaluate `Poly::compute_at`
    have hblk34 : ptB.x.value ≠ target.x.value →
        IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
          (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 34
          [.i64 (BitVec.ofNat 64 idx), .i64 24#64, .i64 (BitVec.ofNat 64 x),
            .i64 (BitVec.ofNat 64 dec.ptsNeeded), .i64 selfPtr]
          (ptsToUninit a0 28 ∗
            ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit (a0 + 36#64) 16 ∗
            ptsToU64 (a0 + 52#64) .full sretPtr ∗
            ptsToU64 (a0 + 60#64) .full 16#64 ∗
            ptsToU64 (a0 + 68#64) .full pvPtr ∗
            ptsToU64 (a0 + 76#64) .full 16#64 ∗
            OptPolySliceOwn A.Block (a0 + 84#64) polys ∗
            ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToU64 (a0 + 476#64) .full outPtr ∗
            ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * x)) ∗
            ptsToUninit (a0 + 492#64) 96 ∗
            ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
            ptsTo outPtr .full out ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
            A.Block outPtr (2 * dec.ptsNeeded) ∗
            SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
            A.Heap paC saC ∗ cpuInv ∗ R) := by
      intro hmiss
      simp only [hmiss, ↓reduceIte] at hbs_eq
      obtain ⟨e, he⟩ : ∃ e, (dec.pts[idx]'hidx_pts).binarySearch target = .error e := by
        rw [hbs_eq]; split <;> exact ⟨_, rfl⟩
      have hidx_pl : idx < polys.length := by omega
      have hpl_opt : polys[idx]? = some (polys[idx]'hidx_pl) := List.getElem?_eq_getElem hidx_pl
      have hpl_getD : polys.getD idx none = polys[idx]'hidx_pl := by
        rw [List.getD_eq_getElem?_getD, hpl_opt]; rfl
      -- Helper for `blk 64` given `PolyOwn` at `a0 + 84 + idx * 24`
      have hblk64 : ∀ (polys' : List (Option Poly)) (p : Poly) (paE saE : Nat),
          polys'.length = 16 → polys'.getD idx none = some p →
          p.coefficients.length = dec.necessaryPoints idx →
          (∀ k < 16, ∀ q : Poly, polys'.getD k none = some q → q.coefficients.length = dec.necessaryPoints k) →
          (polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * (rem + 1) ≤ paE →
          (polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * (rem + 1) ≤ saE →
          pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤
            paE - ((polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * (rem + 1)) →
          sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤
            saE - ((polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * (rem + 1)) →
          (∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys'
            (out ++ u16ToBeBytes (polyComputeAtVal p target.x).value) = .ok (pFin, outFin)) →
          IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
            (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 64
            [.i64 (a0 + BitVec.ofNat 64 (84 + idx * 24)), .i64 (BitVec.ofNat 64 x),
              .i64 (BitVec.ofNat 64 dec.ptsNeeded), .i64 24#64, .i64 selfPtr]
            (ptsToUninit a0 28 ∗
              ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToUninit (a0 + 36#64) 16 ∗
              ptsToU64 (a0 + 52#64) .full sretPtr ∗
              ptsToU64 (a0 + 60#64) .full 16#64 ∗
              ptsToU64 (a0 + 68#64) .full pvPtr ∗
              ptsToU64 (a0 + 76#64) .full 16#64 ∗
              OptPolySliceOwn A.Block (a0 + 84#64) (polys'.take idx) ∗
              PolyOwn A.Block (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full p ∗
              OptPolySliceOwn A.Block (a0 + 84#64 + BitVec.ofNat 64 ((idx + 1) * 24)) (polys'.drop (idx + 1)) ∗
              ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
              ptsToU64 (a0 + 476#64) .full outPtr ∗
              ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * x)) ∗
              ptsToUninit (a0 + 492#64) 96 ∗
              ptsToUninit sretPtr 24 ∗
              PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
              ptsTo outPtr .full out ∗
              ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
              A.Block outPtr (2 * dec.ptsNeeded) ∗
              SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
              A.Heap paE saE ∗ cpuInv ∗ R) := by
        intro polys' p paE saE hpl16' hget_p hp_len hpl_inv' hpaE hsaE hpa_lbE hsa_lbE hokE
        ir_enter
        unfold PolyOwn SpqrFlatVecOwn
        ir_exists pCap; ir_exists pBuf; dsimp only
        ir_pure_left ⟨h24p, hbsp, hlep, hcap63p, h2capp, hnep, halp, hbndp⟩
        have hlen_p : (gf16ListLeBytes p.coefficients).length / 2 = p.coefficients.length := by
          rw [gf16ListLeBytes_length]; omega
        have hcap_ne0 : pCap ≠ 0 := by rw [hlen_p, hp_len] at hlep; omega
        simp only [hcap_ne0, ↓reduceIte, hlen_p]
        ir_steps
        have hlsr4 := lsr4_ofNat64 (n := x) (by omega)
        have hx16 : ((BitVec.ofNat 64 x) >>> 4).truncate 16 = target.x.value := by
          rw [hlsr4]; apply BitVec.eq_of_toNat_eq; simp [target, GF16.new]
        have heval_need := heval_need_p idx hidx16
        have heval_costp := heval_cost_p idx hidx16
        have heval_costs := heval_cost_s idx hidx16
        rw [← hp_len] at heval_need heval_costp heval_costs
        have hmul_p : evalPhysStep * (rem + 1) = evalPhysStep * rem + evalPhysStep := Nat.mul_succ _ _
        have hmul_s : evalSlotsStep * (rem + 1) = evalSlotsStep * rem + evalSlotsStep := Nat.mul_succ _ _
        have hmax_p : 2 * p.coefficients.length ≤ A.maxReq := by
          have := hmax_nec idx hidx16; omega
        ir_call (abiCallSpec 3 1 (evalStepAbiSpec A pBuf p target.x paE saE evalSN cpuInv)) with evalRet
        swap
        · refine ⟨rfl, rfl, hx16, by omega, hmax8, hmax_p, by omega, by omega⟩
        ir_pure_left heval_ret
        ir_sep_rw [show ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) =
            ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) by rw [ha468_eq],
          show ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * x)) =
            ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full (BitVec.ofNat 64 (2 * x)) by rw [ha484_eq]]
        ir_steps
        have hne_out0 := condHolds_NE_subPState_u64 (2 * x) (2 * dec.ptsNeeded) (by omega) (by omega)
        constructor
        · intro _
          set val16 := (polyComputeAtVal p target.x).value
          have hhi_e : (BitVec.zeroExtend 64 ((BitVec.truncate 32 evalRet >>> 8) &&& 0xff#32)).truncate 8 =
              (BitVec.zeroExtend 32 val16 >>> 8).truncate 8 := by
            rw [← heval_ret]; unfold BitVec.truncate BitVec.zeroExtend
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
              hk, decide_true, Bool.true_and]
            interval_cases k <;> simp
          have hlo_e : (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRet)).truncate 8 =
              (BitVec.zeroExtend 32 val16).truncate 8 := by
            rw [← heval_ret]; unfold BitVec.truncate BitVec.zeroExtend
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp [hk]
          have hslot_addr : (a0 + 84#64) + BitVec.ofNat 64 (idx * 24) = a0 + BitVec.ofNat 64 (84 + idx * 24) := by
            rw [bv_add_ofNat_add]
          have ha0_b : a0.toNat + 588 ≤ 2 ^ 64 := ha0_bnd
          have ha84_bnd : (a0 + 84#64).toNat + polys'.length * 24 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 84 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega), hpl16']; omega
          have hfold_p :
              (ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full (BitVec.ofNat 64 pCap) ∗
                ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24) + 8#64) .full pBuf ∗
                ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24) + 16#64) .full (BitVec.ofNat 64 p.coefficients.length) ∗
                ptsTo pBuf .full (gf16ListLeBytes p.coefficients) ∗
                ptsToUninit (pBuf + BitVec.ofNat 64 (p.coefficients.length * 2)) ((pCap - p.coefficients.length) * 2) ∗
                A.Block pBuf (pCap * 2)) ⊢
              OptPolyOwn A.Block ((a0 + 84#64) + BitVec.ofNat 64 (idx * 24)) (polys'.getD idx none) := by
            rw [hget_p, hslot_addr]; unfold OptPolyOwn PolyOwn SpqrFlatVecOwn
            refine Entails.trans ?_ (sepExists_intro _ pCap)
            refine Entails.trans ?_ (sepExists_intro _ pBuf)
            refine pure_sepConj_intro_left ⟨h24p, hbsp, hlep, hcap63p, h2capp, hnep, halp, hbndp⟩ ?_
            simp only [hcap_ne0, ↓reduceIte, hlen_p]; sep_perm
          ir_sep_rw [hfold_p]
          ir_sep_rw [← optPolySliceOwn_focus A.Block polys' (a0 + 84#64) idx (by omega) ha84_bnd]
          ir_sep_rw [show ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) =
              ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) by rw [ha468_eq],
            show ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full (BitVec.ofNat 64 (2 * x)) =
              ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * x)) by rw [ha484_eq]]
          have hpa_e' : (polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem ≤
              paE - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length := by omega
          have hsa_e' : (polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem ≤
              saE - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length := by omega
          have hpa_lbe' : pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤
              (paE - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length) -
                ((polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem) := by omega
          have hsa_lbe' : sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤
              (saE - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length) -
                ((polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem) := by omega
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (hblk66 polys' val16 _ _ _ _ hhi_e hlo_e hpl16' hpl_inv' hpa_e' hsa_e' hpa_lbe' hsa_lbe' hokE)
        · intro hdead; rw [hne_out0] at hdead; simp at hdead; omega
      -- Step `blk 34`: check `polys[idx]`
      have ha0_b : a0.toNat + 588 ≤ 2 ^ 64 := ha0_bnd
      have ha84_bnd : (a0 + 84#64).toNat + polys.length * 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 84 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega), hpl16]; omega
      ir_enter
      ir_sep_rw [optPolySliceOwn_focus A.Block polys (a0 + 84#64) idx (by omega) ha84_bnd]
      have hslot_addr : (a0 + 84#64) + BitVec.ofNat 64 (idx * 24) = a0 + BitVec.ofNat 64 (84 + idx * 24) := by
        rw [bv_add_ofNat_add]
      have humaddl : (ab 0 + 84#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) =
          a0 + BitVec.ofNat 64 (84 + idx * 24) := by
        rw [umaddl_idx24 idx hidx16]; exact hslot_addr
      rw [hpl_getD]
      rcases hp_case : polys[idx]'hidx_pl with _ | pCached
      · -- `polys[idx] = none`: `blk 34 -> blk 35` (`ir_interp_from_35`) -> `blk 64`!
        dsimp only [OptPolyOwn]
        ir_pure_left hslot_bnd
        ir_sep_rw [show ptsToU64 ((a0 + 84#64) + BitVec.ofNat 64 (idx * 24)) .full vecNoneNicheWord =
            ptsToU64 ((ab 0 + 84#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)) .full vecNoneNicheWord by
          rw [hslot_addr, humaddl]]
        ir_steps
        constructor
        · intro hdead; exfalso; dsimp [vecNoneNicheWord] at hdead; exact absurd hdead (by decide)
        · intro _
          rw [humaddl]
          -- Focus `refs16[idx]` and `self.pts[idx]` slice for `ir_interp_from_35`!
          have hrefs_len : refs16.length = 16 := by simp [refs16]
          have hrefs_get : refs16.getD idx (0#64, 0) = (bps.getD idx 0#64, dec.necessaryPoints idx) := by
            simp [refs16, List.getD_eq_getElem?_getD, hidx16]
          ir_sep_rw [ptRefSliceOwn_focus refs16 pvPtr idx (by omega) (by omega)]
          ir_sep_rw [show ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full (refs16.getD idx (0#64, 0)).1 =
              ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full (bps.getD idx 0#64) by rw [hrefs_get],
            show ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 (refs16.getD idx (0#64, 0)).2) =
              ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 (dec.necessaryPoints idx)) by rw [hrefs_get]]
          ir_sep_rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)]
          unfold SortedSetPtWithPtr
          ir_exists cap_s; dsimp only
          ir_pure_left ⟨h24_s, hle_s, hcap63_s, h4cap_s, hne_s, hal_s, hbnd_s⟩
          have hcap_s_ne0 : cap_s ≠ 0 := by rw [hpts_getD] at hle_s; omega
          simp only [hcap_s_ne0, ↓reduceIte, hpts_getD]
          set nec := dec.necessaryPoints idx
          set ptsSlice := vec.take nec
          have hpts_len : ptsSlice.length = nec := List.length_take_of_le hge_idx
          have hnone_cnt := countNone_set_some polys idx (polyLagrangeInterpVal ptsSlice) hidx_pl hp_case
          have hip := hinterp_p idx hidx16 hnec1
          have his := hinterp_s idx hidx16 hnec1
          have hrefold_none :
              (ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full vecNoneNicheWord ∗
                ptsToUninit ((a0 + 84#64) + BitVec.ofNat 64 (idx * 24) + 8#64) 16) ⊢
              OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (84 + idx * 24)) none := by
            unfold OptPolyOwn; rw [← hslot_addr]
            exact pure_sepConj_intro_left hslot_bnd Entails.rfl
          have ha492_sp : ptsToUninit (a0 + 492#64) 96 = (ptsToUninit (a0 + 492#64) 72 ∗ ptsToUninit (a0 + 564#64) 24) := by
            rw [show (96 : Nat) = 72 + 24 from rfl, ptsToUninit_add (by decide),
              show a0 + 492#64 + BitVec.ofNat 64 72 = a0 + 564#64 by rw [BitVec.add_assoc]; rfl]
          have hip' : A.allocPhys (2 * nec) + A.allocPhys (2 * (nec + 1)) + A.allocPhys (2 * (nec + 1)) ≤ interpPhysStep := hip
          have his' : A.allocSlots (2 * nec) + A.allocSlots (2 * (nec + 1)) + A.allocSlots (2 * (nec + 1)) ≤ interpSlotsStep := his
          have hvec_le_cap : vec.length ≤ cap_s := by rw [hpts_getD] at hle_s; exact hle_s
          set pNew := polyLagrangeInterpVal ptsSlice
          set polys1 := polys.set idx (some pNew)
          have hsub1_none : (polys.filter Option.isNone).length = ((polys.filter Option.isNone).length - 1) + 1 := by
            have := hnone_cnt.1; omega
          have hmul_p_c : (polys.filter Option.isNone).length * interpPhysStep =
              (polys1.filter Option.isNone).length * interpPhysStep + interpPhysStep := by
            dsimp only [polys1, pNew]; rw [hnone_cnt.2]; conv_lhs => rw [hsub1_none]; rw [Nat.add_mul, Nat.one_mul]
          have hmul_s_c : (polys.filter Option.isNone).length * interpSlotsStep =
              (polys1.filter Option.isNone).length * interpSlotsStep + interpSlotsStep := by
            dsimp only [polys1, pNew]; rw [hnone_cnt.2]; conv_lhs => rw [hsub1_none]; rw [Nat.add_mul, Nat.one_mul]
          ir_sep_rw [show ptsToU64 ((ab 0 + 84#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)) .full vecNoneNicheWord =
              ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full vecNoneNicheWord by rw [humaddl]]
          ir_sep_rw [hrefold_none, ha492_sp, ptsTo_pts_split_prefix (bps.getD idx 0#64) dqDec vec nec hge_idx (by omega)]
          refine VDec.IR.IRReaches.conseq (by rw [hpts_len]; sep_perm)
            (ir_interp_from_35 A dqDec prepSN compSN evalSN cpuInv ab _ selfPtr pvPtr (bps.getD idx 0#64) ptsSlice
              idx x dec.ptsNeeded paC saC _ hidx16 (by omega)
              (by rw [hpts_len]; exact hmax_nec idx hidx16)
              (by rw [hpts_len]; omega) (by rw [hpts_len]; omega) ha0_bnd ?_)
          -- Recombine `self.pts[idx]`, `refs16[idx]`, `a0 + 492..588`, and invoke `hblk64`!
          ir_sep_rw [← ptsTo_pts_split_prefix (bps.getD idx 0#64) dqDec vec nec hge_idx (by omega)]
          have hclose_s :
              (ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (BitVec.ofNat 64 cap_s) ∗
                ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 8#64) dqDec (bps.getD idx 0#64) ∗
                ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) ∗
                ptsTo (bps.getD idx 0#64) dqDec (ptListLeBytes vec) ∗
                (if dqDec = .full then
                  ptsToUninit (bps.getD idx 0#64 + BitVec.ofNat 64 (vec.length * 4)) ((cap_s - vec.length) * 4) ∗
                  A.Block (bps.getD idx 0#64) (cap_s * 4) else emp)) ⊢
              SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (dec.pts.getD idx SortedSetPt.new) (bps.getD idx 0#64) := by
            unfold SortedSetPtWithPtr
            refine Entails.trans ?_ (sepExists_intro _ cap_s)
            simp only [hpts_getD]
            refine pure_sepConj_intro_left ⟨h24_s, by rw [← hpts_getD]; exact hle_s, hcap63_s, h4cap_s, hne_s, hal_s, hbnd_s⟩ ?_
            simp only [hcap_s_ne0, ↓reduceIte]; sep_perm
          ir_sep_rw [hclose_s]
          ir_sep_rw [← sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)]
          have hrefs_rejoin :
              (PtRefSliceOwn pvPtr (refs16.take idx) ∗
                ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full (bps.getD idx 0#64) ∗
                ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 ptsSlice.length) ∗
                PtRefSliceOwn (pvPtr + BitVec.ofNat 64 ((idx + 1) * 16)) (refs16.drop (idx + 1))) =
              PtRefSliceOwn pvPtr refs16 := by
            rw [hpts_len, ptRefSliceOwn_focus refs16 pvPtr idx (by omega) (by omega), hrefs_get]
          ir_sep_rw [hrefs_rejoin, show ptsToUninit (ab 0 + 492#64) 72 ∗ ptsToUninit (a0 + 564#64) 24 = ptsToUninit (a0 + 492#64) 96 from ha492_sp.symm]
          have hpl1_len : polys1.length = 16 := by simp [polys1, hpl16]
          have hpl1_get : polys1.getD idx none = some pNew := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hidx_pl]; rfl
          have hpNew_len : pNew.coefficients.length = nec := by
            rw [polyLagrangeInterpVal_length (by omega), hpts_len]
          have hpl1_inv : ∀ k < 16, ∀ q : Poly, polys1.getD k none = some q → q.coefficients.length = dec.necessaryPoints k := by
            intro k hk q hq
            by_cases hke : k = idx
            · subst hke; rw [hpl1_get] at hq; cases hq; exact hpNew_len
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)] at hq
              exact hpl_inv k hk q (by rw [List.getD_eq_getElem?_getD]; exact hq)
          have hpv_get : pointsVecs[idx]? = some ptsSlice := by
            rw [hpv_eq]
            have hlen_epv : (expectedPointsVecs dec 0 16).length = 16 := expectedPointsVecs_length dec 16 0
            have hlt_epv : idx < (expectedPointsVecs dec 0 16).length := by omega
            rw [List.getElem?_eq_getElem hlt_epv]
            have hgd := expectedPointsVecs_getD dec 16 0 idx hidx16
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_epv] at hgd
            simp only [Option.getD_some, Nat.zero_add, hpts_getD] at hgd
            exact congrArg some hgd
          have hok1 : ∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys1
              (out ++ u16ToBeBytes (polyComputeAtVal pNew target.x).value) = .ok (pFin, outFin) := by
            obtain ⟨pFin, hok0⟩ := hok
            have hinterp_ok := lagrangeInterpolate_eq_ok (pts := ptsSlice) (by omega)
              (by rw [hpts_len]; have := hmax_nec idx hidx16; dsimp [MAX_MALLOC_REQ] at hmax ⊢; omega)
            rw [PolyDecoder.decodedMessageLoop] at hok0
            dsimp only at hok0
            have hpts_x : dec.pts[x % 16]? = some (dec.pts[idx]'hidx_pts) := hpts_get
            have hpl_x : polys[x % 16]? = some (polys[idx]'hidx_pl) := hpl_opt
            have hpv_x : pointsVecs[x % 16]? = some ptsSlice := hpv_get
            have ht_eq : ({ x := GF16.new (BitVec.ofNat 16 (x / 16)), y := GF16.ZERO } : Pt) = target := rfl
            have htx : GF16.new (BitVec.ofNat 16 (x / 16)) = target.x := rfl
            have hset_x : (polys.set (x % 16) (some (polyLagrangeInterpVal ptsSlice)))[x % 16]? =
                some (some (polyLagrangeInterpVal ptsSlice)) := List.getElem?_set_self hidx_pl
            simp only [hpts_x, ht_eq, he, hpl_x, hp_case, hpv_x, hinterp_ok, hset_x,
              Pure.pure, Except.pure, Bind.bind, Except.bind] at hok0
            rw [htx, polyComputeAt_eq_ok pNew target.x] at hok0
            exact ⟨pFin, hok0⟩
          have htake_eq : polys1.take idx = polys.take idx := List.take_set_of_le (Nat.le_refl _)
          have hdrop_eq : polys1.drop (idx + 1) = polys.drop (idx + 1) := List.drop_set_of_lt (by omega)
          rw [hpts_len]
          refine VDec.IR.IRReaches.conseq (by dsimp only [a0]; rw [htake_eq, hdrop_eq]; sep_perm)
            (hblk64 polys1 pNew
              (paC - A.allocPhys (2 * nec) - A.allocPhys (2 * (nec + 1)) - A.allocPhys (2 * (nec + 1)))
              (saC - A.allocSlots (2 * nec) - A.allocSlots (2 * (nec + 1)) - A.allocSlots (2 * (nec + 1)))
              hpl1_len hpl1_get hpNew_len hpl1_inv
              (by omega) (by omega) (by omega) (by omega) hok1)
      · -- `polys[idx] = some pCached`: `blk 34 -> blk 64`!
        dsimp only [OptPolyOwn]
        unfold PolyOwn SpqrFlatVecOwn
        ir_exists pCap; ir_exists pBuf; dsimp only
        ir_pure_left ⟨h24p, hbsp, hlep, hcap63p, h2capp, hnep, halp, hbndp⟩
        ir_sep_rw [show ptsToU64 ((a0 + 84#64) + BitVec.ofNat 64 (idx * 24)) .full (BitVec.ofNat 64 pCap) =
            ptsToU64 ((ab 0 + 84#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)) .full (BitVec.ofNat 64 pCap) by
          rw [hslot_addr, humaddl]]
        ir_steps
        have hne_neg1 : ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 pCap) 1#64) = true := by
          rw [AtomSep.conditionHolds_NE_addPState]
          have hne : BitVec.ofNat 64 pCap + 1#64 ≠ 0#64 := fun he => by
            have := congrArg BitVec.toNat he; simp at this; omega
          simp [hne]
        constructor
        · intro _
          rw [humaddl]
          ir_sep_rw [show ptsToU64 ((ab 0 + 84#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)) .full (BitVec.ofNat 64 pCap) =
              ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full (BitVec.ofNat 64 pCap) by rw [humaddl]]
          have hcached_len : pCached.coefficients.length = dec.necessaryPoints idx :=
            hpl_inv idx hidx16 pCached (by rw [hpl_getD, hp_case])
          have hok_c : ∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys
              (out ++ u16ToBeBytes (polyComputeAtVal pCached target.x).value) = .ok (pFin, outFin) := by
            obtain ⟨pFin, hok1⟩ := hok
            rw [PolyDecoder.decodedMessageLoop] at hok1
            dsimp only at hok1
            have hpts_x : dec.pts[x % 16]? = some (dec.pts[idx]'hidx_pts) := hpts_get
            have hpl_x : polys[x % 16]? = some (polys[idx]'hidx_pl) := hpl_opt
            have ht_eq : ({ x := GF16.new (BitVec.ofNat 16 (x / 16)), y := GF16.ZERO } : Pt) = target := rfl
            have htx : GF16.new (BitVec.ofNat 16 (x / 16)) = target.x := rfl
            simp only [hpts_x, ht_eq, he, hpl_x, hp_case,
              Pure.pure, Except.pure, Bind.bind, Except.bind] at hok1
            rw [htx, polyComputeAt_eq_ok pCached target.x] at hok1
            exact ⟨pFin, hok1⟩
          have hfold_c :
              (ptsToU64 (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full (BitVec.ofNat 64 pCap) ∗
                ptsToU64 ((a0 + 84#64) + BitVec.ofNat 64 (idx * 24) + 8#64) .full pBuf ∗
                ptsToU64 ((a0 + 84#64) + BitVec.ofNat 64 (idx * 24) + 16#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes pCached.coefficients).length / 2)) ∗
                (if pCap = 0 then emp else ptsTo pBuf .full (gf16ListLeBytes pCached.coefficients) ∗
                  (ptsToUninit (pBuf + BitVec.ofNat 64 ((gf16ListLeBytes pCached.coefficients).length / 2 * 2))
                    ((pCap - (gf16ListLeBytes pCached.coefficients).length / 2) * 2) ∗ A.Block pBuf (pCap * 2)))) ⊢
              PolyOwn A.Block (a0 + BitVec.ofNat 64 (84 + idx * 24)) .full pCached := by
            unfold PolyOwn SpqrFlatVecOwn
            refine Entails.trans ?_ (sepExists_intro _ pCap)
            refine Entails.trans ?_ (sepExists_intro _ pBuf)
            rw [← hslot_addr]
            exact pure_sepConj_intro_left ⟨h24p, hbsp, hlep, hcap63p, h2capp, hnep, halp, hbndp⟩ (by simp; sep_perm)
          simp only [↓reduceIte]
          ir_sep_rw [hfold_c]
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (hblk64 polys pCached paC saC hpl16 (by rw [hpl_getD, hp_case]) hcached_len hpl_inv
              hpaC hsaC hpa_lb hsa_lb hok_c)
        · intro hdead; rw [hne_neg1] at hdead; exact absurd hdead (by decide)
    -- Step `blk 26 -> blk 27 -> blk 28..31 -> blk 32/34`!
    ir_enter
    ir_sep_rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)]
    unfold SortedSetPtWithPtr
    ir_exists cap_s; dsimp only
    ir_pure_left ⟨h24_s, hle_s, hcap63_s, h4cap_s, hne_s, hal_s, hbnd_s⟩
    have hvec_le_cap : vec.length ≤ cap_s := by rw [hpts_getD] at hle_s; exact hle_s
    have hcap_s_ne0 : cap_s ≠ 0 := by omega
    simp only [hcap_s_ne0, ↓reduceIte, hpts_getD]
    have hand15_x : (BitVec.ofNat 64 x) &&& 15#64 = BitVec.ofNat 64 idx := and15_ofNat64 (by omega)
    have humaddl_self : selfPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = selfPtr + BitVec.ofNat 64 (idx * 24) := by
      rw [umaddl_idx24 idx hidx16]
    have haddr_len : selfPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x &&& 0xf#64)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) + 0x10#64 =
        selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64 := by rw [hand15_x, humaddl_self]
    ir_sep_rw [show ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) =
        ptsToU64 (selfPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x &&& 0xf#64)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) + 0x10#64) dqDec (BitVec.ofNat 64 vec.length) by rw [haddr_len]]
    ir_steps
    have hclose_s :
        (ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (BitVec.ofNat 64 cap_s) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 8#64) dqDec (bps.getD idx 0#64) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) ∗
          ptsTo (bps.getD idx 0#64) dqDec (ptListLeBytes vec) ∗
          (if dqDec = .full then
            ptsToUninit (bps.getD idx 0#64 + BitVec.ofNat 64 (vec.length * 4)) ((cap_s - vec.length) * 4) ∗
            A.Block (bps.getD idx 0#64) (cap_s * 4) else emp)) ⊢
        SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (dec.pts.getD idx SortedSetPt.new) (bps.getD idx 0#64) := by
      unfold SortedSetPtWithPtr
      refine Entails.trans ?_ (sepExists_intro _ cap_s)
      simp only [hpts_getD]
      refine pure_sepConj_intro_left ⟨h24_s, by rw [← hpts_getD]; exact hle_s, hcap63_s, h4cap_s, hne_s, hal_s, hbnd_s⟩ ?_
      simp only [hcap_s_ne0, ↓reduceIte]; sep_perm
    constructor
    · intro h0; exfalso; simp only [beq_iff_eq] at h0; have := congrArg BitVec.toNat h0; simp at this; omega
    · intro _
      rw [hand15_x, humaddl_self]
      ir_sep_rw [show ptsToU64 (selfPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x &&& 0xf#64)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) + 0x10#64) dqDec (BitVec.ofNat 64 vec.length) =
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) by rw [haddr_len]]
      -- `blk 27`: load `bufPtr`, check `vec.length == 1` -> `blk 31` or `blk 28`
      ir_enter; ir_steps
      set targetW : BitVec 64 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x) >>> 4)
      have htargetW_trunc : targetW.truncate 16 = target.x.value := by
        dsimp [targetW, target, GF16.new]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
        simp only [hk, decide_true, Bool.true_and, show k < 64 by omega,
          show 4 + k < 32 by omega, show 4 + k < 64 by omega]
        rw [show (16 : Nat) = 2 ^ 4 by rfl, Nat.testBit_div_two_pow, Nat.add_comm]
      have htargetW_zext : BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.truncate 32 targetW)) =
          BitVec.zeroExtend 32 target.x.value := by
        rw [show BitVec.truncate 16 (BitVec.truncate 32 targetW) = targetW.truncate 16 by bv_omega, htargetW_trunc]
      set bufPtr := bps.getD idx 0#64
      -- Shared `blk 31` handler after binary search lands at `bIdx`!
      have hblk31 : IRReaches dmIR (dmCallees A dqDec prepSN compSN evalSN cpuInv) ab
          (fun rv => post rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 31
          [.i64 (bufPtr + BitVec.ofNat 64 (4 * bIdx)), .i64 targetW,
            .i64 (BitVec.ofNat 64 idx), .i64 24#64, .i64 (BitVec.ofNat 64 (2 * x)),
            .i64 (BitVec.ofNat 64 x), .i64 (BitVec.ofNat 64 dec.ptsNeeded), .i64 selfPtr]
          (ptsTo bufPtr dqDec (ptListLeBytes vec) ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (BitVec.ofNat 64 cap_s) ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 8#64) dqDec bufPtr ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) ∗
            (if dqDec = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 (vec.length * 4)) ((cap_s - vec.length) * 4) ∗
              A.Block bufPtr (cap_s * 4) else emp) ∗
            SortedSetSliceWithPtrs A.Block selfPtr dqDec (dec.pts.take idx) (bps.take idx) ∗
            SortedSetSliceWithPtrs A.Block (selfPtr + BitVec.ofNat 64 ((idx + 1) * 24)) dqDec (dec.pts.drop (idx + 1)) (bps.drop (idx + 1)) ∗
            ptsToUninit a0 28 ∗ ptsToU64 (a0 + 28#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit (a0 + 36#64) 16 ∗ ptsToU64 (a0 + 52#64) .full sretPtr ∗
            ptsToU64 (a0 + 60#64) .full 16#64 ∗ ptsToU64 (a0 + 68#64) .full pvPtr ∗
            ptsToU64 (a0 + 76#64) .full 16#64 ∗ OptPolySliceOwn A.Block (a0 + 84#64) polys ∗
            ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToU64 (a0 + 476#64) .full outPtr ∗ ptsToU64 (a0 + 484#64) .full (BitVec.ofNat 64 (2 * x)) ∗
            ptsToUninit (a0 + 492#64) 96 ∗ ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
            ptsTo outPtr .full out ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
            A.Block outPtr (2 * dec.ptsNeeded) ∗ A.Heap paC saC ∗ cpuInv ∗ R) := by
        ir_enter
        ir_sep_rw [ptsTo_pt_at bufPtr dqDec vec bIdx hb_lt (by omega)]
        ir_steps
        rw [htargetW_zext]
        have hne_pt : ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 ptB.x.value) (BitVec.zeroExtend 32 target.x.value)) =
            decide (ptB.x.value ≠ target.x.value) := by
          rw [AtomSep.conditionHolds_NE_subPState]
          by_cases h : ptB.x.value = target.x.value
          · simp [h]
          · have hne32 : BitVec.zeroExtend 32 ptB.x.value ≠ BitVec.zeroExtend 32 target.x.value := fun he =>
              h (by have := congrArg (BitVec.truncate 16) he; simpa using this)
            simp [h, hne32]
        constructor
        · -- Miss: `ptB.x.value ≠ target.x.value` -> `blk 34`
          intro hne
          rw [hne_pt] at hne
          have hmiss : ptB.x.value ≠ target.x.value := by simp only [decide_eq_true_eq] at hne; exact hne
          ir_sep_rw [← ptsTo_pt_at bufPtr dqDec vec bIdx hb_lt (by omega)]
          ir_sep_rw [hclose_s]
          ir_sep_rw [← sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)]
          exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk34 hmiss)
        · -- Hit: `ptB.x.value = target.x.value` -> `blk 32 -> blk 33 -> blk 66`
          intro heq
          rw [hne_pt] at heq
          have hhit : ptB.x.value = target.x.value := by simp only [decide_eq_false_iff_not, not_not] at heq; exact heq
          ir_enter
          ir_sep_rw [show ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) =
              ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) by rw [ha468_eq]]
          ir_steps
          have heq_out0 := condHolds_EQ_subPState_u64 (2 * x) (2 * dec.ptsNeeded) (by omega) (by omega)
          constructor
          · intro hdead; rw [heq_out0] at hdead; simp at hdead; omega
          · intro _
            ir_enter
            ir_sep_rw [← ptsTo_pt_at bufPtr dqDec vec bIdx hb_lt (by omega)]
            ir_sep_rw [hclose_s]
            ir_sep_rw [← sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)]
            ir_sep_rw [show ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) =
                ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) by rw [ha468_eq]]
            have hok_hit : ∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys
                (out ++ u16ToBeBytes ptB.y.value) = .ok (pFin, outFin) := by
              obtain ⟨pFin, hok1⟩ := hok
              have hbs_ok : (dec.pts[idx]'hidx_pts).binarySearch target = .ok bIdx := by
                rw [hbs_eq, ite_eq_left hhit]
              have hvec_b : (dec.pts[idx]'hidx_pts).vec[bIdx]? = some ptB := List.getElem?_eq_getElem hb_lt
              rw [PolyDecoder.decodedMessageLoop] at hok1
              dsimp only at hok1
              have hpts_x : dec.pts[x % 16]? = some (dec.pts[idx]'hidx_pts) := hpts_get
              have ht_eq : ({ x := GF16.new (BitVec.ofNat 16 (x / 16)), y := GF16.ZERO } : Pt) = target := rfl
              simp only [hpts_x, ht_eq, hbs_ok, hvec_b] at hok1
              exact ⟨pFin, hok1⟩
            have hhi_h : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ptB.y.value >>> 8)).truncate 8 =
                (BitVec.zeroExtend 32 ptB.y.value >>> 8).truncate 8 := by bv_omega
            have hlo_h : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ptB.y.value)).truncate 8 =
                (BitVec.zeroExtend 32 ptB.y.value).truncate 8 := by bv_omega
            have hmul_p : evalPhysStep * (rem + 1) = evalPhysStep * rem + evalPhysStep := Nat.mul_succ _ _
            have hmul_s : evalSlotsStep * (rem + 1) = evalSlotsStep * rem + evalSlotsStep := Nat.mul_succ _ _
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hblk66 polys ptB.y.value _ _ paC saC hhi_h hlo_h hpl16 hpl_inv
                (by omega) (by omega) (by omega) (by omega) hok_hit)
      have heq1_v := condHolds_EQ_subPState_u64 vec.length 1 (by omega) (by decide)
      constructor
      · intro h1
        rw [heq1_v] at h1
        have hlen1 : vec.length = 1 := by simp only [decide_eq_true_eq] at h1; exact h1
        have hb0 : bIdx = 0 := by dsimp [bIdx]; rw [hlen1]; unfold hwBisectLoop; simp
        rw [hb0, Nat.mul_zero, BitVec.add_zero] at hblk31
        exact VDec.IR.IRReaches.conseq (by sep_perm) hblk31
      · intro hne1
        rw [heq1_v] at hne1
        have hlen2 : 2 ≤ vec.length := by simp only [decide_eq_false_iff_not] at hne1; omega
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (ir_bsearch_from_28 A dqDec prepSN compSN evalSN cpuInv ab _ bufPtr vec targetW target.x.value
            _ _ _ _ _ _ _ htargetW_trunc hlen2 (by omega) (VDec.IR.IRReaches.conseq (by sep_perm) hblk31))

private theorem init_optPolySlice_none {block : BitVec 64 → Nat → SepProp} (a0 : BitVec 64)
    (ha0_bnd : a0.toNat + 588 ≤ 2 ^ 64) :
    ∀ (k off : Nat), off + (k + 1) * 24 ≤ 588 →
      (ptsToU64 (a0 + BitVec.ofNat 64 off) .full vecNoneNicheWord ∗
        ptsToUninit (a0 + BitVec.ofNat 64 (off + 8)) 16 ∗
        OptPolySliceOwn block (a0 + BitVec.ofNat 64 (off + 24)) (List.replicate k none)) ⊢
      OptPolySliceOwn block (a0 + BitVec.ofNat 64 off) (List.replicate (k + 1) none) := by
  intro k off hoff
  rw [List.replicate_succ]; dsimp only [OptPolySliceOwn, OptPolyOwn]
  have hbnd : (a0 + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have ha8 : (a0 + BitVec.ofNat 64 off) + 8#64 = a0 + BitVec.ofNat 64 (off + 8) := by rw [bv_add_ofNat_add]
  have ha24 : (a0 + BitVec.ofNat 64 off) + 24#64 = a0 + BitVec.ofNat 64 (off + 24) := by rw [bv_add_ofNat_add]
  rw [ha8, ha24]
  exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hbnd Entails.rfl)) (by sep_perm)

set_option maxHeartbeats 1200000 in
/-- Top-level VDec core theorem for `<PolyDecoder as Decoder>::decoded_message`. -/
public theorem poly_decoder_decoded_msg_vdec_core {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrDecodedMsgDeps onExit pl ctx) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail totalPhys totalSlots
      interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
      mcs prepSN compSN evalSN : Nat)
    (cpuInv : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hprep : ∀ outPtr ptsPtr pts pa sa,
      AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
        (prepRawAbiSpec D.A outPtr ptsPtr dqDec pts pa sa prepSN cpuInv))
    (hcomp : ∀ workPtr ptsPtr pts k, k < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN cpuInv))
    (heval : ∀ coeffsPtr p x pa sa,
      AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
        (evalStepAbiSpec D.A coeffsPtr p x pa sa evalSN cpuInv))
    (hmcs_alloc : D.A.allocStackNeed ≤ mcs) (hmcs_free : D.A.freeStackNeed ≤ mcs)
    (hmcs_prep : prepSN ≤ mcs) (hmcs_comp : compSN ≤ mcs) (hmcs_eval : evalSN ≤ mcs)
    (hmax256 : 256 ≤ D.A.maxReq)
    (hmax_nec : ∀ k < 16, 2 * (dec.necessaryPoints k + 1) ≤ D.A.maxReq)
    (hinterp_p : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocPhys (2 * dec.necessaryPoints k) + D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) ≤ interpPhysStep)
    (hinterp_s : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocSlots (2 * dec.necessaryPoints k) + D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) ≤ interpSlotsStep)
    (heval_need_p : ∀ k < 16,
      polyComputeAtPhysNeedGen D.A.allocPhys D.A.reallocPhys (dec.necessaryPoints k) ≤ evalPhysPeak + evalPhysStep)
    (heval_cost_p : ∀ k < 16,
      polyComputeAtPhysCostGen D.A.allocPhys D.A.reallocPhys D.A.freeRefund (dec.necessaryPoints k) ≤ evalPhysStep)
    (heval_cost_s : ∀ k < 16,
      polyComputeAtSlotsCostGen D.A.allocSlots D.A.reallocSlots (dec.necessaryPoints k) ≤ evalSlotsStep)
    (hphys_pv : D.A.allocPhys 256 ≤ totalPhys) (hslots_pv : D.A.allocSlots 256 ≤ totalSlots)
    (hphys_out : D.A.allocPhys 256 + D.A.allocPhys (2 * dec.ptsNeeded) ≤ totalPhys)
    (hslots_out : D.A.allocSlots 256 + D.A.allocSlots (2 * dec.ptsNeeded) ≤ totalSlots)
    (hphys_full : 1 ≤ dec.ptsNeeded →
      D.A.allocPhys 256 + D.A.allocPhys (2 * dec.ptsNeeded) +
        16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded ≤ totalPhys)
    (hslots_full : 1 ≤ dec.ptsNeeded →
      D.A.allocSlots 256 + D.A.allocSlots (2 * dec.ptsNeeded) +
        interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded ≤ totalSlots) :
    AbiCallOk onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id) ctx
      (dmCoreSpec D.A selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail totalPhys totalSlots mcs cpuInv) := by
  have hcenv : VDec.Lift.CalleeAbiEnvOn onExit polyDecoderDecodedMsgAtom pl ctx mcs
      spqrPolyDecodedMsgMachCFG.symSigs
      (dmCallees D.A dqDec prepSN compSN evalSN cpuInv)
      (· ∈ (spqrPolyDecodedMsgMachCFG.markDeadBlocks dmDeadBids).liveCallOffsets)
      spqrPolyDecodedMsgMachCFG.sretSyms := by
    have hnoVen : ∀ r ∈ polyDecoderDecodedMsgAtom.relocs,
        r.offset ∈ (spqrPolyDecodedMsgMachCFG.markDeadBlocks dmDeadBids).liveCallOffsets →
        (r.kind = .call26 ∨ r.kind = .jump26) → ∀ t, r.target = t →
        pl.veneerAt polyDecoderDecodedMsgAtom.id r.offset = none :=
      fun r _ hlive _ _ _ => hpl.ven_decoded_msg r.offset (dmLiveCallOffsets_subset r.offset hlive)
    refine calleeAbiEnvOn_ofList fun i P hget => ?_
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
        (fun _ ⟨pa, sa, h⟩ => ⟨_, h, {}, hmcs_alloc, D.A.alloc_ok pa sa⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
        (fun _ ⟨ptr, req, pa, sa, h⟩ => ⟨_, h, {}, hmcs_free, D.A.dealloc_noRefund_ok ptr req pa sa⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
        (fun _ h => ⟨_, h, {}, Nat.zero_le _, D.shim_ok⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_data
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_data
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
        (fun _ ⟨dq, bs, h⟩ => ⟨_, h, {}, Nat.zero_le _, D.memcpy_ok dq bs⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_data
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
        (fun _ ⟨coeffsPtr, p, x, pa, sa, h⟩ => ⟨_, h, {}, hmcs_eval, heval coeffsPtr p x pa sa⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
        (fun _ ⟨outPtr, ptsPtr, pts, pa, sa, h⟩ => ⟨_, h, {}, hmcs_prep, hprep outPtr ptsPtr pts pa sa⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
        (fun _ ⟨workPtr, ptsPtr, pts, k, hk, h⟩ => ⟨_, h, {}, hmcs_comp, hcomp workPtr ptsPtr pts k hk⟩)
    · simp at hget
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_deadBlocks
    polyDecoderDecodedMsgAtom spqrPolyDecodedMsgMachCFG spqrPolyDecodedMsgHints spqrPolyDecodedMsgIR
    dmDeadBids (dmCallees D.A dqDec prepSN compSN evalSN cpuInv)
    (dmCoreSpec D.A selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail totalPhys totalSlots mcs cpuInv)
    1 0 mcs hcode spqrPolyDecodedMsg_decompiled spqrPolyDecodedMsg_all64 rfl rfl rfl
    (by dsimp [dmCoreSpec]; rfl) {} hcenv
    (irFnOkWith_abiSret1 fun ab sretW selfW hab => ?_) (by decide)
    (VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  refine VDec.IR.IRReaches.change_tailPost_of_noTailCall
    (tailPost1 := fun rv => abiCallPostSret (dmCoreSpec D.A selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail totalPhys totalSlots mcs cpuInv)
      [.i64 sretW, .i64 selfW] 0 rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0)
    (by decide) ?_
  dsimp only [dmCoreSpec]
  ir_pure_left ⟨hself_eq, hsret_eq, hmsg, hwf, hreq, hself_al, hsret_al, hsret_bnd, hphys, hslots⟩
  subst selfW sretW
  have ha0_bnd : (ab 0).toNat + 588 ≤ 2 ^ 64 := by
    have h0 := hab 0 588 rfl
    exact Nat.le_trans h0.2 (by decide)
  let a0 := ab 0
  have ha0_uninit : VDec.IR.allocasUninit ab dmIR.allocas 0 = ptsToUninit a0 588 := by
    simp [VDec.IR.allocasUninit, dmIR_allocas, a0, sepConj_emp]
  change IRReaches dmIR _ ab (fun rv => abiCallPostSret (dmCoreSpec D.A selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail totalPhys totalSlots mcs cpuInv)
    [.i64 sretPtr, .i64 selfPtr] 0 rv ∗ VDec.IR.allocasUninit ab dmIR.allocas 0) 0 _
    (_ ∗ VDec.IR.allocasUninit ab dmIR.allocas 0)
  ir_sep_rw [ha0_uninit]
  -- Unpack `PolyDecoderOwn`
  unfold PolyDecoderOwn
  ir_exists pad
  ir_pure_left ⟨hself_bnd, h16, hpts64, hpad7⟩
  have hrepack_dec :
      (SortedSetSliceOwn D.A.Block selfPtr dqDec dec.pts ∗
        ptsToU64 (selfPtr + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (selfPtr + 0x188#64) dqDec (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo (selfPtr + 0x189#64) dqDec pad) ⊢ PolyDecoderOwn D.A.Block selfPtr dqDec dec := by
    unfold PolyDecoderOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    exact pure_sepConj_intro_left ⟨hself_bnd, h16, hpts64, hpad7⟩ Entails.rfl
  -- Step `blk 0`: load `dec.isComplete`
  ir_enter; ir_steps
  cases hcomp_b : dec.isComplete
  · -- `dec.isComplete = false` -> `blk 2`
    simp only [hcomp_b, Bool.false_eq_true, ↓reduceIte] at hrepack_dec ⊢
    ir_branch_nat hbr0
    -- `blk 2`: store `sretPtr` at `a0 + 52`, shim + alloc 256B `pvPtr`
    ir_enter
    have ha0_sp1 : ptsToUninit a0 588 =
        (ptsToUninit a0 28 ∗ ptsToUninit (a0 + 28#64) 8 ∗ ptsToUninit (a0 + 36#64) 16 ∗
          ptsToUninit (a0 + 52#64) 8 ∗ ptsToUninit (a0 + 60#64) 16 ∗ ptsToUninit (a0 + 76#64) 8 ∗
          ptsToUninit (a0 + 84#64) 504) := by
      rw [show (588 : Nat) = 28 + (8 + (16 + (8 + (16 + (8 + 504))))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        show a0 + BitVec.ofNat 64 28 = a0 + 28#64 from rfl,
        show a0 + 28#64 + BitVec.ofNat 64 8 = a0 + 36#64 by rw [BitVec.add_assoc]; rfl,
        show a0 + 36#64 + BitVec.ofNat 64 16 = a0 + 52#64 by rw [BitVec.add_assoc]; rfl,
        show a0 + 52#64 + BitVec.ofNat 64 8 = a0 + 60#64 by rw [BitVec.add_assoc]; rfl,
        show a0 + 60#64 + BitVec.ofNat 64 16 = a0 + 76#64 by rw [BitVec.add_assoc]; rfl,
        show a0 + 76#64 + BitVec.ofNat 64 8 = a0 + 84#64 by rw [BitVec.add_assoc]; rfl]
    ir_sep_rw [ha0_sp1]
    ir_steps
    ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    ir_steps
    ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots physAvail slotsAvail D.A.allocStackNeed)) with pvPtr
    swap
    · exact ⟨by decide, by simpa using hmax256, by decide, by decide, by simpa using Nat.le_trans hphys_pv hphys, by simpa using Nat.le_trans hslots_pv hslots⟩
    ir_pure_left ⟨hpv_ne, hpv_al, hpv_va, hpv_bnd⟩
    have hpv_bnd256 : pvPtr.toNat + 256 ≤ 2 ^ 64 := by simpa using hpv_bnd
    ir_steps
    constructor
    · intro h0; simp only [beq_iff_eq] at h0; exact absurd h0 hpv_ne
    · intro _
      -- `blk 3`: load `ptsNeeded`, init `a0 + 60..84` and `a0 + 28`, jump to `blk 4`
      ir_enter; ir_steps
      have hmax := D.A.maxReq_le
      have hpn_lt63 : dec.ptsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
      rw [lsr4_ofNat64 hpts64, and15_ofNat64 hpts64]
      -- Convert `SortedSetSliceOwn` to `SortedSetSliceWithPtrs`
      ir_sep_rw [sortedSetSliceOwn_to_withPtrs D.A.Block dqDec dec.pts selfPtr]
      ir_exists bps; ir_pure_left hbps_len
      have hbps16 : bps.length = 16 := hbps_len.trans h16
      have hcol := collectPointsVecs_eq_ok dec 16 0 false [] (by omega)
      -- Call `ir_scan_from_4`!
      set pa1 := physAvail - D.A.allocPhys 256
      set sa1 := slotsAvail - D.A.allocSlots 256
      refine VDec.IR.IRReaches.conseq (by
          rw [show (BitVec.zeroExtend 64 0x100#32).toNat = 256 by decide]
          sep_perm)
        (ir_scan_from_4 D.A dqDec prepSN compSN evalSN cpuInv ab _ selfPtr sretPtr pvPtr dec bps pa1 sa1 _
          h16 hbps16 hself_bnd hsret_bnd hpv_ne hpv_bnd256 hpn_lt63 ?_ ?_)
      · -- `retNone = true`: `optMsg = none`
        intro hfst_t
        have hopt_none : optMsg = none := by
          unfold PolyDecoder.decodedMessage at hmsg; rw [h16] at hmsg
          simp only [hcomp_b, Bool.false_eq_true, ↓reduceIte] at hmsg
          rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
          rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pvs⟩
          rw [hp] at hfst_t hmsg; dsimp only at hfst_t hmsg
          subst hfst_t; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
          exact hmsg.symm
        subst hopt_none
        have hhm := D.A.Heap_mono (pa := pa1) (pa' := physAvail - totalPhys) (sa := sa1) (sa' := slotsAvail - totalSlots)
          (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
        dsimp [abiCallPostSret, dmCoreSpec]
        sep_rw [sortedSetSliceWithPtrs_to_own D.A.Block dqDec dec.pts bps selfPtr hbps_len, hrepack_dec, hhm]
        sep_perm
      · -- `retNone = false`: `blk 16` init 16 `OptPolyOwn none` slots -> `blk 17..23` alloc `out` -> `blk 71` or `blk 24`!
        intro hfst_f
        obtain ⟨hge_all, hpv_list⟩ := collectPointsVecsPure_false_spec h16 16 0 [] rfl hfst_f
        ir_enter
        -- Split `ptsToUninit (a0 + 84#64) 504` into 16 slots of 8+16 + `ptsToUninit (a0 + 468#64) 120`!
        have ha84_sp : ptsToUninit (a0 + 84#64) 504 =
            ((ptsToUninit (a0 + 84#64) 8 ∗ ptsToUninit (a0 + 92#64) 16) ∗
              (ptsToUninit (a0 + 108#64) 8 ∗ ptsToUninit (a0 + 116#64) 16) ∗
              (ptsToUninit (a0 + 132#64) 8 ∗ ptsToUninit (a0 + 140#64) 16) ∗
              (ptsToUninit (a0 + 156#64) 8 ∗ ptsToUninit (a0 + 164#64) 16) ∗
              (ptsToUninit (a0 + 180#64) 8 ∗ ptsToUninit (a0 + 188#64) 16) ∗
              (ptsToUninit (a0 + 204#64) 8 ∗ ptsToUninit (a0 + 212#64) 16) ∗
              (ptsToUninit (a0 + 228#64) 8 ∗ ptsToUninit (a0 + 236#64) 16) ∗
              (ptsToUninit (a0 + 252#64) 8 ∗ ptsToUninit (a0 + 260#64) 16) ∗
              (ptsToUninit (a0 + 276#64) 8 ∗ ptsToUninit (a0 + 284#64) 16) ∗
              (ptsToUninit (a0 + 300#64) 8 ∗ ptsToUninit (a0 + 308#64) 16) ∗
              (ptsToUninit (a0 + 324#64) 8 ∗ ptsToUninit (a0 + 332#64) 16) ∗
              (ptsToUninit (a0 + 348#64) 8 ∗ ptsToUninit (a0 + 356#64) 16) ∗
              (ptsToUninit (a0 + 372#64) 8 ∗ ptsToUninit (a0 + 380#64) 16) ∗
              (ptsToUninit (a0 + 396#64) 8 ∗ ptsToUninit (a0 + 404#64) 16) ∗
              (ptsToUninit (a0 + 420#64) 8 ∗ ptsToUninit (a0 + 428#64) 16) ∗
              (ptsToUninit (a0 + 444#64) 8 ∗ ptsToUninit (a0 + 452#64) 16) ∗
              ptsToUninit (a0 + 468#64) 120) := by
          have hstep (off rest : Nat) (h : 24 + rest ≤ 2 ^ 64) :
              ptsToUninit (a0 + BitVec.ofNat 64 off) (24 + rest) =
              ((ptsToUninit (a0 + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (a0 + BitVec.ofNat 64 (off + 8)) 16) ∗
                ptsToUninit (a0 + BitVec.ofNat 64 (off + 24)) rest) := by
            rw [ptsToUninit_add h, show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide),
              bv_add_ofNat_add, bv_add_ofNat_add]
          rw [show ptsToUninit (a0 + 84#64) 504 = ptsToUninit (a0 + BitVec.ofNat 64 84) (24 + 480) from rfl,
            hstep 84 480 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (84 + 24)) 480 = ptsToUninit (a0 + BitVec.ofNat 64 108) (24 + 456) from rfl,
            hstep 108 456 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (108 + 24)) 456 = ptsToUninit (a0 + BitVec.ofNat 64 132) (24 + 432) from rfl,
            hstep 132 432 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (132 + 24)) 432 = ptsToUninit (a0 + BitVec.ofNat 64 156) (24 + 408) from rfl,
            hstep 156 408 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (156 + 24)) 408 = ptsToUninit (a0 + BitVec.ofNat 64 180) (24 + 384) from rfl,
            hstep 180 384 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (180 + 24)) 384 = ptsToUninit (a0 + BitVec.ofNat 64 204) (24 + 360) from rfl,
            hstep 204 360 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (204 + 24)) 360 = ptsToUninit (a0 + BitVec.ofNat 64 228) (24 + 336) from rfl,
            hstep 228 336 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (228 + 24)) 336 = ptsToUninit (a0 + BitVec.ofNat 64 252) (24 + 312) from rfl,
            hstep 252 312 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (252 + 24)) 312 = ptsToUninit (a0 + BitVec.ofNat 64 276) (24 + 288) from rfl,
            hstep 276 288 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (276 + 24)) 288 = ptsToUninit (a0 + BitVec.ofNat 64 300) (24 + 264) from rfl,
            hstep 300 264 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (300 + 24)) 264 = ptsToUninit (a0 + BitVec.ofNat 64 324) (24 + 240) from rfl,
            hstep 324 240 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (324 + 24)) 240 = ptsToUninit (a0 + BitVec.ofNat 64 348) (24 + 216) from rfl,
            hstep 348 216 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (348 + 24)) 216 = ptsToUninit (a0 + BitVec.ofNat 64 372) (24 + 192) from rfl,
            hstep 372 192 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (372 + 24)) 192 = ptsToUninit (a0 + BitVec.ofNat 64 396) (24 + 168) from rfl,
            hstep 396 168 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (396 + 24)) 168 = ptsToUninit (a0 + BitVec.ofNat 64 420) (24 + 144) from rfl,
            hstep 420 144 (by decide),
            show ptsToUninit (a0 + BitVec.ofNat 64 (420 + 24)) 144 = ptsToUninit (a0 + BitVec.ofNat 64 444) (24 + 120) from rfl,
            hstep 444 120 (by decide)]
        ir_sep_rw [ha84_sp]
        ir_steps
        -- Fold 16 initialized slots into `OptPolySliceOwn D.A.Block (a0 + 84#64) (List.replicate 16 none)`!
        have hfold16 :
            ((ptsToU64 (a0 + 84#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 92#64) 16) ∗
              (ptsToU64 (a0 + 108#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 116#64) 16) ∗
              (ptsToU64 (a0 + 132#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 140#64) 16) ∗
              (ptsToU64 (a0 + 156#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 164#64) 16) ∗
              (ptsToU64 (a0 + 180#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 188#64) 16) ∗
              (ptsToU64 (a0 + 204#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 212#64) 16) ∗
              (ptsToU64 (a0 + 228#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 236#64) 16) ∗
              (ptsToU64 (a0 + 252#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 260#64) 16) ∗
              (ptsToU64 (a0 + 276#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 284#64) 16) ∗
              (ptsToU64 (a0 + 300#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 308#64) 16) ∗
              (ptsToU64 (a0 + 324#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 332#64) 16) ∗
              (ptsToU64 (a0 + 348#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 356#64) 16) ∗
              (ptsToU64 (a0 + 372#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 380#64) 16) ∗
              (ptsToU64 (a0 + 396#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 404#64) 16) ∗
              (ptsToU64 (a0 + 420#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 428#64) 16) ∗
              (ptsToU64 (a0 + 444#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 452#64) 16)) ⊢
            OptPolySliceOwn D.A.Block (a0 + 84#64) (List.replicate 16 none) := by
          have hnil : emp = OptPolySliceOwn D.A.Block (a0 + BitVec.ofNat 64 468) (List.replicate 0 none) := rfl
          have hstep (k off : Nat) (h : off + (k + 1) * 24 ≤ 588) :
              ((ptsToU64 (a0 + BitVec.ofNat 64 off) .full 0xffffffffffffffff#64 ∗
                ptsToUninit (a0 + BitVec.ofNat 64 (off + 8)) 16) ∗
                OptPolySliceOwn D.A.Block (a0 + BitVec.ofNat 64 (off + 24)) (List.replicate k none)) ⊢
              OptPolySliceOwn D.A.Block (a0 + BitVec.ofNat 64 off) (List.replicate (k + 1) none) := by
            refine Entails.trans (by rw [show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord by decide]; sep_perm)
              (init_optPolySlice_none a0 ha0_bnd k off h)
          have h0 : (ptsToU64 (a0 + 444#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 452#64) 16) ⊢
              OptPolySliceOwn D.A.Block (a0 + 444#64) (List.replicate 1 none) :=
            Entails.trans (Entails.of_eq (sepConj_emp _).symm) (hstep 0 444 (by decide))
          have h1 := Entails.trans (sepConj_mono_right _ h0) (hstep 1 420 (by decide))
          have h2 := Entails.trans (sepConj_mono_right _ h1) (hstep 2 396 (by decide))
          have h3 := Entails.trans (sepConj_mono_right _ h2) (hstep 3 372 (by decide))
          have h4 := Entails.trans (sepConj_mono_right _ h3) (hstep 4 348 (by decide))
          have h5 := Entails.trans (sepConj_mono_right _ h4) (hstep 5 324 (by decide))
          have h6 := Entails.trans (sepConj_mono_right _ h5) (hstep 6 300 (by decide))
          have h7 := Entails.trans (sepConj_mono_right _ h6) (hstep 7 276 (by decide))
          have h8 := Entails.trans (sepConj_mono_right _ h7) (hstep 8 252 (by decide))
          have h9 := Entails.trans (sepConj_mono_right _ h8) (hstep 9 228 (by decide))
          have h10 := Entails.trans (sepConj_mono_right _ h9) (hstep 10 204 (by decide))
          have h11 := Entails.trans (sepConj_mono_right _ h10) (hstep 11 180 (by decide))
          have h12 := Entails.trans (sepConj_mono_right _ h11) (hstep 12 156 (by decide))
          have h13 := Entails.trans (sepConj_mono_right _ h12) (hstep 13 132 (by decide))
          have h14 := Entails.trans (sepConj_mono_right _ h13) (hstep 14 108 (by decide))
          exact Entails.trans (sepConj_mono_right _ h14) (hstep 15 84 (by decide))
        have hbit63_pn : (BitVec.ofNat 64 dec.ptsNeeded).getLsbD 63 = false := by
          rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_decide_div_mod_eq]; omega
        constructor
        · intro h; rw [hbit63_pn] at h; exact Bool.noConfusion h
        · intro _
          ir_sep_rw [hfold16]
          -- `blk 17`: `2 * ptsNeeded < 2^63`
          ir_enter
          have hshl1_pn : (BitVec.ofNat 64 dec.ptsNeeded) <<< 1 = BitVec.ofNat 64 (2 * dec.ptsNeeded) :=
            shl1_ofNat64 (by dsimp [MAX_MALLOC_REQ] at hmax; omega)
          have h2pn_lt63 : 2 * dec.ptsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
          have hbit63_2pn : (BitVec.ofNat 64 (2 * dec.ptsNeeded)).getLsbD 63 = false := by
            rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_decide_div_mod_eq]; omega
          rw [hshl1_pn]
          constructor
          · intro _
            -- `blk 19`: branch on `2 * ptsNeeded == 0`
            ir_enter
            have ha468_sp : ptsToUninit (a0 + 468#64) 120 =
                (ptsToUninit (a0 + 588#64 + 0xffffffffffffff88#64) 16 ∗
                  ptsToUninit (a0 + 588#64 + 0xffffffffffffff98#64) 8 ∗
                  ptsToUninit (a0 + 492#64) 96) := by
              rw [show (120 : Nat) = 16 + (8 + 96) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                show a0 + 588#64 + 0xffffffffffffff88#64 = a0 + 468#64 by rw [BitVec.add_assoc]; rfl,
                show a0 + 588#64 + 0xffffffffffffff98#64 = a0 + 468#64 + BitVec.ofNat 64 16 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
                show a0 + 468#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = a0 + 492#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
            by_cases hpn0 : dec.ptsNeeded = 0
            · -- `dec.ptsNeeded = 0`: `blk 19 -> blk 22 -> blk 23 -> blk 71 -> ir_exit_from_72`!
              simp only [hpn0, Nat.mul_zero]
              ir_branch_nat hbr19
              ir_enter
              ir_enter; ir_sep_rw [ha468_sp]; ir_steps
              ir_branch_nat hbr23
              -- `blk 71`: copy `(0, 1#64, 0)` from `a0 + 468..492` to `sretPtr`, jump to `blk 72`!
              ir_enter
              have ha468_eq : a0 + 588#64 + 0xffffffffffffff88#64 = a0 + 468#64 := by rw [BitVec.add_assoc]; rfl
              have ha484_eq : a0 + 588#64 + 0xffffffffffffff98#64 = a0 + 484#64 := by rw [BitVec.add_assoc]; rfl
              have hout0_pair :
                  (ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full 0#64 ∗
                    ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64 + 8#64) .full 1#64) =
                  ptsTo (a0 + 468#64) .full (leBytes64 0#64 ++ leBytes64 1#64) := by
                rw [ha468_eq, ← ptsTo_u64_pair_to_ptsTo16]
              have hsret_sp : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
                rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide), show sretPtr + BitVec.ofNat 64 16 = sretPtr + 16#64 from rfl]
              ir_sep_rw [hout0_pair, hsret_sp]
              ir_steps
              have hsret_w128 : ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0)) =
                  (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64) := by
                rw [word128_of_pair64, ptsTo_u64_pair_to_ptsTo16]
              ir_sep_rw [hsret_w128]
              have hopt_empty : optMsg = some [] := by
                unfold PolyDecoder.decodedMessage at hmsg; rw [h16] at hmsg
                simp only [hcomp_b, Bool.false_eq_true, ↓reduceIte] at hmsg
                rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
                rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pvs⟩
                rw [hp] at hfst_f hmsg; dsimp only at hfst_f hmsg
                subst hfst_f; simp only [Bool.false_eq_true, ↓reduceIte, hpn0, PolyDecoder.decodedMessageLoop,
                  show ¬ (0 * 2 > USIZE_MAX) by decide, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
                exact hmsg.symm
              subst hopt_empty
              have hfold_empty :
                  (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗ ptsToU64 (sretPtr + 16#64) .full 0#64) ⊢
                  SpqrOptByteVecOwn D.A.Block sretPtr .full (some []) := by
                unfold SpqrOptByteVecOwn SpqrByteVecOwn
                refine Entails.trans ?_ (sepExists_intro _ 0)
                refine Entails.trans ?_ (sepExists_intro _ 1#64)
                refine pure_sepConj_intro_left ⟨hsret_bnd, by decide, by decide, by decide, by decide⟩ ?_
                simp; sep_perm
              have ha0_60 : (ptsToUninit a0 28 ∗ ptsToU64 (a0 + 28#64) .full 0#64 ∗
                  ptsToUninit (a0 + 36#64) 16 ∗ ptsToU64 (a0 + 52#64) .full sretPtr) ⊢ |==> ptsToUninit a0 60 := by
                refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                  (Entails.trans (sepConj_mono_right _ (ptsToU64_to_uninit _ _)) (bupd_frame_l _ _))) (bupd_sepConj _ _)))
                  (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
                rw [← sepConj_assoc, ← sepConj_assoc,
                  show a0 + 28#64 = a0 + BitVec.ofNat 64 28 from rfl, ← ptsToUninit_add (by decide : 28 + 8 ≤ 2 ^ 64),
                  show a0 + 36#64 = a0 + BitVec.ofNat 64 36 from rfl, ← ptsToUninit_add (by decide : 36 + 16 ≤ 2 ^ 64),
                  show a0 + 52#64 = a0 + BitVec.ofNat 64 52 from rfl, ← ptsToUninit_add (by decide : 52 + 8 ≤ 2 ^ 64)]
                exact Entails.rfl
              have ha468_120 : (ptsTo (a0 + 468#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
                  ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full 0#64 ∗ ptsToUninit (a0 + 492#64) 96) ⊢
                  |==> ptsToUninit (a0 + 468#64) 120 := by
                have h1 : ptsTo (a0 + 468#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ⊢ |==> ptsToUninit (a0 + 468#64) 16 := by
                  simpa [leBytes64] using ptsTo_uninit_of_full (a0 + 468#64) (leBytes64 0#64 ++ leBytes64 1#64)
                have h2 : ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full 0#64 ⊢ |==> ptsToUninit (a0 + 484#64) 8 := by
                  rw [ha484_eq]; exact ptsToU64_to_uninit _ _
                refine Entails.trans (sepConj_mono h1 (Entails.trans (sepConj_mono_left _ h2) (bupd_frame_r _ _)))
                  (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                rw [← sepConj_assoc,
                  show a0 + 484#64 = (a0 + 468#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
                  show a0 + 492#64 = (a0 + 468#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 24 + 96 ≤ 2 ^ 64)]
                exact Entails.rfl
              have hslot0_u : (ptsToU64 (a0 + 76#64) .full 16#64 ∗ OptPolyOwn D.A.Block (a0 + 84#64) none) ⊢
                  |==> ptsToUninit (a0 + 76#64) 32 := by
                unfold OptPolyOwn
                refine Entails.trans (sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _)) ?_
                refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                  (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)))
                  (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                rw [← sepConj_assoc,
                  show a0 + 84#64 = (a0 + 76#64) + BitVec.ofNat 64 8 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
                  show a0 + 76#64 + BitVec.ofNat 64 8 + 8#64 = (a0 + 76#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)]
                exact Entails.rfl
              have hpolys15_ready : OptPolySliceOwn D.A.Block (a0 + 84#64 + 24#64) (List.replicate 15 none) ⊢
                  |==> OptPolySliceReady D.A.Block (a0 + 108#64) 15 := by
                simpa [show a0 + 84#64 + 24#64 = a0 + 108#64 by rw [BitVec.add_assoc]; rfl] using
                  optPolySliceOwn_to_ready_gen D.A.Block (List.replicate 15 none) (a0 + 84#64 + 24#64)
              have hpv_u : PtRefSliceOwn pvPtr ((List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)) ⊢
                  |==> ptsToUninit pvPtr 256 := by
                have h := ptRefSliceOwn_to_uninit pvPtr ((List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k))
                  (by rw [List.length_map, List.length_range]; decide)
                rw [List.length_map, List.length_range] at h
                exact h
              have hrep16 : OptPolySliceOwn D.A.Block (a0 + 84#64) (List.replicate 16 none) =
                  (OptPolyOwn D.A.Block (a0 + 84#64) none ∗
                    OptPolySliceOwn D.A.Block (a0 + 84#64 + 24#64) (List.replicate 15 none)) := by
                rw [show List.replicate 16 (none : Option Poly) = none :: List.replicate 15 none from rfl]; rfl
              ir_sep_rw [hrep16]
              ir_sep_rw [hfold_empty, ha0_60, ha468_120, hslot0_u, hpolys15_ready, hpv_u]
              have hhm := D.A.Heap_mono (pa := pa1) (pa' := physAvail - totalPhys) (sa := sa1) (sa' := slotsAvail - totalSlots)
                (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
              have hrepack_dec0 := hrepack_dec
              rw [hpn0] at hrepack_dec0
              exact VDec.IR.IRReaches.conseq (by sep_perm)
                (ir_exit_from_72 D.A dqDec prepSN compSN evalSN cpuInv ab _ pvPtr pa1 sa1 _ hpv_ne (by
                  dsimp [abiCallPostSret, dmCoreSpec]
                  sep_rw [sortedSetSliceWithPtrs_to_own D.A.Block dqDec dec.pts bps selfPtr hbps_len, hrepack_dec0, hhm]
                  sep_perm))
            · -- `1 ≤ dec.ptsNeeded`: `blk 19 -> blk 20` (alloc `out`) -> `blk 23 -> blk 24 -> ir_main_loop_from_26`!
              have hpn1 : 1 ≤ dec.ptsNeeded := by omega
              constructor
              · intro h0; exfalso; simp only [beq_iff_eq] at h0; have := congrArg BitVec.toNat h0; simp at this; omega
              · intro _
                -- `blk 20`: shim + alloc `2 * dec.ptsNeeded` bytes -> `outPtr`
                ir_enter
                ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                ir_steps
                ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots pa1 sa1 D.A.allocStackNeed)) with outPtr
                swap
                · refine ⟨by simp; omega, by simp; omega, by decide, by simp; omega, ?_, ?_⟩
                  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)]; dsimp [pa1]; omega
                  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)]; dsimp [sa1]; omega
                ir_pure_left ⟨hout_ne, hout_al, hout_va, hout_bnd⟩
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)] at hout_va hout_bnd ⊢
                ir_steps
                constructor
                · intro _
                  -- `blk 23`: store `out` header at `a0 + 468..492`, check `ptsNeeded == 0` (false!) -> `blk 24`
                  ir_enter; ir_sep_rw [ha468_sp]; ir_steps
                  constructor
                  · intro h0; exfalso; simp only [beq_iff_eq] at h0; have := congrArg BitVec.toNat h0; simp at this; omega
                  · intro _
                    -- `blk 24 -> blk 26`: enter `ir_main_loop_from_26`!
                    ir_enter
                    -- Extract `optMsg = some outFin` and `decodedMessageLoop = .ok (pFin, outFin)`!
                    obtain ⟨outFin, hopt_some, hloop_ok⟩ : ∃ outFin, optMsg = some outFin ∧
                        ∃ pFin, dec.decodedMessageLoop (expectedPointsVecs dec 0 16) 0 dec.ptsNeeded (List.replicate 16 none) [] = .ok (pFin, outFin) := by
                      unfold PolyDecoder.decodedMessage at hmsg; rw [h16] at hmsg
                      simp only [hcomp_b, Bool.false_eq_true, ↓reduceIte] at hmsg
                      rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
                      rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pvs⟩
                      rw [hp] at hfst_f hpv_list hmsg; dsimp only at hfst_f hpv_list hmsg
                      subst hfst_f; rw [hpv_list] at hmsg
                      have hno_ov : ¬ (dec.ptsNeeded * 2 > USIZE_MAX) := by
                        dsimp [USIZE_MAX, MAX_MALLOC_REQ] at hmax ⊢; omega
                      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, hno_ov] at hmsg
                      cases hml : dec.decodedMessageLoop (expectedPointsVecs dec 0 16) 0 dec.ptsNeeded (List.replicate 16 none) [] with
                      | error e => rw [hml] at hmsg; simp at hmsg
                      | ok res =>
                        rw [hml] at hmsg; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hmsg
                        exact ⟨res.2, hmsg.symm, res.1, rfl⟩
                    subst hopt_some
                    have hmax8 : 8 ≤ D.A.maxReq := by omega
                    have hpa_f := hphys_full hpn1
                    have hsa_f := hslots_full hpn1
                    have ha468_eq : a0 + 588#64 + 0xffffffffffffff88#64 = a0 + 468#64 := by rw [BitVec.add_assoc]; rfl
                    have ha476_eq : a0 + 588#64 + 0xffffffffffffff88#64 + 8#64 = a0 + 476#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
                    have ha484_eq : a0 + 588#64 + 0xffffffffffffff98#64 = a0 + 484#64 := by rw [BitVec.add_assoc]; rfl
                    ir_sep_rw [show ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) =
                        ptsToU64 (a0 + 468#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) by rw [ha468_eq],
                      show ptsToU64 (a0 + 588#64 + 0xffffffffffffff88#64 + 8#64) .full outPtr =
                        ptsToU64 (a0 + 476#64) .full outPtr by rw [ha476_eq],
                      show ptsToU64 (a0 + 588#64 + 0xffffffffffffff98#64) .full 0#64 =
                        ptsToU64 (a0 + 484#64) .full 0#64 by rw [ha484_eq]]
                    exact VDec.IR.IRReaches.conseq (by sep_perm)
                      (ir_main_loop_from_26 D.A dqDec prepSN compSN evalSN cpuInv ab _ selfPtr sretPtr pvPtr outPtr
                        dec bps (expectedPointsVecs dec 0 16) outFin
                        interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
                        (pa1 - D.A.allocPhys (2 * dec.ptsNeeded)) (sa1 - D.A.allocSlots (2 * dec.ptsNeeded)) _
                        h16 hbps16 hwf hreq hself_bnd hsret_bnd ha0_bnd hpv_ne hpv_bnd256 hout_ne hout_bnd rfl
                        (fun k hk => hge_all k (Nat.zero_le k) hk)
                        hmax_nec hinterp_p hinterp_s heval_need_p heval_cost_p heval_cost_s hpn1 hmax8
                        (by dsimp [pa1]; omega) (by dsimp [sa1]; omega) hloop_ok
                        (fun paFin saFin hpaFin hsaFin => by
                          have hhm := D.A.Heap_mono (pa := paFin) (pa' := physAvail - totalPhys)
                            (sa := saFin) (sa' := slotsAvail - totalSlots)
                            (by dsimp [pa1] at hpaFin; omega) (by dsimp [sa1] at hsaFin; omega)
                          dsimp [abiCallPostSret, dmCoreSpec]
                          sep_rw [sortedSetSliceWithPtrs_to_own D.A.Block dqDec dec.pts bps selfPtr hbps_len, hrepack_dec, hhm]
                          sep_perm))
                · intro h0; exfalso; simp at h0; exact hout_ne h0
          · intro h; rw [hbit63_2pn] at h; exact Bool.noConfusion h
  · -- `dec.isComplete = true`: immediate `None` return (`blk 0 -> blk 1 -> blk 15`)
    simp only [hcomp_b, ↓reduceIte] at hrepack_dec ⊢
    ir_branch_nat hbr0
    have hopt_none : optMsg = none := by
      unfold PolyDecoder.decodedMessage at hmsg
      simp only [hcomp_b, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
      exact hmsg.symm
    subst hopt_none
    have hsret_sp : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
      rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide), show sretPtr + BitVec.ofNat 64 8 = sretPtr + 8#64 from rfl]
    ir_sep_rw [hsret_sp]
    ir_enter; ir_steps
    ir_materialize_uninit (sretPtr + 8#64) tail htail
    have hnone : (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗ ptsTo (sretPtr + 8#64) .full tail) ⊢
        SpqrOptByteVecOwn D.A.Block sretPtr .full none := by
      unfold SpqrOptByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨hsret_bnd, htail⟩ ?_
      rw [show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord by decide]; exact Entails.rfl
    have hhm := D.A.Heap_mono (pa := physAvail) (pa' := physAvail - totalPhys)
      (sa := slotsAvail) (sa' := slotsAvail - totalSlots) (Nat.sub_le _ _) (Nat.sub_le _ _)
    ir_sep_rw [hnone, hrepack_dec, hhm]
    ir_enter
    dsimp [abiCallPostSret, dmCoreSpec]
    rw [ha0_uninit]; sep_perm

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgVDec
