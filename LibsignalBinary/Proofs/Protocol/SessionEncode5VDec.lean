/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5b -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.High.Fuse
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.SessionRecordSerDecomp
import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionEncode2
import LibsignalBinary.Proofs.Protocol.SessionEncode4

/-!
# `SessionRecord::serialize` (`P060`) VDec Proof (`Protocol.SessionEncode5VDec`)

Proves `session_record_serialize_exact_gen_vdec_ok` against `GeneratedLean.VDec.SessionRecordSerDecomp`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5VDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk addPState subPState
  CodeAtomLoaded emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepExists sepExists_intro sepExists_elim sepImp_mp
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open VDec.High (
  fuse_add_EQ fuse_add_NE fuse_add_CS fuse_add_CC
  fuse_sub_EQ fuse_sub_NE fuse_sub_CC fuse_sub_LS fuse_sub_HI
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolSessionSerializeCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
  ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecVecU8ClonePhysCost vecVecU8CloneSlotsCost vecVecU8CloneSpec vec_vec_u8_clone_atom_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds nestedMsgFieldLen bv_ofNat_add hw_varint_raw ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  sessionStructureEncodedLen sessionStructureEncodedLenSpec session_structure_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  memcpy_in_rt ptsToU64_pair_eq ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Protocol.SessionClone (
  sessionStructureCloneAtom sessionStructureCloneCostSpec
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeDelimited encodeSessionStructure encodePrevSessions encodeRecordStructure sessEnc
  encodeVarint_length encodeDelimited_length
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  encodeSessionStructure_length VecCapFacts
  vecU8CapOwn_drop_pure vecU8CapOwn_close_byte vecU8CapOwn_drop_copy vecU8CapOwn_close_slice
  VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest rustVec_repack
)
open LibsignalBinary.Proofs.Protocol.SessionEncode4 (session_structure_encode_raw_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeAtom prevBodySum currSessionFieldLen encodeRecordStructure_length
  SessionRecordSerializeBounded outVecPhysCost outVecSlotsCost sessionRecordSerializeStackNeed
  sub_one_ofNat64 mul24_shift_eq sub24_mul_succ
  freeNoRefundSpec dealloc_no_refund_ok uninit_of_vecHdr24
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5b (
  optSessCost sessionStructureOwn_reloc_split rustVecVecU8Own_slice_split
  VecVecU8Open VecVecU8OpenRest rustVecVecU8Own_to_open
)
open GeneratedLean.VDec.SessionRecordSerDecomp (
  sessionRecordSerMachCFG sessionRecordSerHints sessionRecordSerIR
  sessionRecordSer_decompiled sessionRecordSer_all64
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallSpec abiCallPostSret calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  irFnOkWith_abiSret1 liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. Callee Environment (`srCallees`) & `srCostSpec` -/

public abbrev srPhysNeed (ssPhys : ProtoSessionData → Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : Nat :=
  optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
    outVecPhysCost (encodeRecordStructure prev curr).length

public abbrev srSlotsNeed (ssSlots : ProtoSessionData → Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : Nat :=
  optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
    outVecSlotsCost (encodeRecordStructure prev curr).length

@[expose] public def srCostSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (chainStack : Nat := 208) : AbiSpec where
  stackNeed := sessionRecordSerializeStackNeed m chainStack
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      SessionRecordSerializeBounded prev curr ∧
      srPhysNeed ssPhys prev curr ≤ physAvail ∧ srSlotsNeed ssSlots prev curr ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - srPhysNeed ssPhys prev curr) (slotsAvail - srSlotsNeed ssSlots prev curr)

private def srCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (dqRec : Dfrac) (chainStack : Nat := 208) : CalleeEnv :=
  calleeEnvOfList pl sessionRecordSerMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr req pa sa,
      s = abiCallSpec 3 0 (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ selfPtr sd pa sa,
      s = abiCallSpec 1 0 (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed),
    fun s => ∃ val vecPtr bufPtr cap bs,
      s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun _ => False,
    fun s => ∃ selfPtr vecPtr bufPtr dq sd cap bs,
      s = abiCallSpec 2 1
        (SessionEncode4.sessionStructureEncodeRawU32Spec m.Block selfPtr vecPtr bufPtr dq sd cap bs),
    fun s => ∃ sretPtr srcPtr sd pa sa,
      s = abiCallSpec 2 1 (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
        sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack),
    fun s => ∃ ptr dq sd, s = abiCallSpec 1 1 (sessionStructureEncodedLenSpec m.Block ptr dq sd),
    fun s => ∃ outPtr srcBufPtr vecs pa sa,
      s = abiCallSpec 3 1
        (vecVecU8CloneSpec m.Heap m.Block m.Block outPtr srcBufPtr dqRec vecs pa sa m.mallocStackNeed)
  ]

private theorem sr_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat) (dqRec : Dfrac)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
          sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    VDec.Lift.CalleeAbiEnv onExit sessionRecordSerializeAtom pl ctx
      ((448 + chainStack) + Nat.max m.mallocStackNeed m.freeStackNeed)
      sessionRecordSerMachCFG.symSigs (srCallees m ssPhys ssSlots dqRec chainStack)
      sessionRecordSerMachCFG.sretSyms := by
  have hm_le : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed := Nat.le_max_left _ _
  have hf_le : m.freeStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed := Nat.le_max_right _ _
  have hnv : ∀ {t} r, r ∈ sessionRecordSerializeAtom.relocs →
      (r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26) →
      r.target = t → pl.veneerAt sessionRecordSerializeAtom.id r.offset = none :=
    fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [rdlAllocSpec]; omega, rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨ptr, req, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [freeNoRefundSpec]; omega, dealloc_no_refund_ok m ptr req pa sa hpl hrt hm⟩
  | 2 => cases h; exact calleeEntryOk_abi rfl hnv fun _ hs =>
      ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec]; omega, rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨dq, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; omega, memcpy_in_rt dq bs hpl hrt⟩
  | 4 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨selfPtr, sd, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [dropGlueSessionStructureSpec]; omega,
        drop_glue_session_structure_atom_ok m selfPtr sd pa sa hpl halloc hrt hm⟩
  | 5 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodeVarintCapSpec]; omega, hext.encode_varint_cap_ok val vecPtr bufPtr cap bs⟩
  | 6 => cases h; exact calleeEntryOk_data
  | 7 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨selfPtr, vecPtr, bufPtr, dq, sd, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [SessionEncode4.sessionStructureEncodeRawU32Spec]; omega,
        session_structure_encode_raw_ctx_ok m m.Block selfPtr vecPtr bufPtr dq sd cap bs hpl hcodecs hsess hrt hext⟩
  | 8 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨sretPtr, srcPtr, sd, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [sessionStructureCloneCostSpec]; omega, hssClone sretPtr srcPtr sd pa sa⟩
  | 9 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨ptr, dq, sd, hs⟩ =>
      ⟨_, hs, {}, by dsimp [sessionStructureEncodedLenSpec]; omega, session_structure_encoded_len_ctx_ok m.Block ptr dq sd hpl hsess⟩
  | 10 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨outPtr, srcBufPtr, vecs, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [vecVecU8CloneSpec]; omega,
        vec_vec_u8_clone_atom_ok m m.Block outPtr srcBufPtr dqRec vecs pa sa hpl halloc hrt hm⟩
  | _ + 11 => cases h

/-! ## 2. Pure & Separation Logic Helpers -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; omega

private def currOptBs : Option ProtoSessionData → List (BitVec 8)
  | none => []
  | some sd => encodeDelimited 0x0a#8 (encodeSessionStructure sd)

private theorem currOptBs_append_prev (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    currOptBs curr ++ encodePrevSessions prev = encodeRecordStructure prev curr := by
  cases curr <;> simp [currOptBs, encodeRecordStructure]

private theorem vecU8CapOwn_to_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (VecU8CapOwn vecPtr bufPtr cap bs ∗ block bufPtr cap) ⊢ RustVecU8Own block vecPtr .full bs := by
  dsimp only [VecU8CapOwn]; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv24, hle, hpos, hc63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (rustVec_repack block vecPtr bufPtr .full cap bs ⟨hv24, hle, hc63, hne, hbnd⟩)
  dsimp only [VecDataRest]; simp only [show cap ≠ 0 by omega, ↓reduceIte]; sep_perm

private theorem pack_empty_rustVecU8 (block : BitVec 64 → Nat → SepProp) (vecPtr : BitVec 64)
    (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full 1#64 ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢ RustVecU8Own block vecPtr .full [] := by
  refine Entails.trans ?_
    (rustVec_repack block vecPtr 1#64 .full 0 [] ⟨hbnd, Nat.zero_le 0, by decide, by decide, by decide⟩)
  dsimp only [VecDataRest]; simp only [List.length_nil, ↓reduceIte, sepConj_emp]; sep_perm

private theorem forget_vec_data_bupd (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap :=
  Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bs))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by
      rw [← ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega),
          Nat.add_sub_of_le hle]; exact Entails.rfl)))

private theorem pack_result_ok_vec (block : BitVec 64 → Nat → SepProp)
    (sretPtr oBuf : BitVec 64) (oCap : Nat) (outBs sretPad : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsretPad : sretPad.length = 16)
    (hoLe : outBs.length ≤ oCap) (ho63 : oCap < 2 ^ 63) (hoNe : oBuf ≠ 0#64)
    (hoBnd : oBuf.toNat + oCap ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗
     ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 oCap) ∗
     ptsToU64 (sretPtr + 16#64) .full oBuf ∗
     ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗
     VecDataRest block oBuf .full oCap outBs ∗ ptsTo (sretPtr + 32#64) .full sretPad) ⊢
      ResultNeg2AnyErrOwn block 24 (RustVecU8Own block) sretPtr .full (some outBs) := by
  dsimp only [ResultNeg2AnyErrOwn]; refine Entails.trans ?_ (sepExists_intro _ sretPad)
  refine pure_sepConj_intro_left ⟨hsret48, by decide, hsretPad⟩ ?_
  have hpack := rustVec_repack block (sretPtr + 8#64) oBuf .full oCap outBs
    ⟨by bv_omega, hoLe, ho63, hoNe, hoBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack; sep_rw [hpack]; sep_perm

private theorem peek_optSessionSome (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    OptSessionStructureOwn block ptr dq (some sd) ⊢
      ∃ₛ locCap : Nat, ⌜locCap < 2 ^ 63⌝ ∗ ptsToU64 ptr dq (BitVec.ofNat 64 locCap) ∗
        (ptsToU64 ptr dq (BitVec.ofNat 64 locCap) -∗ SessionStructureOwn block ptr dq sd) := by
  dsimp only [OptSessionStructureOwn, SessionStructureOwn]
  refine pure_sepConj_elim_left fun hsrc344 => ?_
  refine Entails.trans (sepConj_mono_left _ (by dsimp only [RustVecU8Own]; exact Entails.rfl)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun locCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun locBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ locCap); refine pure_sepConj_intro_left hp.2.2.1 ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr dq (BitVec.ofNat 64 locCap) ∗ _)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  refine pure_sepConj_intro_left hsrc344 ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ locCap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ locBuf))
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hp Entails.rfl))

private theorem curr_len_add_eq {ssLen : Nat} (_hlt : nestedMsgFieldLen ssLen < 2 ^ 64) :
    (BitVec.ofNat 64 ssLen + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 ssLen))) + 1#64 =
      BitVec.ofNat 64 (nestedMsgFieldLen ssLen) := by
  dsimp only [nestedMsgFieldLen] at _hlt ⊢; have := varintLen_bounds (BitVec.ofNat 64 ssLen)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega

private theorem ls_sub_ofNat_false {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    ConditionHolds .LS (subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_sub_LS]; simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact decide_eq_false (by omega)

private theorem cc_sub_ofNat_false {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    ConditionHolds .CC (subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_sub_CC]; simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact decide_eq_false (by omega)

private theorem hi_sub_rem_false {n m cap : Nat} (hfit : n + m ≤ cap) (hc : cap < 2 ^ 64) :
    ConditionHolds .HI (subPState (BitVec.ofNat 64 m) (BitVec.ofNat 64 cap - BitVec.ofNat 64 n)) = false := by
  rw [fuse_sub_HI]
  have hsub : (BitVec.ofNat 64 cap - BitVec.ofNat 64 n).toNat = cap - n := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.lt_def, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
  exact decide_eq_false (by omega)

private theorem cs_add_ofNat_false {a b : Nat} (h : a + b < 2 ^ 64) :
    ConditionHolds .CS (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_add_CS]; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega)

private theorem cc_zero_add_true (x : BitVec 64) : ConditionHolds .CC (addPState 0#64 x) = true := by
  rw [fuse_add_CC]; exact decide_eq_true (by have := x.isLt; simp; omega)

private theorem ofNat64_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun heq => by
  have := congrArg BitVec.toNat heq; simp at this; omega

private theorem eq_sub_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    ConditionHolds .EQ (subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_sub_EQ, beq_eq_false_iff_ne]; exact ofNat64_ne_of_ne ha hb hne

private theorem ne_sub_ofNat_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    ConditionHolds .NE (subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true := by
  rw [fuse_sub_NE, bne_iff_ne]; exact ofNat64_ne_of_ne ha hb hne

private theorem eq_add1_of_opt {w0 : BitVec 64} {curr : Option ProtoSessionData}
    (h : (w0 + 1#64 == 0#64) = curr.isNone) :
    ConditionHolds .EQ (addPState w0 1#64) = curr.isNone := by
  rw [fuse_add_EQ]; exact h

private theorem pack_vecU8Cap_nil {vecPtr outBuf : BitVec 64} {totalLen : Nat}
    (hv : VecCapFacts vecPtr outBuf totalLen) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 totalLen) ∗ ptsToU64 (vecPtr + 8#64) .full outBuf ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ ptsToUninit outBuf totalLen) ⊢
      VecU8CapOwn vecPtr outBuf totalLen [] := by
  dsimp only [VecU8CapOwn]
  simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero, AtomSep.ptsTo_nil, emp_sepConj]
  exact pure_sepConj_intro_left ⟨hv.1, Nat.zero_le _, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩ (by sep_perm)

private theorem pack_vecU8Cap_byte0 {vecPtr outBuf : BitVec 64} {totalLen : Nat} (b : BitVec 8)
    (hv : VecCapFacts vecPtr outBuf totalLen) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 totalLen) ∗ ptsToU64 (vecPtr + 8#64) .full outBuf ∗
     ptsToU64 (vecPtr + 16#64) .full 1#64 ∗ AtomSep.ptsToU8 outBuf .full b ∗
     ptsToUninit (outBuf + 1#64) (totalLen - 1)) ⊢ VecU8CapOwn vecPtr outBuf totalLen [b] := by
  dsimp only [VecU8CapOwn, AtomSep.ptsToU8]; simp only [List.length_singleton]
  exact pure_sepConj_intro_left ⟨hv.1, hv.2.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩ (by sep_perm)

private theorem sessionRecordRawOwn_repack (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) (dq : Dfrac) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64) :
    (RustVecVecU8Own block recPtr dq prev ∗ OptSessionStructureOwn block (recPtr + 24#64) dq curr) ⊢
      SessionRecordRawOwn block recPtr dq prev curr :=
  pure_sepConj_intro_left hrec368 Entails.rfl

/-! ## 3. Loops & Factored Stage Proofs (`B7..B9`, `B27..B34`, `B39..B43`, `B14`, `B10`, `B6`/`B20`, `B3`) -/

section SrLoops
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
  {m : MallocngIface onExit pl} {ssPhys ssSlots : ProtoSessionData → Nat} {dqRec : Dfrac}
  {ab : Nat → BitVec 64} {post : List Val → SepProp}

local notation "SRG" => IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post

private theorem sr_prev_len_loop_ir (pLenV currLenV w0 sretPtr pBuf : BitVec 64) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (acc : Nat) (F : SepProp),
      acc + prevBodySum (v :: vs) < 2 ^ 64 → (v :: vs).length < 2 ^ 64 →
      SRG 9 [.i64 (BitVec.ofNat 64 (acc + prevBodySum (v :: vs))),
             .i64 pLenV, .i64 currLenV, .i64 w0, .i64 sretPtr, .i64 pBuf]
        (RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F) →
      SRG 7 [.i64 (elemPtr + 16#64), .i64 (BitVec.ofNat 64 acc),
             .i64 (BitVec.ofNat 64 (v :: vs).length),
             .i64 pLenV, .i64 currLenV, .i64 w0, .i64 sretPtr, .i64 pBuf]
        (RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F)
  | vs, v, elemPtr, acc, F, hsum, hlen, hk => by
    dsimp only [RustVecU8SliceOwn] at hk ⊢; rw [rustVecU8Own_eq_dataRest m.Block elemPtr .full v]
    ir_exists vCap; ir_exists vBuf; ir_pure_left hv_p
    have hv_sum : (v.length + acc) + varintLen (BitVec.ofNat 64 v.length) < 2 ^ 64 := by
      simp only [prevBodySum] at hsum; omega
    have hv_acc : v.length + acc < 2 ^ 64 := by have := varintLen_bounds (BitVec.ofNat 64 v.length); omega
    have hk' := IRReaches.conseq (sepConj_mono_left F (sepConj_mono_left _
      (rustVec_repack m.Block elemPtr vBuf .full vCap v hv_p))) hk
    ir_enter; ir_steps
    rw [show 6 % 64 = 6 from rfl, hw_varint_raw, bv_ofNat_add hv_acc, bv_ofNat_add hv_sum,
        cc_sub_ofNat_false (by omega) hv_sum]
    ir_branch_bv hcc
    · simp at hcc
    · ir_enter; cases vs with
      | nil =>
        simp only [List.length_singleton]
        rw [show ConditionHolds .NE (subPState (BitVec.ofNat 64 1) 1#64) = false by decide]
        ir_branch_bv hne'
        · simp at hne'
        · rw [show v.length + acc + varintLen (BitVec.ofNat 64 v.length) = acc + prevBodySum [v] by
            simp only [prevBodySum]; omega]
          exact IRReaches.conseq (by sep_perm) hk'
      | cons v1 vsRest =>
        have hne := ne_sub_ofNat_true (a := (v1 :: vsRest).length.succ) (b := 1)
          (by simpa [List.length_cons] using hlen) (by decide) (by simp)
        simp only [List.length_cons] at hne ⊢; rw [hne]; ir_branch_bv hne'
        · rw [sub_one_ofNat64 (by simp only [List.length_cons] at hlen; omega),
              show elemPtr + 16#64 + 24#64 = (elemPtr + 24#64) + 16#64 by bv_omega]
          have hacc' : (v.length + acc + varintLen (BitVec.ofNat 64 v.length)) + prevBodySum (v1 :: vsRest) =
              acc + prevBodySum (v :: v1 :: vsRest) := by simp only [prevBodySum]; omega
          exact IRReaches.conseq (by sep_perm) <|
            sr_prev_len_loop_ir pLenV currLenV w0 sretPtr pBuf vsRest v1 (elemPtr + 24#64)
              (v.length + acc + varintLen (BitVec.ofNat 64 v.length)) _ (by omega)
              (by simp only [List.length_cons] at hlen ⊢; omega)
              (by rw [hacc']; exact IRReaches.conseq (by sep_perm) hk')
        · simp at hne'

private theorem sr_prev_encode_loop_ir (outBuf w0 sretPtr : BitVec 64) (totalLen : Nat)
    (hvOut : VecCapFacts (ab 0 + 368#64) outBuf totalLen) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64)
      (bs : List (BitVec 8)) (F : SepProp),
      24 * (v :: vs).length < 2 ^ 64 → bs.length + (encodePrevSessions (v :: vs)).length ≤ totalLen →
      SRG 34 [.i64 w0, .i64 sretPtr]
        (VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (bs ++ encodePrevSessions (v :: vs)) ∗
         RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F) →
      SRG 27 [.i64 (elemPtr + 16#64), .i64 (BitVec.ofNat 64 bs.length), .i64 0x12#64,
              .i64 (BitVec.ofNat 64 (24 * (v :: vs).length)), .i64 w0, .i64 sretPtr]
        (VecU8CapOwn (ab 0 + 368#64) outBuf totalLen bs ∗
         RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F)
  | vs, v, elemPtr, bs, F, h24, hfit, hk => by
    have ⟨hv_bnd, hv_pos, htot63, hv_ne, hv_buf⟩ := hvOut
    have hv_delim_len : (encodeDelimited 0x12#8 v).length = 1 + varintLen (BitVec.ofNat 64 v.length) + v.length := by
      rw [encodeDelimited_length]; dsimp only [nestedMsgFieldLen]
    have hfit_v : bs.length + (1 + varintLen (BitVec.ofNat 64 v.length) + v.length) ≤ totalLen := by
      simp only [encodePrevSessions, List.length_append] at hfit; omega
    have hvar_pos : 1 ≤ varintLen (BitVec.ofNat 64 v.length) := (varintLen_bounds _).1
    dsimp only [RustVecU8SliceOwn] at hk ⊢; rw [rustVecU8Own_eq_dataRest m.Block elemPtr .full v]
    ir_exists vCap; ir_exists vBuf; ir_pure_left hv_p
    have hk' := IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_left F (sepConj_mono_left _
      (rustVec_repack m.Block elemPtr vBuf .full vCap v hv_p)))) hk
    ir_sep_apply (vecU8CapOwn_drop_pure (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen) bs (by omega))
    ir_enter; ir_steps; rw [eq_sub_ofNat_false (by omega) (by omega) (by omega)]; ir_branch_bv hcap_eq
    · simp at hcap_eq
    · ir_enter; ir_steps
      ir_sep_apply (vecU8CapOwn_close_byte (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen)
        bs 0x12#8 hvOut (by omega))
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 v.length) (ab 0 + 368#64) outBuf totalLen (bs ++ [0x12#8]))
      rotate_left 1
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length]; omega⟩
      let bs1 := (bs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 v.length)
      have hbs1_len : bs1.length = bs.length + 1 + varintLen (BitVec.ofNat 64 v.length) := by
        dsimp only [bs1]; simp only [List.length_append, List.length_singleton, encodeVarint_length]
      ir_sep_apply (vecU8CapOwn_drop_copy (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen)
        (n := v.length) bs1 (by omega))
      ir_steps; rw [hi_sub_rem_false (by omega) (by omega)]; ir_branch_bv hhi'
      · simp at hhi'
      · have hjoin26 : SRG 26
            [.i64 (BitVec.ofNat 64 (24 * (v :: vs).length)), .i64 (elemPtr + 16#64),
             .i64 w0, .i64 sretPtr, .i64 (BitVec.ofNat 64 (bs1.length + v.length)), .i64 0x12#64]
            (VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (bs ++ encodeDelimited 0x12#8 v) ∗
             ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗ ptsToU64 (elemPtr + 8#64) .full vBuf ∗
             ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗ VecDataRest m.Block vBuf .full vCap v ∗
             RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗ F) := by
          ir_enter; cases vs with
          | nil =>
            simp only [List.length_singleton]
            rw [show ConditionHolds .EQ (subPState (BitVec.ofNat 64 (24 * 1)) 24#64) = true by decide]
            ir_branch_bv heq'
            · rw [show bs ++ encodeDelimited 0x12#8 v = bs ++ encodePrevSessions [v] by simp [encodePrevSessions]]
              exact IRReaches.conseq (by sep_perm) hk'
            · simp at heq'
          | cons v1 vsRest =>
            have heq := eq_sub_ofNat_false (a := 24 * (v1 :: vsRest).length.succ) (b := 24)
              (by simpa [List.length_cons] using h24) (by decide) (by simp only [List.length_cons]; omega)
            simp only [List.length_cons] at heq ⊢; rw [heq]; ir_branch_bv heq'
            · simp at heq'
            · rw [sub24_mul_succ (by simpa [List.length_cons] using h24),
                  show elemPtr + 16#64 + 24#64 = (elemPtr + 24#64) + 16#64 by bv_omega,
                  show bs1.length + v.length = (bs ++ encodeDelimited 0x12#8 v).length by
                    rw [hbs1_len, List.length_append, hv_delim_len]; omega]
              have hfin : (bs ++ encodeDelimited 0x12#8 v) ++ encodePrevSessions (v1 :: vsRest) =
                  bs ++ encodePrevSessions (v :: v1 :: vsRest) := by
                simp only [encodePrevSessions, List.append_assoc]
              exact IRReaches.conseq (by sep_perm) <|
                sr_prev_encode_loop_ir outBuf w0 sretPtr totalLen hvOut vsRest v1 (elemPtr + 24#64)
                  (bs ++ encodeDelimited 0x12#8 v) _ (by simp only [List.length_cons] at h24 ⊢; omega)
                  (by rw [← List.length_append, hfin, List.length_append]; exact hfit)
                  (by rw [hfin]; exact IRReaches.conseq (by sep_perm) hk')
        ir_enter; ir_branch_bv hvnz
        · have hv_pos : 0 < v.length := by
            by_contra hz; have h0 : v.length = 0 := by omega
            rw [h0] at hvnz; revert hvnz; decide
          ir_sep_apply (vecDataRest_of_pos m.Block vBuf .full vCap v (by omega) hv_p.2.1)
          have hv_tn : (BitVec.ofNat 64 v.length).toNat = v.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          ir_enter; ir_steps
          ir_sep_rw [show ptsToUninit (outBuf + BitVec.ofNat 64 bs1.length) v.length =
              ptsToUninit (outBuf + BitVec.ofNat 64 bs1.length) (BitVec.ofNat 64 v.length).toNat by rw [hv_tn]]
          ir_call (memcpyUninitSpec .full v)
          rotate_left 1
          · exact ⟨by rw [hv_tn], by rw [hv_tn, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega, by rw [hv_tn]; omega⟩
          ir_steps; ir_pure_left _
          ir_sep_apply (vecU8CapOwn_close_slice (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen)
            bs1 v hvOut (by omega))
          have hrepackData : (ptsTo vBuf .full v ∗
              ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length) ∗
              m.Block vBuf vCap) ⊢ VecDataRest m.Block vBuf .full vCap v := by
            dsimp only [VecDataRest]; simp only [show vCap ≠ 0 by omega, ↓reduceIte]; exact Entails.rfl
          rw [bv_ofNat_add (by omega)]
          exact IRReaches.conseq (by
            simp only [↓reduceIte]
            rw [show bs1 ++ v = bs ++ encodeDelimited 0x12#8 v by
              dsimp only [bs1, encodeDelimited]; simp [List.append_assoc]]
            sep_rw [hrepackData]; sep_perm) hjoin26
        · have hv0 : v = [] := List.eq_nil_of_length_eq_zero
            ((ofNat64_eq_zero_iff (by omega)).mp (by simpa [bne_eq_false_iff_eq] using hvnz))
          subst hv0; ir_enter
          simp only [List.length_nil, Nat.add_zero, ptsToUninit_zero, emp_sepConj] at hjoin26 ⊢
          have hlen_bs1 : (bs ++ encodeDelimited 0x12#8 []).length = bs1.length := by
            rw [show bs1 = bs ++ encodeDelimited 0x12#8 [] by dsimp only [bs1, encodeDelimited]; simp [List.append_assoc]]
          refine IRReaches.conseq (by
            rw [show bs1 = bs ++ encodeDelimited 0x12#8 [] by dsimp only [bs1, encodeDelimited]; simp [List.append_assoc]]
            dsimp only [VecU8CapOwn]; refine Entails.trans ?_ (sepConj_mono_left _
              (pure_sepConj_intro_left ⟨hv_bnd, by rw [hlen_bs1]; omega, hv_pos, htot63, hv_ne, hv_buf⟩ Entails.rfl))
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hjoin26

private theorem sr_prev_drop_loop_ir (pBuf : BitVec 64) (pa sa : Nat) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (F : SepProp),
      24 * (v :: vs).length < 2 ^ 63 → elemPtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      SRG 41 [.i64 pBuf] (ptsToUninit elemPtr (24 * (v :: vs).length) ∗ m.Heap pa sa ∗ F) →
      SRG 39 [.i64 (elemPtr + 8#64), .i64 (BitVec.ofNat 64 (v :: vs).length), .i64 pBuf]
        (RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ m.Heap pa sa ∗ F)
  | vs, v, elemPtr, F, h24, hbnd, hk => by
    have hlen64 : (v :: vs).length < 2 ^ 64 := by simp only [List.length_cons] at h24 ⊢; omega
    dsimp only [RustVecU8SliceOwn, RustVecU8Own]
    ir_exists vCap; ir_exists vBuf; ir_pure_left ⟨_, hvLe, hv63, hvNe, _⟩
    have hjoin38 : SRG 38 [.i64 (BitVec.ofNat 64 (v :: vs).length), .i64 (elemPtr + 8#64), .i64 pBuf]
        (ptsToUninit elemPtr 24 ∗ RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗ m.Heap pa sa ∗ F) := by
      ir_enter; cases vs with
      | nil =>
        simp only [List.length_singleton, Nat.mul_one, RustVecU8SliceOwn] at hk ⊢
        rw [show ConditionHolds .EQ (subPState (BitVec.ofNat 64 1) 1#64) = true by decide]; ir_branch_bv heq'
        · exact IRReaches.conseq (by sep_perm) hk
        · simp at heq'
      | cons v1 vsRest =>
        have heq := eq_sub_ofNat_false (a := (v1 :: vsRest).length.succ) (b := 1)
          (by simpa [List.length_cons] using hlen64) (by decide) (by simp)
        simp only [List.length_cons] at heq ⊢; rw [heq]; ir_branch_bv heq'
        · simp at heq'
        · rw [sub_one_ofNat64 (by simp only [List.length_cons] at hlen64; omega),
              show elemPtr + 8#64 + 24#64 = (elemPtr + 24#64) + 8#64 by bv_omega]
          refine IRReaches.conseq (by sep_perm) <|
            sr_prev_drop_loop_ir pBuf pa sa vsRest v1 (elemPtr + 24#64) (ptsToUninit elemPtr 24 ∗ F)
              (by simp only [List.length_cons] at h24 ⊢; omega)
              (by simp only [List.length_cons] at hbnd ⊢; bv_omega) ?_
          refine IRReaches.conseq ?_ hk
          rw [show 24 * (v :: v1 :: vsRest).length = 24 + 24 * (v1 :: vsRest).length by
                simp only [List.length_cons]; omega,
              ptsToUninit_add (addr := elemPtr) (m := 24) (n := 24 * (v1 :: vsRest).length)
                (by simp only [List.length_cons] at hbnd ⊢; omega)]
          sep_perm
    ir_enter; ir_steps; ir_branch_bv hcap0
    · have hc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
      subst hc0; simp only [↓reduceIte]
      ir_sep_apply (uninit_of_vecHdr24 elemPtr 0#64 vBuf (BitVec.ofNat 64 v.length))
      exact IRReaches.conseq (by sep_perm) hjoin38
    · have hc_ne : vCap ≠ 0 := fun hz => by subst hz; simp at hcap0
      simp only [hc_ne, ↓reduceIte]; ir_sep_apply (forget_vec_data_bupd vBuf vCap v hvLe (by omega))
      ir_enter; ir_steps; ir_call (freeNoRefundSpec m.Heap m.Block vBuf vCap pa sa m.freeStackNeed); ir_steps
      ir_sep_apply (uninit_of_vecHdr24 elemPtr (BitVec.ofNat 64 vCap) vBuf (BitVec.ofNat 64 v.length))
      exact IRReaches.conseq (by sep_perm) hjoin38

private theorem sr_sret_and_drop_b34 (sretPtr pBuf w0 : BitVec 64) (pCap pa sa : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hx23_opt : (w0 + 1#64 == 0#64) = curr.isNone) (F : SepProp)
    (hret : (ptsToUninit (ab 0) 704 ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
      m.Heap pa sa ∗ F) ⊢ post []) :
    SRG 34 [.i64 w0, .i64 sretPtr]
      (ptsToUninit sretPtr 48 ∗
       RustVecU8Own m.Block (ab 0 + 368#64) .full (encodeRecordStructure prev curr) ∗
       ptsToUninit (ab 0 + 392#64) 312 ∗ VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
       OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗ m.Heap pa sa ∗ F) := by
  let outBs := encodeRecordStructure prev curr
  rw [rustVecU8Own_eq_dataRest m.Block (ab 0 + 368#64) .full outBs]
  ir_exists oCap; ir_exists oBuf; ir_pure_left ⟨_, hoLe, ho63, hoNe, hoBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_alloca_split sretPtr, [8, 16, 8, 16]
  ir_sep_rw [show (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 oCap) ∗ ptsToU64 (ab 0 + 376#64) .full oBuf) =
      ptsTo (ab 0 + 368#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) from by
    have h := ptsToU64_pair_eq (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; rw [AtomSep.Pure.leBytes128_append]; exact h]
  ir_materialize_uninit (sretPtr + 32#64), sretPad, hsretPad
  let F36 : SepProp := ptsToUninit (ab 0 + 24#64) 344 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗ m.Heap pa sa ∗ F
  have hjoin36 : SRG 36 [] (VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗ F36) := by
    dsimp only [VecVecU8Open, VecVecU8OpenRest]; ir_pure_left ⟨_, hpLe, hp63, hp24_63, hpNe, _, hpBnd⟩
    let pHdr := ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (ab 0 + 8#64) .full pBuf ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 prev.length)
    have hjoin41 : SRG 41 [.i64 pBuf]
        (pHdr ∗ (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗ F36) := by
      have hjoin43 : SRG 43 [] (pHdr ∗ F36) := by
        dsimp only [pHdr, F36]
        ir_sep_apply (uninit_of_vecHdr24 (ab 0) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 prev.length))
        ir_enter; ir_ret; refine Entails.trans ?_ hret
        rw [show (704 : Nat) = 24 + (344 + 336) from rfl,
            ptsToUninit_add (addr := ab 0) (m := 24) (n := 344 + 336) (by decide),
            ptsToUninit_add (addr := ab 0 + 24#64) (m := 344) (n := 336) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      dsimp only [pHdr, F36] at hjoin43 ⊢; ir_enter; ir_steps; ir_branch_bv hpc0
      · have h0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hpc0
        subst h0; simp only [↓reduceIte]; exact IRReaches.conseq (by sep_perm) hjoin43
      · have hne : pCap ≠ 0 := fun hz => by subst hz; simp at hpc0
        simp only [hne, ↓reduceIte]; ir_enter; rw [mul24_shift_eq (by omega)]
        ir_call (freeNoRefundSpec m.Heap m.Block pBuf (24 * pCap) pa sa m.freeStackNeed)
        ir_steps; exact IRReaches.conseq (by sep_perm) hjoin43
    dsimp only [pHdr, F36] at hjoin41 ⊢; ir_enter; ir_steps; ir_branch_bv hpl0
    · have hnil : prev = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hpl0)
      subst hnil; simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, RustVecU8SliceOwn]
      exact IRReaches.conseq (by sep_perm) hjoin41
    · cases prev with
      | nil => simp at hpl0
      | cons v vs =>
        have hpc_ne : pCap ≠ 0 := by simp only [List.length_cons] at hpLe; omega
        simp only [hpc_ne, ↓reduceIte] at hjoin41 ⊢; ir_enter
        refine IRReaches.conseq (by sep_perm) <|
          sr_prev_drop_loop_ir pBuf pa sa vs v pBuf _ (by omega) (by omega) ?_
        refine IRReaches.conseq ?_ hjoin41
        rw [show 24 * pCap = 24 * (v :: vs).length + 24 * (pCap - (v :: vs).length) by omega,
            ptsToUninit_add (addr := pBuf) (m := 24 * (v :: vs).length)
              (n := 24 * (pCap - (v :: vs).length)) (by omega)]
        sep_perm
  have hpack_b34 :
      (ptsToU64 sretPtr .full 18446744073709551614#64 ∗
       ptsTo (sretPtr + 8#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) ∗
       ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗
       ptsTo (sretPtr + 32#64) .full sretPad ∗ VecDataRest m.Block oBuf .full oCap outBs ∗
       ptsTo (ab 0 + 368#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) ∗
       ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsToUninit (ab 0 + 392#64) 312) ⊢
      |==> (ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
            ptsToUninit (ab 0 + 368#64) 336) := by
    rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (sretPtr + 8#64) (BitVec.ofNat 64 oCap) oBuf,
        ← ptsToU64_pair_eq (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hres := pack_result_ok_vec m.Block sretPtr oBuf oCap outBs sretPad hsret48 hsretPad hoLe ho63 hoNe hoBnd
    have hhdr := uninit_of_vecHdr24 (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf (BitVec.ofNat 64 outBs.length)
    dsimp only [resultOkNeg2Word] at hres; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hhdr
    refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hres))
      (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhdr)
        (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))))
    rw [show (336 : Nat) = 24 + 312 from rfl, ptsToUninit_add (addr := ab 0 + 368#64) (m := 24) (n := 312) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_enter; ir_steps; rw [eq_add1_of_opt hx23_opt]; cases curr with
  | none =>
    ir_branch_bv h
    · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]; ir_sep_apply hpack_b34
      dsimp only [OptSessionStructureOwn]; ir_exists cTail; ir_pure_left ⟨_, hct336⟩
      ir_alloca_reclaim (ab 0 + 24#64), 344, [8, 336]; exact IRReaches.conseq (by dsimp only [F36]; sep_perm) hjoin36
    · simp at h
  | some sd =>
    ir_branch_bv h
    · simp at h
    · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]; ir_sep_apply hpack_b34
      dsimp only [OptSessionStructureOwn]; ir_enter
      ir_call (dropGlueSessionStructureSpec m.Heap m.Block (ab 0 + 24#64) sd pa sa m.freeStackNeed)
      ir_steps; exact IRReaches.conseq (by dsimp only [F36]; sep_perm) hjoin36

end SrLoops

private abbrev srCommon {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (ab : Nat → BitVec 64) (prev : List (List (BitVec 8))) : SepProp :=
  ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
  OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
  m.Heap (physAvail - optSessCost ssPhys curr - vecVecU8ClonePhysCost prev)
    (slotsAvail - optSessCost ssSlots curr - vecVecU8CloneSlotsCost prev)

private abbrev srR {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (ab : Nat → BitVec 64)
    (prev : List (List (BitVec 8))) (bid : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab
    (fun rv => abiCallPostSret
      (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
      [.i64 sretPtr, .i64 recPtr] 0 rv ∗ ptsToUninit (ab 0) 704 ∗ emp) bid args P

private abbrev srPrevOpen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (ab : Nat → BitVec 64)
    (prev : List (List (BitVec 8))) (pBuf : BitVec 64) (pCap : Nat) : SepProp :=
  RustVecU8SliceOwn m.Block pBuf .full prev ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗
  ptsToU64 (ab 0 + 8#64) .full pBuf ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
  (if pCap = 0 then emp else
    ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
    m.Block pBuf (24 * pCap)) ∗ srCommon m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab prev

private abbrev SrOk (ssPhys ssSlots : ProtoSessionData → Nat) (sretPtr : BitVec 64)
    (curr : Option ProtoSessionData) (physAvail slotsAvail : Nat) (ab : Nat → BitVec 64)
    (prev : List (List (BitVec 8))) (w0 : BitVec 64) : Prop :=
  sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ (ab 0 + 368#64).toNat + 24 ≤ 2 ^ 64 ∧
  24 * prev.length ≤ MAX_MALLOC_REQ ∧ (encodeRecordStructure prev curr).length ≤ MAX_MALLOC_REQ ∧
  srPhysNeed ssPhys prev curr ≤ physAvail ∧ srSlotsNeed ssSlots prev curr ≤ slotsAvail ∧
  (w0 + 1#64 == 0#64) = curr.isNone

section SrBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
  {m : MallocngIface onExit pl} {ssPhys ssSlots : ProtoSessionData → Nat}
  {sretPtr recPtr : BitVec 64} {dqRec : Dfrac} {curr : Option ProtoSessionData}
  {physAvail slotsAvail : Nat} {ab : Nat → BitVec 64}

local notation "SC" => srCommon m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab
local notation "SR" => srR (chainStack := chainStack) m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab
local notation "SPO" => srPrevOpen m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab
local notation "SO" => SrOk ssPhys ssSlots sretPtr curr physAvail slotsAvail ab

private theorem sr_b14_ok {prev : List (List (BitVec 8))} (pBuf w0 : BitVec 64) (pCap : Nat) (hok : SO prev w0) :
    SR prev 14 [.i64 (BitVec.ofNat 64 (encodeRecordStructure prev curr).length), .i64 w0,
      .i64 (BitVec.ofNat 64 prev.length), .i64 sretPtr, .i64 pBuf]
      (VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗ SC prev) := by
  have ⟨hsret48, hab368_24, h24Max, htotMax, hpa, hsa, hx23_opt⟩ := hok
  have hlt63 := max_malloc_req_lt_pow63
  let totalLen := (encodeRecordStructure prev curr).length
  have htot63 : totalLen < 2 ^ 63 := by dsimp only [totalLen]; omega
  have htot64 : totalLen < 2 ^ 64 := by omega
  let pa1 := physAvail - optSessCost ssPhys curr - vecVecU8ClonePhysCost prev
  let sa1 := slotsAvail - optSessCost ssSlots curr - vecVecU8CloneSlotsCost prev
  let pa2 := pa1 - outVecPhysCost totalLen
  let sa2 := sa1 - outVecSlotsCost totalLen
  have hB34_done : SR prev 34 [.i64 w0, .i64 sretPtr]
      (ptsToUninit sretPtr 48 ∗
       RustVecU8Own m.Block (ab 0 + 368#64) .full (encodeRecordStructure prev curr) ∗
       ptsToUninit (ab 0 + 392#64) 312 ∗ VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
       OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗ m.Heap pa2 sa2 ∗
       SessionRecordRawOwn m.Block recPtr dqRec prev curr) :=
    sr_sret_and_drop_b34 sretPtr pBuf w0 pCap pa2 sa2 prev curr hsret48 hx23_opt
      (SessionRecordRawOwn m.Block recPtr dqRec prev curr) (by
        rw [show pa2 = physAvail - srPhysNeed ssPhys prev curr by dsimp only [pa2, pa1, srPhysNeed, totalLen]; omega,
            show sa2 = slotsAvail - srSlotsNeed ssSlots prev curr by dsimp only [sa2, sa1, srSlotsNeed, totalLen]; omega]
        simp only [abiCallPostSret, srCostSpec, sepConj_emp]; sep_perm)
  dsimp only [srCommon]; ir_alloca_split (ab 0 + 368#64), [16, 8, 312]
  ir_enter; ir_branch_bv htot0
  · have htl_z : totalLen = 0 := (ofNat64_eq_zero_iff htot64).mp htot0
    have hp_cf_z : (prevBodySum prev + prev.length) + currSessionFieldLen curr = 0 := by
      rw [← encodeRecordStructure_length]; exact htl_z
    have hprev_nil : prev = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hcurr_none : curr = none := by
      cases curr with | none => rfl | some _ => dsimp only [currSessionFieldLen, nestedMsgFieldLen] at hp_cf_z; omega
    subst hprev_nil hcurr_none; dsimp only [Option.isNone] at hx23_opt
    ir_enter; ir_steps
    rw [show ConditionHolds .NE (addPState w0 1#64) = false by
      rw [fuse_add_NE, bne_eq_false_iff_eq]; exact beq_iff_eq.mp hx23_opt]
    ir_branch_bv hne'
    · simp at hne'
    · ir_enter; rw [show (BitVec.ofNat 64 ([] : List (List (BitVec 8))).length == 0#64) = true from rfl]
      ir_branch_bv h0
      · have hpack := pack_empty_rustVecU8 m.Block (ab 0 + 368#64) hab368_24
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack
        refine IRReaches.conseq ?_ hB34_done
        simp only [pa2, sa2, totalLen, encodeRecordStructure, encodePrevSessions, outVecPhysCost, outVecSlotsCost]
        sep_rw [hpack]; sep_perm
      · simp at h0
  · have htl_nz : totalLen ≠ 0 := fun hz => by dsimp only [totalLen] at hz; rw [hz] at htot0; simp at htot0
    have htl_pos : 1 ≤ totalLen := by omega
    have htl_tn : (BitVec.ofNat 64 totalLen).toNat = totalLen := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
    have hpa2_m : pa2 = pa1 - mallocPhysCost totalLen := by dsimp only [pa2, outVecPhysCost]; simp [htl_nz]
    have hsa2_m : sa2 = sa1 - mallocSlotsCost totalLen := by dsimp only [sa2, outVecSlotsCost]; simp [htl_nz]
    have htl_nz' : (encodeRecordStructure prev curr).length ≠ 0 := htl_nz
    ir_enter; ir_call rustNoAllocShimSpec; ir_steps
    ir_call (rdlAllocSpec m.Heap m.Block pa1 sa1 m.mallocStackNeed) with outBuf
    rotate_left 1
    · rw [htl_tn]
      exact ⟨htl_pos, htotMax, by decide, by simpa using htl_pos,
        by dsimp only [pa1, srPhysNeed, outVecPhysCost] at hpa ⊢; simp only [htl_nz', ↓reduceIte] at hpa; dsimp only [totalLen]; omega,
        by dsimp only [sa1, srSlotsNeed, outVecSlotsCost] at hsa ⊢; simp only [htl_nz', ↓reduceIte] at hsa; dsimp only [totalLen]; omega⟩
    ir_pure_left ⟨houtNe, _, _, houtBnd⟩; rw [htl_tn] at houtBnd ⊢; ir_steps
    have hvOut : VecCapFacts (ab 0 + 368#64) outBuf totalLen := ⟨hab368_24, htl_pos, htot63, houtNe, houtBnd⟩
    rw [beq_eq_false_iff_ne.mpr houtNe]; ir_branch_bv hoom
    · simp at hoom
    · have hB23 : SR prev 23 [.i64 (BitVec.ofNat 64 prev.length), .i64 w0, .i64 sretPtr, .i64 pBuf]
          (ptsToUninit sretPtr 48 ∗ VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (currOptBs curr) ∗
           m.Block outBuf totalLen ∗ ptsToUninit (ab 0 + 392#64) 312 ∗ VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
           OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗
           SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ m.Heap pa2 sa2) := by
        ir_enter; cases prev with
        | nil =>
          simp only [List.length_nil]; rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl]; ir_branch_bv hz
          · rw [show currOptBs curr = encodeRecordStructure [] curr by
              simpa [encodePrevSessions] using currOptBs_append_prev [] curr]
            ir_sep_apply (vecU8CapOwn_to_rustVecU8Own m.Block (ab 0 + 368#64) outBuf totalLen
              (encodeRecordStructure [] curr))
            exact IRReaches.conseq (by sep_perm) hB34_done
          · simp at hz
        | cons v vs =>
          have h24_lt : 24 * (v :: vs).length < 2 ^ 64 := by simp only [List.length_cons] at h24Max ⊢; omega
          rw [beq_eq_false_iff_ne.mpr (ofNat64_ne_of_ne (by simp only [List.length_cons] at h24_lt; omega)
            (by decide) (by simp))]
          ir_branch_bv hz
          · simp at hz
          · dsimp only [VecU8CapOwn]; ir_pure_left hvc_p; ir_enter; ir_steps
            rw [mul24_shift_eq h24_lt]; dsimp only [VecVecU8Open]
            refine IRReaches.conseq (by
                dsimp only [VecU8CapOwn]
                refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hvc_p Entails.rfl))
                sep_perm) <|
              sr_prev_encode_loop_ir outBuf w0 sretPtr totalLen hvOut vs v pBuf (currOptBs curr) _
                h24_lt (by rw [← List.length_append, currOptBs_append_prev]) ?_
            rw [currOptBs_append_prev (v :: vs) curr]
            ir_sep_apply (vecU8CapOwn_to_rustVecU8Own m.Block (ab 0 + 368#64) outBuf totalLen
              (encodeRecordStructure (v :: vs) curr))
            exact IRReaches.conseq (by dsimp only [VecVecU8Open]; sep_perm) hB34_done
      ir_enter; ir_steps; rw [← hpa2_m, ← hsa2_m, eq_add1_of_opt hx23_opt]; cases curr with
      | none =>
        ir_branch_bv h
        · have hpackCap0 := pack_vecU8Cap_nil hvOut
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackCap0
          exact IRReaches.conseq (by dsimp only [currOptBs]; sep_rw [hpackCap0]; sep_perm) hB23
        · simp at h
      | some sd =>
        ir_branch_bv h
        · simp at h
        · dsimp only [OptSessionStructureOwn, currOptBs] at hB23 ⊢
          have hcurr_fit : (encodeDelimited 0x0a#8 (encodeSessionStructure sd)).length ≤ totalLen := by
            have hc := currOptBs_append_prev prev (some sd); dsimp only [currOptBs] at hc
            dsimp only [totalLen]; rw [← hc, List.length_append]; omega
          have hss_lt : sessionStructureEncodedLen sd < 2 ^ 64 := by
            rw [encodeDelimited_length, encodeSessionStructure_length] at hcurr_fit
            dsimp only [nestedMsgFieldLen] at hcurr_fit; omega
          ir_sep_rw [show ptsToUninit outBuf totalLen =
              (ptsToUninit outBuf 1 ∗ ptsToUninit (outBuf + 1#64) (totalLen - 1)) by
            conv => lhs; rw [show totalLen = 1 + (totalLen - 1) by omega]
            exact ptsToUninit_add (addr := outBuf) (m := 1) (n := totalLen - 1) (by omega)]
          ir_enter; ir_enter; ir_steps
          have hpackByte := pack_vecU8Cap_byte0 0x0a#8 hvOut
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackByte
          rw [show (0#64 : BitVec 64) + 1#64 = 1#64 from rfl, show BitVec.truncate 8 (10#32 : BitVec 32) = 0x0a#8 from rfl]
          ir_sep_apply hpackByte
          ir_call (sessionStructureEncodedLenSpec m.Block (ab 0 + 24#64) .full sd) with ssLenV
          rotate_left 1; · exact ⟨rfl, hss_lt⟩
          ir_pure_left hssLenV; rw [hssLenV, ← encodeSessionStructure_length sd]; ir_steps
          ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (encodeSessionStructure sd).length)
            (ab 0 + 368#64) outBuf totalLen [0x0a#8])
          rotate_left 1
          · exact ⟨rfl, rfl, by
              rw [encodeDelimited_length] at hcurr_fit; dsimp only [nestedMsgFieldLen] at hcurr_fit
              simp only [List.length_singleton, encodeVarint_length]; omega⟩
          ir_steps
          ir_call (SessionEncode4.sessionStructureEncodeRawU32Spec m.Block (ab 0 + 24#64) (ab 0 + 368#64)
            outBuf .full sd totalLen ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length)))
          rotate_left 1
          · exact ⟨rfl, rfl, by
              rw [encodeDelimited_length] at hcurr_fit; dsimp only [nestedMsgFieldLen] at hcurr_fit
              simp only [List.length_append, List.length_singleton, encodeVarint_length]; omega⟩
          ir_steps
          rw [show ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length)) ++
              encodeSessionStructure sd = encodeDelimited 0x0a#8 (encodeSessionStructure sd) by
            simp [encodeDelimited]]
          exact IRReaches.conseq (by sep_perm) hB23

private theorem sr_b10_ok {prev : List (List (BitVec 8))} (pBuf w0 : BitVec 64) (pCap : Nat) (hok : SO prev w0) :
    SR prev 10 [.i64 (BitVec.ofNat 64 (prevBodySum prev + prev.length)),
      .i64 (BitVec.ofNat 64 (currSessionFieldLen curr)),
      .i64 w0, .i64 (BitVec.ofNat 64 prev.length), .i64 sretPtr, .i64 pBuf]
      (VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗ SC prev) := by
  have hlt63 := max_malloc_req_lt_pow63; have htot_eq := encodeRecordStructure_length prev curr
  have htotMax := hok.2.2.2.1
  ir_enter; rw [cs_add_ofNat_false (by omega), bv_ofNat_add (by omega), ← htot_eq]; ir_branch_bv hcs
  · simp at hcs
  · ir_enter
    have htot63 : (encodeRecordStructure prev curr).length < 2 ^ 63 := by omega
    rw [show (!(BitVec.ofNat 64 (encodeRecordStructure prev curr).length).getLsbD 63) = true by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow htot63]; rfl]
    ir_branch_bv hb
    · exact sr_b14_ok pBuf w0 pCap hok
    · simp at hb

private theorem srPrevOpen_to_srFrame {prev : List (List (BitVec 8))} {pBuf : BitVec 64} {pCap : Nat}
    (hp_p : (ab 0).toNat + 24 ≤ 2 ^ 64 ∧ prev.length ≤ pCap ∧ pCap < 2 ^ 63 ∧ 24 * pCap < 2 ^ 63 ∧
      pBuf ≠ 0#64 ∧ pBuf.toNat % 8 = 0 ∧ pBuf.toNat + 24 * pCap ≤ 2 ^ 64) :
    SPO prev pBuf pCap ⊢ (VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗ SC prev) := by
  dsimp only [srPrevOpen, VecVecU8Open, VecVecU8OpenRest]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (pure_sepConj_intro_left hp_p Entails.rfl)))
  sep_perm

private theorem sr_prev_len_tail_cons (pBuf w0 : BitVec 64) (pCap : Nat)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8))) (hok : SO (v :: vs) w0)
    (hp_p : (ab 0).toNat + 24 ≤ 2 ^ 64 ∧ (v :: vs).length ≤ pCap ∧ pCap < 2 ^ 63 ∧ 24 * pCap < 2 ^ 63 ∧
      pBuf ≠ 0#64 ∧ pBuf.toNat % 8 = 0 ∧ pBuf.toNat + 24 * pCap ≤ 2 ^ 64) :
    SR (v :: vs) 6 [.i64 pBuf, .i64 (BitVec.ofNat 64 (v :: vs).length),
      .i64 (BitVec.ofNat 64 (currSessionFieldLen curr)), .i64 w0, .i64 sretPtr] (SPO (v :: vs) pBuf pCap) := by
  have hlt63 := max_malloc_req_lt_pow63; have htot_eq := encodeRecordStructure_length (v :: vs) curr
  have htotMax := hok.2.2.2.1; dsimp only [srPrevOpen]; ir_enter
  refine IRReaches.conseq (by sep_perm) <|
    sr_prev_len_loop_ir (BitVec.ofNat 64 (v :: vs).length)
      (BitVec.ofNat 64 (currSessionFieldLen curr)) w0 sretPtr pBuf vs v pBuf 0 _ (by omega) (by omega) ?_
  rw [Nat.zero_add]; ir_enter; rw [cs_add_ofNat_false (by omega), bv_ofNat_add (by omega)]; ir_branch_bv hcs
  · simp at hcs
  · exact IRReaches.conseq (Entails.trans (by dsimp only [srPrevOpen]; sep_perm) (srPrevOpen_to_srFrame hp_p))
      (sr_b10_ok pBuf w0 pCap hok)

private theorem sr_prev_len_tail_nil (pBuf w0 : BitVec 64) (pCap : Nat) (hok : SO [] w0)
    (hp_p : (ab 0).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (List (BitVec 8))).length ≤ pCap ∧
      pCap < 2 ^ 63 ∧ 24 * pCap < 2 ^ 63 ∧ pBuf ≠ 0#64 ∧ pBuf.toNat % 8 = 0 ∧ pBuf.toNat + 24 * pCap ≤ 2 ^ 64) :
    SR [] 20 [.i64 (BitVec.ofNat 64 ([] : List (List (BitVec 8))).length),
      .i64 (BitVec.ofNat 64 (currSessionFieldLen curr)), .i64 w0, .i64 sretPtr, .i64 pBuf] (SPO [] pBuf pCap) := by
  dsimp only [srPrevOpen]; ir_enter; rw [cc_zero_add_true]; ir_branch_bv hcc
  · have h10 := sr_b10_ok (m := m) (recPtr := recPtr) (dqRec := dqRec) (chainStack := chainStack) pBuf w0 pCap hok
    simp only [prevBodySum, List.length_nil, Nat.add_zero] at h10 ⊢
    exact IRReaches.conseq (Entails.trans (by dsimp only [srPrevOpen]; sep_perm) (srPrevOpen_to_srFrame hp_p)) h10
  · simp at hcc

private theorem sr_b3_ok {prev : List (List (BitVec 8))} (w0 : BitVec 64) (tail336 : List (BitVec 8)) (W : SepProp)
    (hok : SO prev w0) (hab_bnd : (ab 0).toNat + 704 ≤ 2 ^ 64)
    (hab368_336 : (ab 0 + 368#64).toNat + 336 ≤ 2 ^ 64)
    (hallMax : ∀ v ∈ prev, v.length ≤ MAX_MALLOC_REQ) (ht336 : tail336.length = 336)
    (hpackCurr : ((ptsToU64 (ab 0 + 24#64) .full w0 ∗ ptsTo (ab 0 + 32#64) .full tail336) ∗ W) ⊢
      OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr) :
    SR prev 3 [.i64 recPtr, .i64 w0, .i64 sretPtr]
      (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit (ab 0 + 32#64) 336 ∗ ptsTo (ab 0 + 368#64) .full tail336 ∗ W ∗
       SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
       m.Heap (physAvail - optSessCost ssPhys curr) (slotsAvail - optSessCost ssSlots curr)) := by
  have ⟨_, _, h24Max, htotMax, hpa, hsa, hx23_opt⟩ := hok
  have hlt63 := max_malloc_req_lt_pow63
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
  ir_pure_left hrec368; ir_exists sCap; ir_exists sBuf; ir_pure_left hs_p
  rw [rustVecVecU8Own_slice_split m.Block sBuf dqRec sCap prev hs_p.2.1]
  have hrepackRec :
      (ptsToU64 recPtr dqRec (BitVec.ofNat 64 sCap) ∗ ptsToU64 (recPtr + 8#64) dqRec sBuf ∗
       ptsToU64 (recPtr + 16#64) dqRec (BitVec.ofNat 64 prev.length) ∗ RustVecU8SliceOwn m.Block sBuf dqRec prev ∗
       (if sCap = 0 then emp else if dqRec = .full then
         ptsToUninit (sBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (sCap - prev.length)) ∗
         m.Block sBuf (24 * sCap) else emp) ∗
       OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec curr) ⊢
      SessionRecordRawOwn m.Block recPtr dqRec prev curr := by
    refine Entails.trans ?_ (sessionRecordRawOwn_repack m.Block recPtr dqRec prev curr hrec368)
    dsimp only [RustVecVecU8Own]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sCap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sBuf))
    rw [rustVecVecU8Own_slice_split m.Block sBuf dqRec sCap prev hs_p.2.1]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hs_p Entails.rfl))
  ir_enter; ir_steps
  ir_call (vecVecU8CloneSpec m.Heap m.Block m.Block (ab 0) sBuf dqRec prev
    (physAvail - optSessCost ssPhys curr) (slotsAvail - optSessCost ssSlots curr) m.mallocStackNeed)
  rotate_left 1; · exact ⟨rfl, rfl, rfl, by omega, h24Max, hallMax, by dsimp only [srPhysNeed] at hpa; omega,
    by dsimp only [srSlotsNeed] at hsa; omega⟩
  ir_steps; ir_call (memcpyUninitSpec .full tail336)
  rotate_left 1
  · exact ⟨by rw [ht336]; rfl,
      by rw [show (BitVec.zeroExtend 64 336#32).toNat = 336 from rfl,
             show BitVec.ofInt 64 32 = 32#64 from rfl]; bv_omega,
      by rw [show (BitVec.zeroExtend 64 336#32).toNat = 336 from rfl,
             show BitVec.ofInt 64 368 = 368#64 from rfl]; exact hab368_336⟩
  ir_pure_left _
  simp only [show BitVec.ofInt 64 32 = 32#64 from rfl, show BitVec.ofInt 64 368 = 368#64 from rfl]
  ir_sep_apply hpackCurr; ir_sep_apply hrepackRec
  ir_sep_apply ((show tail336.length = 336 from ht336) ▸ ptsTo_uninit_of_full (ab 0 + 368#64) tail336)
  ir_steps; rw [eq_add1_of_opt hx23_opt]; cases curr with
  | none =>
    ir_branch_bv h
    · ir_sep_apply (rustVecVecU8Own_to_open m.Block (ab 0) prev)
      ir_exists pCap; ir_exists pBuf; dsimp only [VecVecU8Open, VecVecU8OpenRest]; ir_pure_left hp_p
      ir_enter; ir_steps; ir_branch_bv hpl_nz
      · cases prev with
        | nil => simp at hpl_nz
        | cons v vs =>
          exact IRReaches.conseq (by dsimp only [srPrevOpen, srCommon, OptSessionStructureOwn]; sep_perm)
            (sr_prev_len_tail_cons pBuf w0 pCap v vs hok hp_p)
      · have hnil : prev = [] := List.eq_nil_of_length_eq_zero
          ((ofNat64_eq_zero_iff (by omega)).mp (by simpa [bne_eq_false_iff_eq] using hpl_nz))
        subst hnil
        exact IRReaches.conseq (by dsimp only [srPrevOpen, srCommon, OptSessionStructureOwn]; sep_perm)
          (sr_prev_len_tail_nil pBuf w0 pCap hok hp_p)
    · simp at h
  | some sd =>
    ir_branch_bv h
    · simp at h
    · dsimp only [OptSessionStructureOwn]
      have hss_lt : sessionStructureEncodedLen sd < 2 ^ 64 := by
        have := encodeRecordStructure_length prev (some sd)
        dsimp only [currSessionFieldLen, nestedMsgFieldLen] at this; omega
      have hnest_lt : nestedMsgFieldLen (sessionStructureEncodedLen sd) < 2 ^ 64 := by
        have := encodeRecordStructure_length prev (some sd); dsimp only [currSessionFieldLen] at this; omega
      ir_enter; ir_call (sessionStructureEncodedLenSpec m.Block (ab 0 + 24#64) .full sd) with ssLenV
      ir_pure_left hssLenV; rw [hssLenV]; ir_steps
      rw [show 6 % 64 = 6 from rfl, hw_varint_raw, curr_len_add_eq hnest_lt,
          ls_sub_ofNat_false (by
            have := varintLen_bounds (BitVec.ofNat 64 (sessionStructureEncodedLen sd))
            dsimp only [nestedMsgFieldLen]; omega) hnest_lt]
      ir_branch_bv hls
      · simp at hls
      · ir_sep_apply (rustVecVecU8Own_to_open m.Block (ab 0) prev)
        ir_exists pCap; ir_exists pBuf; dsimp only [VecVecU8Open, VecVecU8OpenRest]; ir_pure_left hp_p
        ir_enter; ir_steps; ir_branch_bv hpl0
        · have hnil : prev = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hpl0)
          subst hnil
          exact IRReaches.conseq (by dsimp only [srPrevOpen, srCommon, OptSessionStructureOwn]; sep_perm)
            (sr_prev_len_tail_nil pBuf w0 pCap hok hp_p)
        · cases prev with
          | nil => simp at hpl0
          | cons v vs =>
            exact IRReaches.conseq (by dsimp only [srPrevOpen, srCommon, OptSessionStructureOwn]; sep_perm)
              (sr_prev_len_tail_cons pBuf w0 pCap v vs hok hp_p)

end SrBlocks

/-! ## 4. Main VDec Theorem -/

public theorem session_record_serialize_exact_gen_vdec_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
          sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl :=
    Entails.trans hser (by unfold ProtocolSessionSerializeCoreCtx; sep_cancel)
  have hnonnull : ({ sessionRecordSerHints.layout with
      maxCalleeStack := (448 + chainStack) + Nat.max m.mallocStackNeed m.freeStackNeed } :
      VDec.Lift.FrameLayout).allAllocasNonNull = true :=
    VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega)
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    sessionRecordSerializeAtom sessionRecordSerMachCFG sessionRecordSerHints sessionRecordSerIR
    (srCallees m ssPhys ssSlots dqRec chainStack)
    (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
    1 0 ((448 + chainStack) + Nat.max m.mallocStackNeed m.freeStackNeed) hcode
    sessionRecordSer_decompiled sessionRecordSer_all64 rfl rfl rfl
    (by dsimp [srCostSpec, sessionRecordSerializeStackNeed, sessionRecordSerHints]; omega)
    {} (sr_callees_ok m ssPhys ssSlots dqRec hpl halloc hcodecs hsess hrt hm hext hssClone hcs_ge) ?_
    (by decide) hnonnull (fun _ _ _ _ h => False.elim h)
  refine irFnOkWith_abiSret1 fun ab sret a0 hab => ?_
  rw [show sessionRecordSerIR.allocas = [704] from rfl, show sessionRecordSerIR.entry = 0 from rfl]
  dsimp only [VDec.IR.allocasUninit, srCostSpec]
  ir_pure_left ⟨hx8, hx0, hsret48, ⟨h24Max, hallMax, hcurrBnd, htotMax⟩, hpa, hsa⟩; subst sret a0
  refine VDec.IR.IRReaches.mono_posts (fun _ => Entails.rfl)
    (fun _ => AtomSep.sepConj_elim_left _ (ptsToUninit (ab 0) 704 ∗ emp)) ?_
  have hab_bnd : (ab 0).toNat + 704 ≤ 2 ^ 64 := by
    have h := (hab.toBoundsOk 0 704 rfl).2; dsimp only [Arm64.USER_VA_LIMIT] at h; omega
  have hab24_344 : (ab 0 + 24#64).toNat + 344 ≤ 2 ^ 64 := by bv_omega
  have hab368_336 : (ab 0 + 368#64).toNat + 336 ≤ 2 ^ 64 := by bv_omega
  ir_alloca_split (ab 0), [368, 336]; dsimp only [SessionRecordRawOwn]; ir_pure_left hrec368
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; ir_exists cTail; ir_pure_left hc_p
    ir_enter; ir_steps
    rw [show ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true by decide]; ir_branch_bv h
    · ir_enter; ir_materialize_uninit (ab 0 + 368#64), dummy336, hdummy336; ir_alloca_split (ab 0), [24, 8, 336]
      have hrepackSrc : (ptsToU64 (recPtr + 24#64) dqRec vecNoneNicheWord ∗ ptsTo (recPtr + 32#64) dqRec cTail) ⊢
          OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec none := by
        dsimp only [OptSessionStructureOwn]; refine Entails.trans ?_ (sepExists_intro _ cTail)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left hc_p Entails.rfl
      ir_sep_apply hrepackSrc; rw [show (18446744073709551615#64 : BitVec 64) = vecNoneNicheWord from rfl]
      refine IRReaches.conseq (by
          dsimp only [optSessCost]; simp only [Nat.sub_zero]
          sep_rw [sessionRecordRawOwn_repack m.Block recPtr dqRec prev none hrec368]; sep_perm)
        (sr_b3_ok vecNoneNicheWord dummy336 emp
          ⟨hsret48, by omega, h24Max, htotMax, hpa, hsa, rfl⟩ hab_bnd hab368_336 hallMax hdummy336 (by
            dsimp only [OptSessionStructureOwn]; refine Entails.trans ?_ (sepExists_intro _ dummy336)
            refine pure_sepConj_intro_left ⟨hab24_344, hdummy336⟩ ?_
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm))
    · simp at h
  | some sd =>
    ir_sep_apply (peek_optSessionSome m.Block (recPtr + 24#64) dqRec sd); ir_exists locCap; ir_pure_left hloc63
    ir_enter; ir_steps
    rw [show ConditionHolds .EQ (addPState (BitVec.ofNat 64 locCap) 1#64) = false by
      rw [fuse_add_EQ]; exact ofNat64_add_one_ne_zero hloc63]
    ir_branch_bv h
    · simp at h
    · ir_sep_apply (sepImp_mp (ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 locCap))
        (SessionStructureOwn m.Block (recPtr + 24#64) dqRec sd))
      ir_alloca_split (ab 0), [344, 24]; ir_enter
      ir_call (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
        (ab 0) (recPtr + 24#64) dqRec sd physAvail slotsAvail m.mallocStackNeed chainStack)
      rotate_left 1
      · exact ⟨rfl, rfl, by omega, hcurrBnd sd rfl,
          by dsimp only [srPhysNeed, optSessCost] at hpa; omega, by dsimp only [srSlotsNeed, optSessCost] at hsa; omega⟩
      ir_sep_apply (sessionStructureOwn_reloc_split m.Block (ab 0) (ab 0 + 24#64) sd hab24_344)
      ir_exists w0; ir_exists tail336; ir_pure_left ⟨hw0_ne, ht336⟩; ir_steps
      ir_call (memcpyUninitSpec .full tail336)
      rotate_left 1
      · exact ⟨by rw [ht336]; rfl,
          by rw [show (BitVec.zeroExtend 64 336#32).toNat = 336 from rfl,
                 show BitVec.ofInt 64 368 = 368#64 from rfl]; exact hab368_336,
          by rw [show (BitVec.zeroExtend 64 336#32).toNat = 336 from rfl,
                 show BitVec.ofInt 64 8 = 8#64 from rfl]; bv_omega⟩
      ir_steps; simp only [show BitVec.ofInt 64 368 = 368#64 from rfl, show BitVec.ofInt 64 8 = 8#64 from rfl]
      ir_alloca_reclaim (ab 0), 368, [8, 336, 24]; ir_alloca_split (ab 0), [24, 8, 336]
      refine IRReaches.conseq (by
          dsimp only [optSessCost]
          have hraw := sessionRecordRawOwn_repack m.Block recPtr dqRec prev (some sd) hrec368
          dsimp only [OptSessionStructureOwn] at hraw; sep_rw [hraw]; sep_perm)
        (sr_b3_ok w0 tail336
          ((ptsToU64 (ab 0 + 24#64) .full w0 ∗ ptsTo ((ab 0 + 24#64) + 8#64) .full tail336) -∗
            SessionStructureOwn m.Block (ab 0 + 24#64) .full sd)
          ⟨hsret48, by omega, h24Max, htotMax, hpa, hsa, hw0_ne⟩ hab_bnd hab368_336 hallMax ht336 (by
            dsimp only [OptSessionStructureOwn]; rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by bv_omega]
            exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sepImp_mp _ _)))

end LibsignalBinary.Proofs.Protocol.SessionEncode5VDec
