/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode2 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProstEncodeChainDecomp
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionEncodeVDecMacros

/-!
# `prost::encoding::message::encode::<Chain, Vec<u8>>` (`Protocol.SessionEncode3`, `P034`)

Proves the `0-sorry` top-level `AbiCallOk` contracts (`prost_encode_chain_atom_ok`,
`prost_encode_chain_ctx_ok`, `prost_encode_chain_sym_ok`) for `P034` (`511i`) via `ProofLib.VDec`
(`GeneratedLean.VDec.ProstEncodeChainDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionEncode3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen u32Proto3FieldLen bytesProto3FieldLen nestedMsgFieldLen
  protoMessageKeyEncodedLen messageKeyEncodedLenSpec
  bv_ofNat_add cap_add_one_beq_zero_ne_true ofNat64_eq_zero_iff ofNat64_ne_zero_iff
  encLenMessageKeyAtom message_key_encoded_len_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  protoChainEncodedLen chainEncodedLenSpec encLenChainAtom chain_encoded_len_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeProto3Bytes encodeDelimited
  encodeChainKey encodeOptChainKey encodeMessageKey encodeMessageKey_length
  encodeMessageKeyList encodeChainRaw encodeChainField vecU8CapOwn_pure
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  prostEncodeChainAtom encodeChainRaw_length VecCapFacts vecU8CapOwn_drop_pure
  vecU8CapOwn_close_byte_u8 vecU8CapOwn_drop_copy vecU8CapOwn_close_slice memcpy_cap_pure
  VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest rustVec_repack cap_eq_absurd
  madd_104_eq step_ptr_104_ne_end step_ptr_104_end_eq step_ptr_104_bnd
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open VDec.IR (CalleeEnv IRFnOk IRReaches wpOps_call1)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  irFnOk_abi3 irReaches_noAllocas liftFnAtom_abi_sound_withMaxCalleeStack sepPure_frame_intro
)
open GeneratedLean.VDec.ProstEncodeChainDecomp (
  prostEncodeChainMachCFG prostEncodeChainHints prostEncodeChainIR
  prostEncodeChain_decompiled prostEncodeChain_all64
  prostEncodeChain_ir_0 prostEncodeChain_ir_1 prostEncodeChain_ir_2 prostEncodeChain_ir_3
  prostEncodeChain_ir_4 prostEncodeChain_ir_5 prostEncodeChain_ir_6 prostEncodeChain_ir_7
  prostEncodeChain_ir_8 prostEncodeChain_ir_9 prostEncodeChain_ir_10 prostEncodeChain_ir_11
  prostEncodeChain_ir_12 prostEncodeChain_ir_13 prostEncodeChain_ir_14 prostEncodeChain_ir_15
  prostEncodeChain_ir_16 prostEncodeChain_ir_17 prostEncodeChain_ir_18 prostEncodeChain_ir_19
  prostEncodeChain_ir_20 prostEncodeChain_ir_21 prostEncodeChain_ir_22 prostEncodeChain_ir_23
  prostEncodeChain_ir_24 prostEncodeChain_ir_25 prostEncodeChain_ir_26 prostEncodeChain_ir_27
  prostEncodeChain_ir_28 prostEncodeChain_ir_29 prostEncodeChain_ir_30 prostEncodeChain_ir_31
  prostEncodeChain_ir_32 prostEncodeChain_ir_33 prostEncodeChain_ir_34 prostEncodeChain_ir_35
  prostEncodeChain_ir_36 prostEncodeChain_ir_37 prostEncodeChain_ir_38 prostEncodeChain_ir_39
  prostEncodeChain_ir_40 prostEncodeChain_ir_41 prostEncodeChain_ir_42 prostEncodeChain_ir_43
  prostEncodeChain_ir_44 prostEncodeChain_ir_59
)

/-! ## 1. `AbiSpec` Contract & Callee Environment -/

public section

@[expose] def prostEncodeChainSpec (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (chainPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = chainPtr ∧ rb.x2 = vecPtr ∧
      bs.length + (encodeChainField tag ch).length ≤ cap⌝ ∗
    ProtoChainOwn block chainPtr dq ch ∗
    VecU8CapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    ProtoChainOwn block chainPtr dq ch ∗
    VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeChainField tag ch)

#derive_abi_frames prostEncodeChainSpec

theorem orr_tag_wire2_hw {x0 : BitVec 64} {tag : BitVec 32} (htag : x0.truncate 32 = tag) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 x0 <<< 3))) =
      BitVec.zeroExtend 64 ((tag <<< 3) ||| 2#32) := by
  rw [htag]; ext i _hi; simp [Bool.or_comm]

end

private def prostEncodeChainCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl prostEncodeChainMachCFG.symSigs [
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ val vecPtr bufPtr cap bs, s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun _ => False,
    fun s => ∃ block ptr dq ch, s = abiCallSpec 1 1 (chainEncodedLenSpec block ptr dq ch),
    fun s => ∃ block ptr dq mk, s = abiCallSpec 1 1 (messageKeyEncodedLenSpec block ptr dq mk)
  ]

private theorem prost_encode_chain_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    VDec.Lift.CalleeAbiEnv onExit prostEncodeChainAtom pl ctx 80
      prostEncodeChainMachCFG.symSigs (prostEncodeChainCallees pl) := by
  have hnv : ∀ {t} r, r ∈ prostEncodeChainAtom.relocs →
      (r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26) →
      r.target = t → pl.veneerAt prostEncodeChainAtom.id r.offset = none :=
    fun r _ _ _ => hpl.no_veneers prostEncodeChainAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨dq, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; decide, memcpy_in_rt dq bs hpl hrt⟩
  | 1 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodeVarintCapSpec]; decide, hext.encode_varint_cap_ok val vecPtr bufPtr cap bs⟩
  | 2 => cases h; exact calleeEntryOk_data
  | 3 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨block, ptr, dq, ch, hs⟩ =>
      ⟨_, hs, {}, by dsimp [chainEncodedLenSpec]; decide, chain_encoded_len_atom_ok block ptr dq ch hpl hchLen hmkLen⟩
  | 4 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨block, ptr, dq, mk, hs⟩ =>
      ⟨_, hs, {}, by dsimp [messageKeyEncodedLenSpec]; decide, message_key_encoded_len_atom_ok block ptr dq mk hmkLen⟩
  | _ + 5 => cases h

/-! ## 2. `chain_key` Submessage (`b8..b21`) & `MessageKey` Loop (`b26..b44, b24, b25`) -/

section Se3
variable (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
  (vecPtr bufPtr : BitVec 64) (cap : Nat)
  (ab : VDec.IR.AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)

local notation "SE3" => IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab post

private theorem prost_encode_chain_opt_ck (chainPtr : BitVec 64) (hv : VecCapFacts vecPtr bufPtr cap)
    (optCk : Option ProtoChainKeyData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptChainKey optCk).length + remBytes) ≤ cap)
    (Frame : SepProp) (r0 : BitVec 64)
    (hk : ∀ r0' : BitVec 64, SE3 22 [.i64 chainPtr, .i64 r0', .i64 vecPtr]
      (OptProtoChainKeyOwn block (chainPtr + 72#64) dq optCk ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptChainKey optCk) ∗ Frame)) :
    SE3 8 [.i64 chainPtr, .i64 vecPtr, .i64 r0]
      (OptProtoChainKeyOwn block (chainPtr + 72#64) dq optCk ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  cases optCk with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; ir_exists tail; ir_pure_left ⟨hb32, ht24⟩
    ir_blk prostEncodeChain_ir_8; ir_branch_bv hcmn
    · refine IRReaches.conseq (by
        dsimp only [encodeOptChainKey, OptProtoChainKeyOwn]; rw [List.append_nil]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail))
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hb32, ht24⟩ Entails.rfl))
        sep_perm) (hk _)
    · exfalso; simp [vecNoneNicheWord] at hcmn
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; ir_exists ckPad; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_pure_left ⟨hb32, hpad4⟩
    apply SessionEncodeVDecMacros.irReaches_open_vec (block := block) (ptr := chainPtr + 72#64) (dq := dq) (xs := ck.key)
    · ir_pull_frame
    intro fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpackCk :
        (ptsToU64 (chainPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (chainPtr + 80#64) dq fBuf ∗
         ptsToU64 (chainPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗ VecDataRest block fBuf dq fCap ck.key ∗
         ptsToU32 (chainPtr + 96#64) dq ck.index ∗ ptsTo (chainPtr + 100#64) dq ckPad) ⊢
        OptProtoChainKeyOwn block (chainPtr + 72#64) dq (some ck) := by
      dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad)
      refine pure_sepConj_intro_left ⟨hb32, hpad4⟩ ?_
      have hvec := rustVec_repack block (chainPtr + 72#64) fBuf dq fCap ck.key ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec ⊢; sep_rw [hvec]; sep_perm
    ir_opt_u32_bytes_body
      prostEncodeChain_ir_8, prostEncodeChain_ir_9, prostEncodeChain_ir_10, prostEncodeChain_ir_11,
      prostEncodeChain_ir_12, prostEncodeChain_ir_13, prostEncodeChain_ir_14, prostEncodeChain_ir_15,
      prostEncodeChain_ir_16, prostEncodeChain_ir_17, prostEncodeChain_ir_18, prostEncodeChain_ir_19,
      prostEncodeChain_ir_20, prostEncodeChain_ir_21, 16, 18,
      block, dq, chainPtr, vecPtr, bufPtr, cap, 0x1a#8, ck.index, ck.key, curBs,
      (encodeChainKey ck).length,
      (show (encodeChainKey ck).length = (encodeProto3U32 0x08#8 ck.index ++ encodeProto3Bytes 0x12#8 ck.key).length from rfl),
      (by simp only [encodeOptChainKey, encodeChainKey] at hfit; omega),
      (curBs ++ encodeOptChainKey (some ck)),
      (by simp [encodeDelimited, encodeChainKey, encodeOptChainKey, List.append_assoc]), hv, hc64,
      fCap, fBuf, hfLe, hf63, hfBnd, hpackCk,
      (ptsToU64 (chainPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (chainPtr + 80#64) dq fBuf ∗
       ptsToU64 (chainPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗ VecDataRest block fBuf dq fCap ck.key ∗
       ptsToU32 (chainPtr + 96#64) dq ck.index ∗ ptsTo (chainPtr + 100#64) dq ckPad),
      Frame, hk

private theorem prost_encode_chain_mk_step (curPtr endPtr : BitVec 64) (hv : VecCapFacts vecPtr bufPtr cap)
    (mk0 : ProtoMessageKeyData) (curBs : List (BitVec 8))
    (hfit : curBs.length + (encodeDelimited 0x22#8 (encodeMessageKey mk0)).length ≤ cap)
    (Frame : SepProp)
    (hk25 : ∀ r0' : BitVec 64, SE3 25
      [.i64 curPtr, .i64 endPtr, .i64 r0', .i64 vecPtr, .i64 0x22#64, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64]
      (ProtoMessageKeyOwn block curPtr dq mk0 ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0)) ∗ Frame)) :
    SE3 26 [.i64 vecPtr, .i64 curPtr, .i64 0x22#64, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64, .i64 endPtr]
      (ProtoMessageKeyOwn block curPtr dq mk0 ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  have hmk_len : (encodeMessageKey mk0).length = protoMessageKeyEncodedLen mk0 := encodeMessageKey_length mk0
  have hmk_fit : curBs.length + (1 + varintLen (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0)) +
      protoMessageKeyEncodedLen mk0) ≤ cap := by
    simp only [encodeDelimited, List.length_append, List.length_singleton,
      SessionEncode1.encodeVarint_length, hmk_len] at hfit; omega
  have hmk_lt64 : protoMessageKeyEncodedLen mk0 < 2 ^ 64 := by omega
  refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs (by omega)]; exact Entails.rfl) ?_
  ir_blk prostEncodeChain_ir_26; ir_branch_bv hcap0
  · exfalso; exact cap_eq_absurd (by omega) hc64 hcap0
  ir_blk prostEncodeChain_ir_27
  refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x22#8 hv (by omega)]; exact Entails.rfl) ?_
  refine wpOps_call1 (sym := 4) (R := VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x22#8]) ∗ Frame)
    (spec := abiCallSpec 1 1 (messageKeyEncodedLenSpec block curPtr dq mk0))
    ⟨block, curPtr, dq, mk0, rfl⟩
    (by ir_abi_simp; dsimp only [messageKeyEncodedLenSpec]; exact sepPure_frame_intro ⟨rfl, hmk_lt64⟩ (by ir_pull_frame)) ?_
  intro rvLen; ir_abi_simp; dsimp only [messageKeyEncodedLenSpec]
  ir_pure_left hrv; subst hrv; ir_steps
  have hfit_v0 : curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0))).length ≤ cap := by
    rw [SessionEncode1.encodeVarint_length]; omega
  ir_call_varint (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0)), vecPtr, bufPtr, cap, (curBs ++ [0x22#8])
  let bsHdr := (curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0))
  dsimp only [ProtoMessageKeyOwn]; ir_exists mkPad; ir_pure_left ⟨hcur104, hpad4⟩
  let MkFields : SepProp :=
    RustVecU8Own block curPtr dq mk0.cipherKey ∗ RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
    RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗ RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
    ptsToU32 (curPtr + 96#64) dq mk0.index ∗ ptsTo (curPtr + 100#64) dq mkPad
  have hpackMk : MkFields ⊢ ProtoMessageKeyOwn block curPtr dq mk0 := by
    dsimp only [MkFields, ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ mkPad)
    exact pure_sepConj_intro_left ⟨hcur104, hpad4⟩ (by sep_perm)
  let bs1 := bsHdr ++ encodeProto3U32 0x08#8 mk0.index
  let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 mk0.cipherKey
  let bs3 := bs2 ++ encodeProto3Bytes 0x1a#8 mk0.macKey
  let bs4 := bs3 ++ encodeProto3Bytes 0x22#8 mk0.iv
  have hbs1_len : bs1.length + ((encodeProto3Bytes 0x12#8 mk0.cipherKey).length +
      (encodeProto3Bytes 0x1a#8 mk0.macKey).length + (encodeProto3Bytes 0x22#8 mk0.iv).length +
      (encodeProto3Bytes 0x2a#8 mk0.seed).length) ≤ cap := by
    simp only [bs1, bsHdr, protoMessageKeyEncodedLen, List.length_append, List.length_singleton,
      SessionEncode1.encodeVarint_length, SessionEncode1.encodeProto3U32_length,
      SessionEncode1.encodeProto3Bytes_length] at hmk_fit ⊢; omega
  suffices hk30 : ∀ r0' : BitVec 64, SE3 30
      [.i64 curPtr, .i64 vecPtr, .i64 0x12#64, .i64 0x1a#64, .i64 endPtr, .i64 0x22#64, .i64 r0', .i64 0x08#64]
      (MkFields ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) by
    ir_pure; ir_steps; ir_branch_bv hidx0
    · have hz_i : mk0.index = 0#32 := by simpa [beq_iff_eq] using hidx0
      exact IRReaches.conseq (by rw [show bs1 = bsHdr by simp [bs1, encodeProto3U32, hz_i]]; dsimp only [MkFields, bsHdr]; sep_perm) (hk30 _)
    · have hnz_i : mk0.index ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hidx0
      have hfit_i : bsHdr.length + 1 + (encodeVarint (mk0.index.zeroExtend 64)).length ≤ cap := by
        have : (encodeProto3U32 0x08#8 mk0.index).length = 1 + (encodeVarint (mk0.index.zeroExtend 64)).length := by
          simp [encodeProto3U32, hnz_i]; omega
        simp only [bs1, List.length_append] at hbs1_len; omega
      ir_push_tag_varint prostEncodeChain_ir_28, prostEncodeChain_ir_29,
        vecPtr, bufPtr, cap, 0x08#8, (mk0.index.zeroExtend 64), bsHdr, hv, hc64
      exact IRReaches.conseq (by
        rw [show (bsHdr ++ [0x08#8]) ++ encodeVarint (mk0.index.zeroExtend 64) = bs1 by
          simp [bs1, encodeProto3U32, hnz_i, List.append_assoc]]
        dsimp only [MkFields]; sep_perm) (hk30 _)
  intro r0'
  suffices hk34 : ∀ r0' : BitVec 64, SE3 34
      [.i64 curPtr, .i64 vecPtr, .i64 0x1a#64, .i64 endPtr, .i64 0x22#64, .i64 r0', .i64 0x08#64, .i64 0x12#64]
      (MkFields ∗ VecU8CapOwn vecPtr bufPtr cap bs2 ∗ Frame) by
    dsimp only [MkFields] at hk34 ⊢
    ir_bytes_field prostEncodeChain_ir_30, prostEncodeChain_ir_31, prostEncodeChain_ir_32, prostEncodeChain_ir_33,
      block, dq, vecPtr, bufPtr, cap, curPtr, 0x12#8, mk0.cipherKey, bs1, (by omega), hv, hc64, (hk34 _)
  intro r0'
  suffices hk38 : ∀ r0' : BitVec 64, SE3 38
      [.i64 curPtr, .i64 vecPtr, .i64 endPtr, .i64 0x22#64, .i64 r0', .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64]
      (MkFields ∗ VecU8CapOwn vecPtr bufPtr cap bs3 ∗ Frame) by
    dsimp only [MkFields] at hk38 ⊢
    ir_bytes_field prostEncodeChain_ir_34, prostEncodeChain_ir_35, prostEncodeChain_ir_36, prostEncodeChain_ir_37,
      block, dq, vecPtr, bufPtr, cap, (curPtr + 24#64), 0x1a#8, mk0.macKey, bs2,
      (by simp only [bs2, List.length_append]; omega), hv, hc64, (hk38 _)
  intro r0'
  suffices hk42 : ∀ r0' : BitVec 64, SE3 42
      [.i64 curPtr, .i64 endPtr, .i64 vecPtr, .i64 r0', .i64 0x22#64, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64]
      (MkFields ∗ VecU8CapOwn vecPtr bufPtr cap bs4 ∗ Frame) by
    dsimp only [MkFields] at hk42 ⊢
    ir_bytes_field prostEncodeChain_ir_38, prostEncodeChain_ir_39, prostEncodeChain_ir_40, prostEncodeChain_ir_41,
      block, dq, vecPtr, bufPtr, cap, (curPtr + 48#64), 0x22#8, mk0.iv, bs3,
      (by simp only [bs3, bs2, List.length_append]; omega), hv, hc64, (hk42 _)
  intro r0'
  have hout : bs4 ++ encodeProto3Bytes 0x2a#8 mk0.seed = curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0) := by
    simp [bs4, bs3, bs2, bs1, bsHdr, encodeDelimited, encodeMessageKey, ← hmk_len, List.append_assoc]
  dsimp only [MkFields] at hpackMk ⊢
  ir_bytes_field prostEncodeChain_ir_42, prostEncodeChain_ir_43, prostEncodeChain_ir_44, prostEncodeChain_ir_24,
    block, dq, vecPtr, bufPtr, cap, (curPtr + 72#64), 0x2a#8, mk0.seed, bs4,
    (by simp only [bs4, bs3, bs2, List.length_append]; omega), hv, hc64,
    (IRReaches.conseq (by rw [hout]; sep_rw [hpackMk]; sep_perm) (hk25 _))

private theorem prost_encode_chain_mk_loop (hv : VecCapFacts vecPtr bufPtr cap) :
    ∀ (mks : List ProtoMessageKeyData) (mk0 : ProtoMessageKeyData)
      (curPtr : BitVec 64) (curBs : List (BitVec 8)) (Frame : SepProp),
      104 * (mk0 :: mks).length < 2 ^ 64 →
      curPtr.toNat + 104 * (mk0 :: mks).length ≤ 2 ^ 64 →
      curBs.length + (encodeMessageKeyList (mk0 :: mks)).length ≤ cap →
      (∀ r0' : BitVec 64, SE3 59 [.i64 r0']
        (ProtoMessageKeySliceOwn block curPtr dq (mk0 :: mks) ∗
         VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeMessageKeyList (mk0 :: mks)) ∗ Frame)) →
      SE3 26
        [.i64 vecPtr, .i64 curPtr, .i64 0x22#64, .i64 0x08#64, .i64 0x12#64, .i64 0x1a#64,
         .i64 (curPtr + BitVec.ofNat 64 (104 * (mk0 :: mks).length))]
        (ProtoMessageKeySliceOwn block curPtr dq (mk0 :: mks) ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  intro mks; induction mks with
  | nil =>
    intro mk0 curPtr curBs Frame _ _ hfit hk
    refine IRReaches.conseq (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm) <|
      prost_encode_chain_mk_step pl block dq vecPtr bufPtr cap ab post curPtr
        (curPtr + BitVec.ofNat 64 (104 * [mk0].length)) hv mk0 curBs
        (by simpa [encodeMessageKeyList] using hfit) (emp ∗ Frame) fun r0' => ?_
    ir_blk prostEncodeChain_ir_25; ir_branch_bv hdone
    · exact IRReaches.conseq (by dsimp only [ProtoMessageKeySliceOwn, encodeMessageKeyList]; rw [List.append_nil]; sep_perm) (hk _)
    · exfalso; simp [show curPtr + 0x68#64 = curPtr + BitVec.ofNat 64 (104 * [mk0].length) from rfl] at hdone
  | cons mk1 rest ih =>
    intro mk0 curPtr curBs Frame hr hbnd hfit hk
    have hfit0 : curBs.length + (encodeDelimited 0x22#8 (encodeMessageKey mk0)).length ≤ cap := by
      simp only [encodeMessageKeyList, List.length_append] at hfit; omega
    refine IRReaches.conseq (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm) <|
      prost_encode_chain_mk_step pl block dq vecPtr bufPtr cap ab post curPtr
        (curPtr + BitVec.ofNat 64 (104 * (mk0 :: mk1 :: rest).length)) hv mk0 curBs hfit0
        (ProtoMessageKeySliceOwn block (curPtr + 104#64) dq (mk1 :: rest) ∗ Frame) fun r0' => ?_
    ir_blk prostEncodeChain_ir_25; ir_branch_bv hdone
    · exfalso
      exact Bool.noConfusion (hdone.symm.trans (step_ptr_104_ne_end (curPtr := curPtr)
        (restLen := (mk1 :: rest).length) (by simp) (by simp at hr ⊢; omega)))
    · rw [List.length_cons, step_ptr_104_end_eq curPtr (restLen := (mk1 :: rest).length)]
      let nextBs := curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0)
      have hcat : nextBs ++ encodeMessageKeyList (mk1 :: rest) = curBs ++ encodeMessageKeyList (mk0 :: mk1 :: rest) := by
        simp [nextBs, encodeMessageKeyList, List.append_assoc]
      refine IRReaches.conseq (by sep_perm) <|
        ih mk1 (curPtr + 104#64) nextBs (ProtoMessageKeyOwn block curPtr dq mk0 ∗ Frame)
          (by simp at hr ⊢; omega)
          (step_ptr_104_bnd (curPtr := curPtr) (restLen := (mk1 :: rest).length) (by simp) (by simp at hbnd ⊢; omega))
          (by simp only [nextBs, encodeMessageKeyList, List.length_append] at hfit ⊢; omega)
          (fun r0' => IRReaches.conseq (by rw [hcat]; dsimp only [ProtoMessageKeySliceOwn]; sep_perm) (hk r0'))

end Se3

/-! ## 3. Main `LowIR` Proof & Top-Level `P034` Contracts -/

private theorem prost_encode_chain_ir_ok (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8)) :
    IRFnOk prostEncodeChainIR (prostEncodeChainCallees pl)
      (abiCallSpec 3 1 (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs)) := by
  apply irFnOk_abi3; intro ab a0 a1 a2; apply irReaches_noAllocas rfl
  dsimp only [prostEncodeChainIR, prostEncodeChainSpec]
  ir_pure_left ⟨htag, hx1, hx2, hfit⟩; subst a1; subst a2
  ir_sep_apply (vecU8CapOwn_pure vecPtr bufPtr cap bs); ir_pure_left ⟨hv24, _, hpos, hc63, hbne, hbbd⟩
  have hv : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hpos, hc63, hbne, hbbd⟩
  have hc64 : cap < 2 ^ 64 := by omega
  let keyVal := ((tag <<< 3) ||| 2#32).zeroExtend 64
  have hch_len_eq : (encodeChainRaw ch).length = protoChainEncodedLen ch := encodeChainRaw_length ch
  have hfit_exp : bs.length + ((encodeVarint keyVal).length +
      (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length +
      (encodeChainRaw ch).length) ≤ cap := by simpa [encodeChainField, keyVal, Nat.add_assoc] using hfit
  have hch_lt64 : protoChainEncodedLen ch < 2 ^ 64 := by omega
  ir_blk prostEncodeChain_ir_0; rw [htag, BitVec.or_comm 2#32 (tag <<< 3)]
  ir_call_varint keyVal, vecPtr, bufPtr, cap, bs; ir_steps
  refine wpOps_call1 (sym := 3) (R := VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint keyVal))
    (spec := abiCallSpec 1 1 (chainEncodedLenSpec block chainPtr dq ch)) ⟨block, chainPtr, dq, ch, rfl⟩
    (by ir_abi_simp; dsimp only [chainEncodedLenSpec]; exact sepPure_frame_intro ⟨rfl, hch_lt64⟩ (by ir_pull_frame)) ?_
  intro rvChLen; ir_abi_simp; dsimp only [chainEncodedLenSpec]
  ir_pure_left hrv; subst hrv; ir_steps; rw [← hch_len_eq]
  have hfit_l0 : (bs ++ encodeVarint keyVal).length +
      (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length ≤ cap := by
    simp only [List.length_append]; omega
  ir_call_varint (BitVec.ofNat 64 (encodeChainRaw ch).length), vecPtr, bufPtr, cap, (bs ++ encodeVarint keyVal)
  let bs0 := bs ++ encodeVarint keyVal ++ encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)
  let bs1 := bs0 ++ encodeProto3Bytes 0x0a#8 ch.senderRatchetKey
  let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate
  let bs3 := bs2 ++ encodeOptChainKey ch.chainKey
  have hfit_srk : bs0.length +
      ((encodeProto3Bytes 0x0a#8 ch.senderRatchetKey).length +
       (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate).length +
       ((encodeOptChainKey ch.chainKey).length + (encodeMessageKeyList ch.messageKeys).length)) ≤ cap := by
    simpa [bs0, encodeChainRaw, List.length_append, Nat.add_assoc] using hfit_exp
  dsimp only [ProtoChainOwn]; ir_pure_left hch104
  refine VDec.IR.wpOps.conseq (by rw [rustVecU8Own_eq_dataRest block chainPtr dq ch.senderRatchetKey]; sep_perm) ?_
  ir_exists srkCap; ir_exists srkBuf; ir_pure_left ⟨hsrk24, hsrkLe, hsrk63, hsrkNe, hsrkBnd⟩
  have hrepSrk := rustVec_repack block chainPtr srkBuf dq srkCap ch.senderRatchetKey
    ⟨hsrk24, hsrkLe, hsrk63, hsrkNe, hsrkBnd⟩
  let postCh := fun rv => VDec.Lift.abiCallPost
    (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) [.i64 a0, .i64 chainPtr, .i64 vecPtr] 1 rv
  suffices hk4 : ∀ r0' : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab postCh 4
      [.i64 chainPtr, .i64 vecPtr, .i64 r0']
      (RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
       RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
       VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys ∗
       OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗ VecU8CapOwn vecPtr bufPtr cap bs1) by
    ir_pure; ir_steps; ir_branch_bv hz0
    · have hz : ch.senderRatchetKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz0
      exact IRReaches.conseq (by rw [show bs1 = bs0 by simp [bs1, encodeProto3Bytes, hz]]; dsimp only [bs0]; sep_rw [hrepSrk]; sep_perm) (hk4 _)
    · have hnz : ch.senderRatchetKey.length ≠ 0 := fun hz => by simp [hz] at hz0
      ir_bytes_body prostEncodeChain_ir_1, prostEncodeChain_ir_2, prostEncodeChain_ir_3,
        block, dq, vecPtr, bufPtr, cap, 0x0a#8, ch.senderRatchetKey, bs0, hnz, (by omega),
        hv, hc64, srkCap, srkBuf, hsrkLe, hsrk63, hsrkBnd
      exact IRReaches.conseq (by
        rw [show ((bs0 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 ch.senderRatchetKey.length)) ++ ch.senderRatchetKey = bs1 by
          simp [bs1, encodeProto3Bytes, hnz, List.append_assoc]]
        sep_rw [hrepSrk]; sep_perm) (hk4 _)
  intro r0'
  suffices hk8 : ∀ r0' : BitVec 64, IRReaches prostEncodeChainIR (prostEncodeChainCallees pl) ab postCh 8
      [.i64 chainPtr, .i64 vecPtr, .i64 r0']
      (OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗ VecU8CapOwn vecPtr bufPtr cap bs2 ∗
       (RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
        RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys)) by
    ir_bytes_field prostEncodeChain_ir_4, prostEncodeChain_ir_5, prostEncodeChain_ir_6, prostEncodeChain_ir_7,
      block, dq, vecPtr, bufPtr, cap, (chainPtr + 24#64), 0x12#8, ch.senderRatchetKeyPrivate, bs1,
      (by simp only [bs1, List.length_append]; omega), hv, hc64, (hk8 _)
  intro r0'
  refine prost_encode_chain_opt_ck pl block dq vecPtr bufPtr cap ab postCh chainPtr hv ch.chainKey bs2
    (encodeMessageKeyList ch.messageKeys).length (by simp only [bs2, bs1, List.length_append]; omega) _ r0' fun r0' => ?_
  have hout_all : bs3 ++ encodeMessageKeyList ch.messageKeys = bs ++ encodeChainField tag ch := by
    simp [bs3, bs2, bs1, bs0, keyVal, encodeChainField, encodeChainRaw, List.append_assoc]
  dsimp only [VecProtoMessageKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_exists mkCap; ir_exists mkBuf; ir_pure_left hmkBnd
  have hpackCh :
      (ptsToU64 (chainPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (chainPtr + 56#64) dq mkBuf ∗
       ptsToU64 (chainPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
       (if mkCap = 0 then emp else ProtoMessageKeySliceOwn block mkBuf dq ch.messageKeys ∗
         (if dq = .full then ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (mkCap - ch.messageKeys.length)) ∗ block mkBuf (104 * mkCap) else emp)) ∗
       RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
       RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
       OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey) ⊢ ProtoChainOwn block chainPtr dq ch := by
    dsimp only [ProtoChainOwn, VecProtoMessageKeyOwn]; refine pure_sepConj_intro_left hch104 ?_
    refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left _ (sepExists_intro _ mkCap))))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left _ (sepExists_intro _ mkBuf))))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hmkBnd Entails.rfl))))
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  cases hmks : ch.messageKeys with
  | nil =>
    simp only [hmks, List.length_nil] at hmkBnd hout_all hpackCh ⊢
    rw [encodeMessageKeyList, List.append_nil] at hout_all
    ir_blk prostEncodeChain_ir_22; ir_branch_bv hmk0
    · ir_blk prostEncodeChain_ir_59; dsimp only [postCh]; ir_abi_simp; dsimp only [prostEncodeChainSpec]
      dsimp only [bs3] at hout_all; rw [hout_all]; sep_rw [hpackCh]; sep_perm
    · exfalso; simp at hmk0
  | cons mk0 mksRest =>
    have hmkCap_ne : mkCap ≠ 0 := by simp [hmks] at hmkBnd; omega
    simp only [hmks, hmkCap_ne, ↓reduceIte] at hmkBnd hout_all hpackCh ⊢
    ir_blk prostEncodeChain_ir_22; ir_branch_bv hmk0
    · exfalso; have hz := (ofNat64_eq_zero_iff (by simp [List.length_cons] at hmkBnd ⊢; omega)).mp hmk0; simp at hz
    ir_blk prostEncodeChain_ir_23
    rw [show BitVec.zeroExtend 64 34#32 = 0x22#64 from rfl, show BitVec.zeroExtend 64 8#32 = 0x08#64 from rfl,
      show BitVec.zeroExtend 64 18#32 = 0x12#64 from rfl, show BitVec.zeroExtend 64 26#32 = 0x1a#64 from rfl,
      show mkBuf + BitVec.ofNat 64 (mk0 :: mksRest).length * BitVec.zeroExtend 64 104#32 =
          mkBuf + BitVec.ofNat 64 (104 * (mk0 :: mksRest).length) by
        rw [BitVec.add_comm]; exact madd_104_eq mkBuf (by simp [List.length_cons] at hmkBnd ⊢; omega)]
    refine IRReaches.conseq (by sep_perm) <|
      prost_encode_chain_mk_loop pl block dq vecPtr bufPtr cap ab postCh hv
        mksRest mk0 mkBuf bs3 _ (by simp at hmkBnd ⊢; omega) (by simp at hmkBnd ⊢; omega)
        (by rw [← hmks]; simp only [bs3, bs2, bs1, List.length_append]; omega) fun r0' => ?_
    ir_blk prostEncodeChain_ir_59; dsimp only [postCh]; ir_abi_simp; dsimp only [prostEncodeChainSpec]
    rw [hout_all]; sep_rw [hpackCh]; sep_perm

public theorem prost_encode_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl) (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostEncodeChainAtom.id) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) :=
  liftFnAtom_abi_sound_withMaxCalleeStack prostEncodeChainAtom prostEncodeChainMachCFG
    prostEncodeChainHints prostEncodeChainIR (prostEncodeChainCallees pl)
    (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) 3 1 80
    hcode prostEncodeChain_decompiled prostEncodeChain_all64 rfl rfl rfl rfl {}
    (prost_encode_chain_callees_ok m hpl hchLen hmkLen hrt hext)
    (prost_encode_chain_ir_ok pl block tag chainPtr vecPtr bufPtr dq ch cap bs)

public theorem prost_encode_chain_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostEncodeChainAtom.id) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) :=
  prost_encode_chain_atom_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs hpl
    (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)) hrt hext

public theorem prost_encode_chain_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr prostEncodeChainAtom.id)
    (m : MallocngIface onExit pl) (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) :=
  hsym ▸ prost_encode_chain_ctx_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs hpl hcodecs hsess hrt hext

end LibsignalBinary.Proofs.Protocol.SessionEncode3
