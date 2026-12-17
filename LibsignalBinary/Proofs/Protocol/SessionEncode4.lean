/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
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
import GeneratedLean.VDec.SessionEncodeRawDecomp
import LibsignalBinary.Proofs.Protocol.SessionEncode3
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionEncodeVDecMacros

/-!
# `SessionStructure::encode_raw` (`Protocol.SessionEncode4`, `P030`)

Proves `0-sorry` `AbiCallOk` contracts for `P030`:
`<SessionStructure as prost::Message>::encode_raw::<Vec<u8>>` (`697` instructions) via
`ProofLib.VDec` (`GeneratedLean.VDec.SessionEncodeRawDecomp`) on both `SessionStructureU32Own`
and `SessionStructureOwn` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionEncode4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptProtoChainKeyOwn VecProtoMessageKeyOwn
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn
  ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen u32Proto3FieldLen optU32FieldLen bytesProto3FieldLen
  i32Proto3FieldLen u64Proto3FieldLen nestedMsgFieldLen optU32Tag
  bv_ofNat_add cap_add_one_beq_zero_ne_true
  ofNat64_eq_zero_iff ofNat64_ne_zero_iff encLenMessageKeyAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (protoPendingPreKeyEncodedLen encLenChainAtom)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeOptU32 encodeProto3Bytes encodeProto3I32 encodeProto3U64
  encodeDelimited encodeChainField encodeChainField_6 encodeChainField_7
  encodeOptChain encodeChainList encodePendingPreKey encodeOptPendingPreKey
  encodePendingKyber encodeOptPendingKyber encodeSessionStructure
  OptPendingPreKeyU32Own SessionStructureU32Own vecU8CapOwn_pure
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  prostEncodeChainAtom encodePendingPreKey_length VecCapFacts vecU8CapOwn_drop_pure
  vecU8CapOwn_close_byte_u8 vecU8CapOwn_drop_copy vecU8CapOwn_close_slice memcpy_cap_pure
  VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest rustVec_repack cap_eq_absurd
  hw_varint_plus_one_vdec hw_bytes_field_len_vdec signExtend_truncate_32 sub_104_mul_succ mul_104_eq
)
open LibsignalBinary.Proofs.Protocol.SessionEncode3 (prostEncodeChainSpec prost_encode_chain_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Generated.Protocol (
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtom
)
open VDec.IR (CalleeEnv IRFnOk IRReaches wpOps_call1)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  irFnOk_abi2 irReaches_noAllocas liftFnAtom_abi_sound_withMaxCalleeStack sepPure_frame_intro
)
open GeneratedLean.VDec.SessionEncodeRawDecomp (
  sessionEncodeRawMachCFG sessionEncodeRawHints sessionEncodeRawIR
  sessionEncodeRaw_decompiled sessionEncodeRaw_all64
  sessionEncodeRaw_ir_0 sessionEncodeRaw_ir_1 sessionEncodeRaw_ir_2 sessionEncodeRaw_ir_3
  sessionEncodeRaw_ir_4 sessionEncodeRaw_ir_5 sessionEncodeRaw_ir_6 sessionEncodeRaw_ir_7
  sessionEncodeRaw_ir_8 sessionEncodeRaw_ir_9 sessionEncodeRaw_ir_10 sessionEncodeRaw_ir_11
  sessionEncodeRaw_ir_12 sessionEncodeRaw_ir_13 sessionEncodeRaw_ir_14 sessionEncodeRaw_ir_15
  sessionEncodeRaw_ir_16 sessionEncodeRaw_ir_17 sessionEncodeRaw_ir_18 sessionEncodeRaw_ir_19
  sessionEncodeRaw_ir_20 sessionEncodeRaw_ir_21 sessionEncodeRaw_ir_22 sessionEncodeRaw_ir_23
  sessionEncodeRaw_ir_24 sessionEncodeRaw_ir_25 sessionEncodeRaw_ir_26 sessionEncodeRaw_ir_27
  sessionEncodeRaw_ir_28 sessionEncodeRaw_ir_29 sessionEncodeRaw_ir_30 sessionEncodeRaw_ir_31
  sessionEncodeRaw_ir_32 sessionEncodeRaw_ir_33 sessionEncodeRaw_ir_34 sessionEncodeRaw_ir_35
  sessionEncodeRaw_ir_36 sessionEncodeRaw_ir_37 sessionEncodeRaw_ir_38 sessionEncodeRaw_ir_39
  sessionEncodeRaw_ir_40 sessionEncodeRaw_ir_41 sessionEncodeRaw_ir_42 sessionEncodeRaw_ir_43
  sessionEncodeRaw_ir_44 sessionEncodeRaw_ir_45 sessionEncodeRaw_ir_46 sessionEncodeRaw_ir_47
  sessionEncodeRaw_ir_48 sessionEncodeRaw_ir_49 sessionEncodeRaw_ir_50 sessionEncodeRaw_ir_51
  sessionEncodeRaw_ir_52 sessionEncodeRaw_ir_53 sessionEncodeRaw_ir_54 sessionEncodeRaw_ir_55
  sessionEncodeRaw_ir_56 sessionEncodeRaw_ir_57 sessionEncodeRaw_ir_58 sessionEncodeRaw_ir_59
  sessionEncodeRaw_ir_60 sessionEncodeRaw_ir_61 sessionEncodeRaw_ir_62 sessionEncodeRaw_ir_63
  sessionEncodeRaw_ir_64 sessionEncodeRaw_ir_65 sessionEncodeRaw_ir_66 sessionEncodeRaw_ir_67
  sessionEncodeRaw_ir_68 sessionEncodeRaw_ir_69 sessionEncodeRaw_ir_70 sessionEncodeRaw_ir_71
  sessionEncodeRaw_ir_72 sessionEncodeRaw_ir_73 sessionEncodeRaw_ir_74 sessionEncodeRaw_ir_75
)

public abbrev sessionStructureEncodeRawAtom :=
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtom

/-! ## 1. `AbiSpec` Definitions & VDec Callee Environment -/

@[expose] public def sessionStructureEncodeRawU32Spec (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = vecPtr ∧ bs.length + (encodeSessionStructure sd).length ≤ cap⌝ ∗
    SessionStructureU32Own block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SessionStructureU32Own block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeSessionStructure sd)

public abbrev sessionStructureEncodeRawSpec := sessionStructureEncodeRawU32Spec

private def sessionEncodeRawCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl sessionEncodeRawMachCFG.symSigs [
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ val vecPtr bufPtr cap bs, s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun s => ∃ block tag chainPtr vecPtr bufPtr dq ch cap bs,
      s = abiCallSpec 3 1 (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs),
    fun _ => False
  ]

private theorem session_encode_raw_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hchEnc : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl) (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hext : ProtocolProstPrimitives onExit pl ctx m) :
    VDec.Lift.CalleeAbiEnv onExit sessionStructureEncodeRawAtom pl ctx 176
      sessionEncodeRawMachCFG.symSigs (sessionEncodeRawCallees pl) := by
  have hnv : ∀ {t} r, r ∈ sessionStructureEncodeRawAtom.relocs →
      (r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26) →
      r.target = t → pl.veneerAt sessionStructureEncodeRawAtom.id r.offset = none :=
    fun r _ _ _ => hpl.no_veneers sessionStructureEncodeRawAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨dq, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; decide, memcpy_in_rt dq bs hpl hrt⟩
  | 1 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodeVarintCapSpec]; decide, hext.encode_varint_cap_ok val vecPtr bufPtr cap bs⟩
  | 2 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨block, tag, chainPtr, vecPtr, bufPtr, dq, ch, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodeChainSpec]; decide,
        prost_encode_chain_atom_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs hpl hchEnc hchLen hmkLen hrt hext⟩
  | 3 => cases h; exact calleeEntryOk_data
  | _ + 4 => cases h

local macro "ir_call_chain" block:term "," tag:term "," chainPtr:term "," vecPtr:term "," bufPtr:term ","
    dq:term "," ch:term "," cap:term "," bs:term : tactic => `(tactic| (
  apply wpOps_call1 (sym := 2)
    (spec := abiCallSpec 3 1 (prostEncodeChainSpec $block $tag $chainPtr $vecPtr $bufPtr $dq $ch $cap $bs))
  · exact ⟨$block, $tag, $chainPtr, $vecPtr, $bufPtr, $dq, $ch, $cap, $bs, rfl⟩
  · ir_abi_simp; dsimp only [prostEncodeChainSpec]
    apply sepPure_frame_intro ⟨rfl, rfl, rfl, by (try simp only [List.length_append, List.length_singleton]); omega⟩
    ir_pull_frame
  intro _rvChain; ir_abi_simp; dsimp only [prostEncodeChainSpec]))

/-! ## 2. `receiverChains` Loop (`b22`), `pendingPreKey` (`b23..b46`), & `pendingKyberPreKey` (`b57..b70`) -/

private theorem optPendingPreKey_some_open (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (p : ProtoPendingPreKeyData) :
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) ⊢
      ∃ₛ padEnd : List (BitVec 8), ∃ₛ pkW1 : BitVec 32,
        ⌜(selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (∀ v, p.preKeyId = some v → pkW1 = v)⌝ ∗
        RustVecU8Own block (selfPtr + 248#64) dq p.baseKey ∗
        ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗ ptsToU32 (selfPtr + 276#64) dq pkW1 ∗
        ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
        ptsTo (selfPtr + 292#64) dq padEnd := by
  dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb48, hpe4⟩ => ?_
  cases hpk : p.preKeyId with
  | none =>
    dsimp only [optU32Tag]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsTo (selfPtr + 276#64) dq padId) ∗ _) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun padId => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hpi4 => ?_
    have hw1 : leBytes32 (word32OfBytesLE padId 0) = padId := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; exact List.take_of_length_le (by simp [hpi4])
    refine Entails.trans ?_ (sepExists_intro (fun pe => ∃ₛ w, _) padEnd)
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE padId 0))
    refine pure_sepConj_intro_left ⟨hb48, hpe4, fun _ h => by cases h⟩ ?_; dsimp only [ptsToU32]; rw [hw1]; sep_perm
  | some idVal =>
    dsimp only [optU32Tag]
    refine Entails.trans ?_ (sepExists_intro (fun pe => ∃ₛ w, _) padEnd)
    refine Entails.trans ?_ (sepExists_intro _ idVal)
    exact pure_sepConj_intro_left ⟨hb48, hpe4, fun _ h => Option.some.inj h⟩ (by sep_perm)

private theorem optPendingPreKey_some_close (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (p : ProtoPendingPreKeyData) (padEnd : List (BitVec 8)) (pkW1 : BitVec 32)
    (hb48 : (selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64) (hpe4 : padEnd.length = 4)
    (hpkInv : ∀ v, p.preKeyId = some v → pkW1 = v) :
    (RustVecU8Own block (selfPtr + 248#64) dq p.baseKey ∗ ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗
     ptsToU32 (selfPtr + 276#64) dq pkW1 ∗ ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗
     ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗ ptsTo (selfPtr + 292#64) dq padEnd) ⊢
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) := by
  dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ padEnd); refine pure_sepConj_intro_left ⟨hb48, hpe4⟩ ?_
  cases hpk : p.preKeyId with
  | none =>
    dsimp only [optU32Tag]
    have hpackId : (ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsToU32 (selfPtr + 276#64) dq pkW1) ⊢
        (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsTo (selfPtr + 276#64) dq padId) := by
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 pkW1))
      exact pure_sepConj_intro_left rfl Entails.rfl
    sep_rw [hpackId]; sep_perm
  | some idVal => dsimp only [optU32Tag]; obtain rfl := hpkInv idVal hpk; sep_perm

section Se4
variable {pl : LinkPlacement} {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
  {selfPtr vecPtr bufPtr : BitVec 64} {cap : Nat}
  {ab : VDec.IR.AllocaId → BitVec 64} {post : List VDec.IR.Val → SepProp}

local notation "SE4" => IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post

private theorem ss_receiver_chains_loop :
    ∀ (chs : List ProtoChainData) (ch0 : ProtoChainData) (curPtr : BitVec 64) (curBs : List (BitVec 8)) (Frame : SepProp),
      104 * (ch0 :: chs).length < 2 ^ 64 →
      curBs.length + (encodeChainList (ch0 :: chs)).length ≤ cap →
      SE4 23 [.i64 selfPtr, .i64 vecPtr]
        (ProtoChainSliceOwn block curPtr dq (ch0 :: chs) ∗
         VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeChainList (ch0 :: chs)) ∗ Frame) →
      SE4 22 [.i64 vecPtr, .i64 curPtr, .i64 (BitVec.ofNat 64 (104 * (ch0 :: chs).length)), .i64 selfPtr]
        (ProtoChainSliceOwn block curPtr dq (ch0 :: chs) ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  intro chs; induction chs with
  | nil =>
    intro ch0 curPtr curBs Frame _ hfit hk
    have hfit0 : curBs.length + (encodeChainField 7#32 ch0).length ≤ cap := by simpa [encodeChainList, encodeChainField_7] using hfit
    refine IRReaches.conseq (by dsimp only [ProtoChainSliceOwn]; sep_perm) ?_
    ir_blk sessionEncodeRaw_ir_22; ir_call_chain block, 7#32, curPtr, vecPtr, bufPtr, dq, ch0, cap, curBs
    ir_steps; ir_branch_bv hne
    · exfalso; simp at hne
    · exact IRReaches.conseq (by dsimp only [ProtoChainSliceOwn, encodeChainList]; rw [List.append_nil, ← encodeChainField_7]; sep_perm) hk
  | cons ch1 rest ih =>
    intro ch0 curPtr curBs Frame hr hfit hk
    have hfit0 : curBs.length + (encodeChainField 7#32 ch0).length ≤ cap := by
      simp only [encodeChainList, List.length_append] at hfit; rw [encodeChainField_7]; omega
    refine IRReaches.conseq (by dsimp only [ProtoChainSliceOwn]; sep_perm) ?_
    ir_blk sessionEncodeRaw_ir_22; ir_call_chain block, 7#32, curPtr, vecPtr, bufPtr, dq, ch0, cap, curBs
    ir_steps; ir_branch_bv hne
    · rw [List.length_cons, sub_104_mul_succ (k := (ch1 :: rest).length) (by simpa using hr)]
      let nextBs := curBs ++ encodeChainField 7#32 ch0
      have hcat : nextBs ++ encodeChainList (ch1 :: rest) = curBs ++ encodeChainList (ch0 :: ch1 :: rest) := by
        simp [nextBs, encodeChainList, encodeChainField_7, List.append_assoc]
      refine IRReaches.conseq (by dsimp only [ProtoChainSliceOwn, nextBs]; sep_perm) <|
        ih ch1 (curPtr + 104#64) nextBs (ProtoChainOwn block curPtr dq ch0 ∗ Frame)
          (by simp at hr ⊢; omega) (by simp only [nextBs, encodeChainList, encodeChainField_7, List.length_append] at hfit ⊢; omega)
          (IRReaches.conseq (by rw [hcat]; dsimp only [ProtoChainSliceOwn]; sep_perm) hk)
    · exfalso
      have hsub := sub_104_mul_succ (k := (ch1 :: rest).length) (by simpa using hr)
      have hne' : BitVec.ofNat 64 (104 * ((ch1 :: rest).length + 1)) = 104#64 := by simpa [bne_eq_false_iff_eq, List.length_cons] using hne
      have h0 : BitVec.ofNat 64 (104 * (ch1 :: rest).length) = 0#64 := by rw [← hsub, hne']; rfl
      have h := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [List.length_cons] at hr ⊢; omega)] at h; simp at h

private theorem ss_pending_prekey_ir (hv : VecCapFacts vecPtr bufPtr cap)
    (optPpk : Option ProtoPendingPreKeyData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptPendingPreKey optPpk).length + remBytes) ≤ cap) (Frame : SepProp)
    (hk : SE4 47 [.i64 selfPtr, .i64 vecPtr]
      (OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq optPpk ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptPendingPreKey optPpk) ∗ Frame)) :
    SE4 23 [.i64 selfPtr, .i64 vecPtr]
      (OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq optPpk ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  cases optPpk with
  | none =>
    dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]; ir_exists tail; ir_pure_left ⟨hb48, ht40⟩
    ir_blk sessionEncodeRaw_ir_23; ir_branch_bv hcmn
    · refine IRReaches.conseq (by
        dsimp only [encodeOptPendingPreKey, OptPendingPreKeyU32Own, OptPendingPreKeyOwn]; rw [List.append_nil]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail))
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hb48, ht40⟩ Entails.rfl))
        sep_perm) hk
    · exfalso; simp [vecNoneNicheWord] at hcmn
  | some p =>
    ir_sep_apply (optPendingPreKey_some_open block selfPtr dq p)
    ir_exists padEnd; ir_exists pkW1; ir_pure_left ⟨hb48, hpe4, hpkInv⟩
    apply SessionEncodeVDecMacros.irReaches_open_vec (block := block) (ptr := selfPtr + 248#64) (dq := dq) (xs := p.baseKey)
    · ir_pull_frame
    intro fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    let PpkFlat : SepProp :=
      ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (selfPtr + 256#64) dq fBuf ∗
      ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ VecDataRest block fBuf dq fCap p.baseKey ∗
      ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗ ptsToU32 (selfPtr + 276#64) dq pkW1 ∗
      ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
      ptsTo (selfPtr + 292#64) dq padEnd
    have hpackPpk : PpkFlat ⊢ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) := by
      dsimp only [PpkFlat]
      have hvec := rustVec_repack block (selfPtr + 248#64) fBuf dq fCap p.baseKey ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec; sep_rw [hvec]
      exact Entails.trans (by sep_perm) (optPendingPreKey_some_close block selfPtr dq p padEnd pkW1 hb48 hpe4 hpkInv)
    have hppk_len := encodePendingPreKey_length p
    have hppl : protoPendingPreKeyEncodedLen p = optU32FieldLen p.preKeyId + bytesProto3FieldLen p.baseKey.length +
        i32Proto3FieldLen p.signedPreKeyId + u64Proto3FieldLen p.timestamp := rfl
    have hppk_fit : curBs.length + (1 + varintLen (BitVec.ofNat 64 (protoPendingPreKeyEncodedLen p)) +
        protoPendingPreKeyEncodedLen p + remBytes) ≤ cap := by
      rw [encodeOptPendingPreKey, encodeDelimited, List.length_append, List.length_append,
        List.length_singleton, SessionEncode1.encodeVarint_length, hppk_len] at hfit; omega
    have hppk_lt : protoPendingPreKeyEncodedLen p < 2 ^ 64 := by omega
    let bsHdr := curBs ++ [0x4a#8] ++ encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)
    let bs1 := bsHdr ++ encodeOptU32 0x08#8 p.preKeyId
    let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 p.baseKey
    let bs3 := bs2 ++ encodeProto3I32 0x18#8 p.signedPreKeyId
    have hbsHdr_fit : bsHdr.length + protoPendingPreKeyEncodedLen p ≤ cap := by
      simp only [bsHdr, List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length, hppk_len]; omega
    let bkN := BitVec.ofNat 64 p.baseKey.length
    let bkL := BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length)
    let pkL := BitVec.ofNat 64 (optU32FieldLen p.preKeyId)
    let spkL := BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId)
    let spk64 := p.signedPreKeyId.signExtend 64
    let tag64 := (optU32Tag p.preKeyId).zeroExtend 64
    suffices hk37 : SE4 37 [.i64 bkN, .i64 spk64, .i64 vecPtr, .i64 selfPtr, .i64 p.timestamp]
        (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) by
      have hk_after_varint :
          (optU32Tag p.preKeyId ≠ 0#32 → SE4 35 [.i64 vecPtr, .i64 selfPtr, .i64 bkN, .i64 spk64, .i64 p.timestamp]
            (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame)) ∧
          (optU32Tag p.preKeyId = 0#32 → SE4 37 [.i64 bkN, .i64 spk64, .i64 vecPtr, .i64 selfPtr, .i64 p.timestamp]
            (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame)) := by
        constructor
        · intro htagNz; cases hpk : p.preKeyId with
          | none => simp [hpk, optU32Tag] at htagNz
          | some id =>
            have hpkEq : pkW1 = id := hpkInv id hpk
            have hfit_id : bsHdr.length + (1 + (encodeVarint (id.zeroExtend 64)).length) ≤ cap := by
              have : optU32FieldLen (some id) = 1 + varintLen (id.zeroExtend 64) := rfl
              rw [hpk] at hppl; rw [SessionEncode1.encodeVarint_length]; omega
            dsimp only [PpkFlat]; rw [hpkEq]
            ir_push_tag_varint sessionEncodeRaw_ir_35, sessionEncodeRaw_ir_36,
              vecPtr, bufPtr, cap, 0x08#8, (id.zeroExtend 64), bsHdr, hv, hc64
            exact IRReaches.conseq (by
              rw [show (bsHdr ++ [0x08#8]) ++ encodeVarint (id.zeroExtend 64) = bs1 by
                simp [bs1, hpk, encodeOptU32, List.append_assoc], ← hpkEq]
              dsimp only [PpkFlat]; sep_perm) hk37
        · intro htagZ; cases hpk : p.preKeyId with
          | some _ => simp [hpk, optU32Tag] at htagZ
          | none => exact IRReaches.conseq (by rw [show bs1 = bsHdr by simp [bs1, hpk, encodeOptU32]]; sep_perm) hk37
      have hfit_vl : curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)).length ≤ cap := by
        rw [SessionEncode1.encodeVarint_length, hppk_len]; omega
      let P_hdr : SepProp := PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x4a#8]) ∗ Frame
      have hk_ts :
          (p.timestamp ≠ 0#64 → SE4 29 [.i64 p.timestamp, .i64 bkL, .i64 pkL, .i64 spkL, .i64 vecPtr, .i64 tag64, .i64 selfPtr, .i64 bkN, .i64 spk64] P_hdr) ∧
          (p.timestamp = 0#64 → SE4 34 [.i64 bkL, .i64 pkL, .i64 spkL, .i64 vecPtr, .i64 tag64, .i64 bkN, .i64 selfPtr, .i64 spk64, .i64 p.timestamp] P_hdr) := by
        constructor
        · intro htsNz
          have htsLen : u64Proto3FieldLen p.timestamp = 1 + varintLen p.timestamp := by simp [u64Proto3FieldLen, htsNz]
          ir_blk sessionEncodeRaw_ir_29
          rw [hw_varint_plus_one_vdec, bv_ofNat_add (by omega), bv_ofNat_add (by omega), bv_ofNat_add (by omega),
            show BitVec.ofNat 64 ((bytesProto3FieldLen p.baseKey.length + optU32FieldLen p.preKeyId) +
                (i32Proto3FieldLen p.signedPreKeyId + (1 + varintLen p.timestamp))) =
                BitVec.ofNat 64 (encodePendingPreKey p).length by rw [hppk_len]; congr 1; omega]
          dsimp only [P_hdr]
          ir_call_varint (BitVec.ofNat 64 (encodePendingPreKey p).length), vecPtr, bufPtr, cap, (curBs ++ [0x4a#8])
          ir_steps; ir_branch_bv htagBr
          · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) (hk_after_varint.1 (by simpa [tag64, bne_iff_ne] using htagBr))
          · ir_blk sessionEncodeRaw_ir_30
            exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) (hk_after_varint.2 (by simpa [tag64, bne_eq_false_iff_eq] using htagBr))
        · intro htsZ
          have htsLen : u64Proto3FieldLen p.timestamp = 0 := by simp [u64Proto3FieldLen, htsZ]
          ir_blk sessionEncodeRaw_ir_34
          rw [bv_ofNat_add (by omega), bv_ofNat_add (by omega),
            show BitVec.ofNat 64 ((bytesProto3FieldLen p.baseKey.length + optU32FieldLen p.preKeyId) +
                i32Proto3FieldLen p.signedPreKeyId) = BitVec.ofNat 64 (encodePendingPreKey p).length by rw [hppk_len]; congr 1; omega]
          dsimp only [P_hdr]
          ir_call_varint (BitVec.ofNat 64 (encodePendingPreKey p).length), vecPtr, bufPtr, cap, (curBs ++ [0x4a#8])
          ir_steps; ir_branch_bv htagBr
          · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) (hk_after_varint.2 (by simpa [tag64, beq_iff_eq] using htagBr))
          · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) (hk_after_varint.1 (by simpa [tag64, beq_eq_false_iff_ne] using htagBr))
      have hk_spk :
          (p.signedPreKeyId ≠ 0#32 → SE4 28 [.i64 spk64, .i64 selfPtr, .i64 bkL, .i64 pkL, .i64 vecPtr, .i64 tag64, .i64 bkN] P_hdr) ∧
          (p.signedPreKeyId = 0#32 → SE4 33 [.i64 selfPtr, .i64 bkL, .i64 pkL, .i64 vecPtr, .i64 tag64, .i64 bkN, .i64 spk64] P_hdr) := by
        constructor
        · intro hspkNz; dsimp only [P_hdr, PpkFlat]; ir_blk sessionEncodeRaw_ir_28
          rw [hw_varint_plus_one_vdec, ← show i32Proto3FieldLen p.signedPreKeyId = 1 + varintLen spk64 by simp [i32Proto3FieldLen, hspkNz, spk64]]
          ir_branch_bv htsBr
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_ts.2 (by simpa [beq_iff_eq] using htsBr))
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_ts.1 (by simpa [beq_eq_false_iff_ne] using htsBr))
        · intro hspkZ; dsimp only [P_hdr, PpkFlat]; ir_blk sessionEncodeRaw_ir_33; ir_branch_bv htsBr
          · rw [show (0#64 : BitVec 64) = spkL by simp [spkL, i32Proto3FieldLen, hspkZ]]
            exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_ts.1 (by simpa [bne_iff_ne] using htsBr))
          · rw [show (0#64 : BitVec 64) = spkL by simp [spkL, i32Proto3FieldLen, hspkZ]]
            exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_ts.2 (by simpa [bne_eq_false_iff_eq] using htsBr))
      have hk_bk :
          (p.baseKey.length ≠ 0 → SE4 27 [.i64 bkN, .i64 selfPtr, .i64 pkL, .i64 vecPtr, .i64 tag64] P_hdr) ∧
          (p.baseKey.length = 0 → SE4 32 [.i64 selfPtr, .i64 pkL, .i64 vecPtr, .i64 tag64, .i64 bkN] P_hdr) := by
        constructor
        · intro hbkNz
          have hbkLt : 1 + varintLen bkN + p.baseKey.length < 2 ^ 64 := by
            simpa [bytesProto3FieldLen, hbkNz, bkN] using (by omega : bytesProto3FieldLen p.baseKey.length < 2 ^ 64)
          dsimp only [P_hdr, PpkFlat]; ir_blk sessionEncodeRaw_ir_27
          rw [hw_bytes_field_len_vdec hbkLt, signExtend_truncate_32,
            show BitVec.ofNat 64 (1 + varintLen bkN + p.baseKey.length) = bkL by simp [bkL, bkN, bytesProto3FieldLen, hbkNz]]
          ir_branch_bv hspkBr
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_spk.2 (by simpa [beq_iff_eq] using hspkBr))
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_spk.1 (by simpa [beq_eq_false_iff_ne] using hspkBr))
        · intro hbkZ; dsimp only [P_hdr, PpkFlat]; ir_blk sessionEncodeRaw_ir_32
          rw [show (0#64 : BitVec 64) = bkL by simp [bkL, bytesProto3FieldLen, hbkZ], signExtend_truncate_32]
          ir_branch_bv hspkBr
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_spk.1 (by simpa [bne_iff_ne] using hspkBr))
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_spk.2 (by simpa [bne_eq_false_iff_eq] using hspkBr))
      ir_blk sessionEncodeRaw_ir_23; ir_branch_bv hcmn
      · exfalso; exact cap_add_one_beq_zero_ne_true hf63 hcmn
      refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs (by omega)]; exact Entails.rfl) ?_
      ir_blk sessionEncodeRaw_ir_24; ir_branch_bv hcap0
      · exfalso; exact cap_eq_absurd (by omega) hc64 hcap0
      ir_blk sessionEncodeRaw_ir_25; ir_branch_bv htag1
      · refine IRReaches.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x4a#8 hv (by omega)]; exact Entails.rfl) ?_
        cases hpk : p.preKeyId with
        | some _ => exfalso; simp [hpk, optU32Tag] at htag1
        | none =>
          dsimp only [pkL, tag64] at hk_bk; rw [hpk] at hk_bk; ir_blk sessionEncodeRaw_ir_31; ir_branch_bv hbkBr
          · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (optU32FieldLen none) by rfl]
            exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; rw [hpk]; sep_perm) (hk_bk.1 ((ofNat64_ne_zero_iff (by omega)).mp hbkBr))
          · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (optU32FieldLen none) by rfl]
            exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; rw [hpk]; sep_perm)
              (hk_bk.2 (by by_contra hne; exact Bool.eq_false_iff.mp hbkBr ((ofNat64_ne_zero_iff (by omega)).mpr hne)))
      · refine IRReaches.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x4a#8 hv (by omega)]; exact Entails.rfl) ?_
        cases hpk : p.preKeyId with
        | none => exfalso; simp [hpk, optU32Tag] at htag1
        | some id =>
          have hpkEq : pkW1 = id := hpkInv id hpk
          dsimp only [pkL, tag64] at hk_bk; rw [hpk] at hk_bk; ir_blk sessionEncodeRaw_ir_26
          rw [hpkEq, hw_varint_plus_one_vdec, show BitVec.ofNat 64 (1 + varintLen (id.zeroExtend 64)) = BitVec.ofNat 64 (optU32FieldLen (some id)) by rfl]
          ir_branch_bv hbkBr
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; rw [hpk, ← hpkEq]; sep_perm) (hk_bk.2 ((ofNat64_eq_zero_iff (by omega)).mp hbkBr))
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; rw [hpk, ← hpkEq]; sep_perm) (hk_bk.1 (fun hz => by simp [hz] at hbkBr))
    have hbs1_fit : bs1.length + ((encodeProto3Bytes 0x12#8 p.baseKey).length +
        (encodeProto3I32 0x18#8 p.signedPreKeyId).length + (encodeProto3U64 0x20#8 p.timestamp).length) ≤ cap := by
      simp only [bs1, List.length_append, SessionEncode1.encodeOptU32_length, SessionEncode1.encodeProto3Bytes_length,
        SessionEncode1.encodeProto3I32_length, SessionEncode1.encodeProto3U64_length]; omega
    suffices hk41 : SE4 41 [.i64 (p.signedPreKeyId.signExtend 64), .i64 p.timestamp, .i64 vecPtr, .i64 selfPtr]
        (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bs2 ∗ Frame) by
      ir_blk sessionEncodeRaw_ir_37; ir_branch_bv hbk0
      · have hz : p.baseKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbk0
        exact IRReaches.conseq (by rw [show bs2 = bs1 by simp [bs2, encodeProto3Bytes, hz]]; sep_perm) hk41
      · have hnz : p.baseKey.length ≠ 0 := fun hz => by simp [bkN, hz] at hbk0
        refine IRReaches.conseq (by dsimp only [PpkFlat]; sep_perm) ?_
        ir_bytes_body sessionEncodeRaw_ir_38, sessionEncodeRaw_ir_39, sessionEncodeRaw_ir_40,
          block, dq, vecPtr, bufPtr, cap, 0x12#8, p.baseKey, bs1, hnz, (by omega), hv, hc64, fCap, fBuf, hfLe, hf63, hfBnd
        exact IRReaches.conseq (by
          rw [show ((bs1 ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 p.baseKey.length)) ++ p.baseKey = bs2 by
            simp [bs2, encodeProto3Bytes, hnz, List.append_assoc]]; dsimp only [PpkFlat]; sep_perm) hk41
    suffices hk44 : SE4 44 [.i64 p.timestamp, .i64 selfPtr, .i64 vecPtr]
        (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bs3 ∗ Frame) by
      ir_blk sessionEncodeRaw_ir_41; rw [signExtend_truncate_32]; ir_branch_bv hspk0
      · have hz : p.signedPreKeyId = 0#32 := by simpa [beq_iff_eq] using hspk0
        exact IRReaches.conseq (by rw [show bs3 = bs2 by simp [bs3, encodeProto3I32, hz]]; sep_perm) hk44
      · have hnz : p.signedPreKeyId ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hspk0
        have hfl : (encodeProto3I32 0x18#8 p.signedPreKeyId).length = 1 + (encodeVarint (p.signedPreKeyId.signExtend 64)).length := by
          simp [encodeProto3I32, hnz]; omega
        have hbs2_fit : bs2.length + (1 + (encodeVarint (p.signedPreKeyId.signExtend 64)).length) ≤ cap := by
          simp only [bs2, List.length_append]; omega
        ir_push_tag_varint sessionEncodeRaw_ir_42, sessionEncodeRaw_ir_43,
          vecPtr, bufPtr, cap, 0x18#8, (p.signedPreKeyId.signExtend 64), bs2, hv, hc64
        exact IRReaches.conseq (by
          rw [show (bs2 ++ [0x18#8]) ++ encodeVarint (p.signedPreKeyId.signExtend 64) = bs3 by
            simp [bs3, encodeProto3I32, hnz, List.append_assoc]]; sep_perm) hk44
    have hout_ppk : bs3 ++ encodeProto3U64 0x20#8 p.timestamp = curBs ++ encodeOptPendingPreKey (some p) := by
      simp [bs3, bs2, bs1, bsHdr, encodeOptPendingPreKey, encodeDelimited, encodePendingPreKey, List.append_assoc]
    ir_blk sessionEncodeRaw_ir_44; ir_branch_bv hts0
    · have hz : p.timestamp = 0#64 := by simpa [beq_iff_eq] using hts0
      exact IRReaches.conseq (by rw [show bs3 = curBs ++ encodeOptPendingPreKey (some p) by rw [← hout_ppk]; simp [encodeProto3U64, hz]]; sep_rw [hpackPpk]; sep_perm) hk
    · have hnz : p.timestamp ≠ 0#64 := by simpa [beq_eq_false_iff_ne] using hts0
      have hfl : (encodeProto3U64 0x20#8 p.timestamp).length = 1 + (encodeVarint p.timestamp).length := by simp [encodeProto3U64, hnz]; omega
      have hbs3_fit : bs3.length + (1 + (encodeVarint p.timestamp).length) ≤ cap := by simp only [bs3, bs2, List.length_append]; omega
      ir_push_tag_varint sessionEncodeRaw_ir_45, sessionEncodeRaw_ir_46, vecPtr, bufPtr, cap, 0x20#8, p.timestamp, bs3, hv, hc64
      exact IRReaches.conseq (by
        rw [show (bs3 ++ [0x20#8]) ++ encodeVarint p.timestamp = curBs ++ encodeOptPendingPreKey (some p) by
          rw [← hout_ppk]; simp [encodeProto3U64, hnz, List.append_assoc]]; sep_rw [hpackPpk]; sep_perm) hk

private theorem ss_pending_kyber_ir (hv : VecCapFacts vecPtr bufPtr cap)
    (optPkb : Option ProtoPendingKyberData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptPendingKyber optPkb).length + remBytes) ≤ cap) (Frame : SepProp) (r0 : BitVec 64)
    (hk : ∀ r0' : BitVec 64, SE4 71 [.i64 selfPtr, .i64 r0', .i64 vecPtr]
      (OptPendingKyberOwn block (selfPtr + 0x128#64) dq optPkb ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptPendingKyber optPkb) ∗ Frame)) :
    SE4 57 [.i64 selfPtr, .i64 vecPtr, .i64 r0]
      (OptPendingKyberOwn block (selfPtr + 0x128#64) dq optPkb ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  cases optPkb with
  | none =>
    dsimp only [OptPendingKyberOwn]; ir_exists tail; ir_pure_left ⟨hb32, ht24⟩
    ir_blk sessionEncodeRaw_ir_57; ir_branch_bv hcmn
    · refine IRReaches.conseq (by
        dsimp only [encodeOptPendingKyber, OptPendingKyberOwn]; rw [List.append_nil]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail))
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hb32, ht24⟩ Entails.rfl))
        sep_perm) (hk _)
    · exfalso; simp [vecNoneNicheWord] at hcmn
  | some p =>
    dsimp only [OptPendingKyberOwn]; ir_exists pkbPad; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_pure_left ⟨hb32, hpad4⟩
    apply SessionEncodeVDecMacros.irReaches_open_vec (block := block) (ptr := selfPtr + 296#64) (dq := dq) (xs := p.ciphertext)
    · ir_pull_frame
    intro fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpackPkb :
        (ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (selfPtr + 304#64) dq fBuf ∗
         ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 p.ciphertext.length) ∗ VecDataRest block fBuf dq fCap p.ciphertext ∗
         ptsToU32 (selfPtr + 320#64) dq p.preKeyId ∗ ptsTo (selfPtr + 324#64) dq pkbPad) ⊢
        OptPendingKyberOwn block (selfPtr + 0x128#64) dq (some p) := by
      dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ pkbPad)
      refine pure_sepConj_intro_left ⟨hb32, hpad4⟩ ?_
      have hvec := rustVec_repack block (selfPtr + 296#64) fBuf dq fCap p.ciphertext ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec ⊢; sep_rw [hvec]; sep_perm
    ir_opt_u32_bytes_body
      sessionEncodeRaw_ir_57, sessionEncodeRaw_ir_58, sessionEncodeRaw_ir_59, sessionEncodeRaw_ir_60,
      sessionEncodeRaw_ir_61, sessionEncodeRaw_ir_62, sessionEncodeRaw_ir_63, sessionEncodeRaw_ir_64,
      sessionEncodeRaw_ir_65, sessionEncodeRaw_ir_66, sessionEncodeRaw_ir_67, sessionEncodeRaw_ir_68,
      sessionEncodeRaw_ir_69, sessionEncodeRaw_ir_70, 65, 67,
      block, dq, selfPtr, vecPtr, bufPtr, cap, 0x72#8, p.preKeyId, p.ciphertext, curBs,
      (encodePendingKyber p).length,
      (show (encodePendingKyber p).length = (encodeProto3U32 0x08#8 p.preKeyId ++ encodeProto3Bytes 0x12#8 p.ciphertext).length from rfl),
      (by simp only [encodeOptPendingKyber, encodePendingKyber] at hfit; omega),
      (curBs ++ encodeOptPendingKyber (some p)),
      (by simp [encodeDelimited, encodePendingKyber, encodeOptPendingKyber, List.append_assoc]), hv, hc64,
      fCap, fBuf, hfLe, hf63, hfBnd, hpackPkb,
      (ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (selfPtr + 304#64) dq fBuf ∗
       ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 p.ciphertext.length) ∗ VecDataRest block fBuf dq fCap p.ciphertext ∗
       ptsToU32 (selfPtr + 320#64) dq p.preKeyId ∗ ptsTo (selfPtr + 324#64) dq pkbPad),
      Frame, hk

end Se4

/-! ## 3. Main `LowIR` Proof & Top-Level `P030` Contracts -/

private theorem session_encode_raw_ir_ok (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) :
    IRFnOk sessionEncodeRawIR (sessionEncodeRawCallees pl)
      (abiCallSpec 2 1 (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs)) := by
  apply irFnOk_abi2; intro ab a0 a1; apply irReaches_noAllocas rfl
  dsimp only [sessionEncodeRawIR, sessionStructureEncodeRawU32Spec]
  ir_pure_left ⟨hx0, hx1, hfit⟩; subst a0; subst a1
  ir_sep_apply (vecU8CapOwn_pure vecPtr bufPtr cap bs); ir_pure_left ⟨hv24, _, hpos, hc63, hbne, hbbd⟩
  have hv : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hpos, hc63, hbne, hbbd⟩
  have hc64 : cap < 2 ^ 64 := by omega
  let PFields : SepProp :=
    RustVecU8Own block selfPtr dq sd.localIdentityPublic ∗
    RustVecU8Own block (selfPtr + 0x18#64) dq sd.remoteIdentityPublic ∗
    RustVecU8Own block (selfPtr + 0x30#64) dq sd.rootKey ∗
    VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains ∗
    RustVecU8Own block (selfPtr + 0x60#64) dq sd.aliceBaseKey ∗
    RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
    OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey ∗
    OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey ∗
    ptsToU32 (selfPtr + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (selfPtr + 0x14c#64) dq sd.previousCounter ∗
    ptsToU32 (selfPtr + 0x150#64) dq sd.remoteRegistrationId ∗ ptsToU32 (selfPtr + 0x154#64) dq sd.localRegistrationId
  dsimp only [SessionStructureU32Own, SessionStructureOwn, OptPendingPreKeyU32Own]; ir_pure_left hss344
  have hpackSS : PFields ⊢ SessionStructureU32Own block selfPtr dq sd := by
    dsimp only [PFields, SessionStructureU32Own, SessionStructureOwn, OptPendingPreKeyU32Own]
    exact pure_sepConj_intro_left hss344 Entails.rfl
  let postSS := fun rv => VDec.Lift.abiCallPost
    (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) [.i64 selfPtr, .i64 vecPtr] 1 rv
  have hfit_exp : bs.length + ((encodeProto3U32 0x08#8 sd.sessionVersion).length +
      (encodeProto3Bytes 0x12#8 sd.localIdentityPublic).length + (encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic).length +
      (encodeProto3Bytes 0x22#8 sd.rootKey).length + (encodeProto3U32 0x28#8 sd.previousCounter).length +
      (encodeOptChain sd.senderChain).length + (encodeChainList sd.receiverChains).length +
      (encodeOptPendingPreKey sd.pendingPreKey).length + (encodeProto3U32 0x50#8 sd.remoteRegistrationId).length +
      (encodeProto3U32 0x58#8 sd.localRegistrationId).length + (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey).length +
      (encodeOptPendingKyber sd.pendingKyberPreKey).length + (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length) ≤ cap := by
    simpa [encodeSessionStructure, List.length_append, Nat.add_assoc] using hfit
  let b1 := bs ++ encodeProto3U32 0x08#8 sd.sessionVersion
  let b2 := b1 ++ encodeProto3Bytes 0x12#8 sd.localIdentityPublic
  let b3 := b2 ++ encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic
  let b4 := b3 ++ encodeProto3Bytes 0x22#8 sd.rootKey
  let b5 := b4 ++ encodeProto3U32 0x28#8 sd.previousCounter
  let b6 := b5 ++ encodeOptChain sd.senderChain
  let b7 := b6 ++ encodeChainList sd.receiverChains
  let b8 := b7 ++ encodeOptPendingPreKey sd.pendingPreKey
  let b9 := b8 ++ encodeProto3U32 0x50#8 sd.remoteRegistrationId
  let b10 := b9 ++ encodeProto3U32 0x58#8 sd.localRegistrationId
  let b11 := b10 ++ encodeProto3Bytes 0x6a#8 sd.aliceBaseKey
  let b12 := b11 ++ encodeOptPendingKyber sd.pendingKyberPreKey
  let SE := IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS
  suffices hk3 : SE 3 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b1) by
    dsimp only [PFields, b1] at hk3 ⊢
    ir_u32_field sessionEncodeRaw_ir_0, sessionEncodeRaw_ir_1, sessionEncodeRaw_ir_2,
      vecPtr, bufPtr, cap, 0x08#8, sd.sessionVersion, bs, (by omega), hv, hc64, hk3
  suffices hk7 : SE 7 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b2) by
    dsimp only [PFields, b2] at hk7 ⊢
    ir_bytes_field sessionEncodeRaw_ir_3, sessionEncodeRaw_ir_4, sessionEncodeRaw_ir_5, sessionEncodeRaw_ir_6,
      block, dq, vecPtr, bufPtr, cap, selfPtr, 0x12#8, sd.localIdentityPublic, b1,
      (by simp only [b1, List.length_append]; omega), hv, hc64, hk7
  suffices hk11 : SE 11 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b3) by
    dsimp only [PFields, b3] at hk11 ⊢
    ir_bytes_field sessionEncodeRaw_ir_7, sessionEncodeRaw_ir_8, sessionEncodeRaw_ir_9, sessionEncodeRaw_ir_10,
      block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x18#64), 0x1a#8, sd.remoteIdentityPublic, b2,
      (by simp only [b2, b1, List.length_append]; omega), hv, hc64, hk11
  suffices hk15 : SE 15 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b4) by
    dsimp only [PFields, b4] at hk15 ⊢
    ir_bytes_field sessionEncodeRaw_ir_11, sessionEncodeRaw_ir_12, sessionEncodeRaw_ir_13, sessionEncodeRaw_ir_14,
      block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x30#64), 0x22#8, sd.rootKey, b3,
      (by simp only [b3, b2, b1, List.length_append]; omega), hv, hc64, hk15
  suffices hk18 : SE 18 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b5) by
    dsimp only [PFields, b5] at hk18 ⊢
    ir_u32_field sessionEncodeRaw_ir_15, sessionEncodeRaw_ir_16, sessionEncodeRaw_ir_17,
      vecPtr, bufPtr, cap, 0x28#8, sd.previousCounter, b4,
      (by simp only [b4, b3, b2, b1, List.length_append]; omega), hv, hc64, hk18
  suffices hk20 : SE 20 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b6) by
    cases hsc : sd.senderChain with
    | none =>
      dsimp only [PFields, OptProtoChainOwn]; rw [hsc]; dsimp only
      ir_exists tail; ir_pure_left ⟨hb104, ht96⟩
      ir_blk sessionEncodeRaw_ir_18; ir_branch_bv hcmn
      · refine IRReaches.conseq (by
          rw [show b6 = b5 by simp [b6, hsc, encodeOptChain]]
          have hpack : (ptsToU64 (selfPtr + 144#64) dq vecNoneNicheWord ∗ ptsTo ((selfPtr + 144#64) + 8#64) dq tail) ⊢
              OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain := by
            rw [hsc]; dsimp only [OptProtoChainOwn]
            refine Entails.trans ?_ (sepExists_intro _ tail)
            exact pure_sepConj_intro_left ⟨hb104, ht96⟩ (by sep_perm)
          sep_rw [hpack]; dsimp only [PFields]; sep_perm) hk20
      · exfalso; simp [vecNoneNicheWord] at hcmn
    | some ch =>
      dsimp only [PFields, OptProtoChainOwn]; rw [hsc]; dsimp only [ProtoChainOwn]; ir_pure_left hch104
      apply SessionEncodeVDecMacros.irReaches_open_vec (block := block) (ptr := selfPtr + 144#64) (dq := dq) (xs := ch.senderRatchetKey)
      · ir_pull_frame
      intro fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
      ir_blk sessionEncodeRaw_ir_18; ir_branch_bv hcmn
      · exfalso; exact cap_add_one_beq_zero_ne_true hf63 hcmn
      have hrepackCh :
          (ptsToU64 (selfPtr + 144#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (selfPtr + 144#64 + 8#64) dq fBuf ∗
           ptsToU64 (selfPtr + 144#64 + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
           VecDataRest block fBuf dq fCap ch.senderRatchetKey ∗
           RustVecU8Own block (selfPtr + 144#64 + 24#64) dq ch.senderRatchetKeyPrivate ∗
           VecProtoMessageKeyOwn block (selfPtr + 144#64 + 48#64) dq ch.messageKeys ∗
           OptProtoChainKeyOwn block (selfPtr + 144#64 + 72#64) dq ch.chainKey) ⊢ ProtoChainOwn block (selfPtr + 144#64) dq ch := by
        dsimp only [ProtoChainOwn]; refine pure_sepConj_intro_left hch104 ?_
        sep_rw [rustVec_repack block (selfPtr + 144#64) fBuf dq fCap ch.senderRatchetKey ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩]; sep_perm
      ir_sep_apply hrepackCh
      have hfit_sc : b5.length + (encodeChainField 6#32 ch).length ≤ cap := by
        rw [encodeChainField_6]; rw [hsc] at hfit_exp
        simp only [b5, b4, b3, b2, b1, encodeOptChain, List.length_append] at hfit_exp ⊢; omega
      ir_blk sessionEncodeRaw_ir_19; ir_call_chain block, 6#32, (selfPtr + 0x90#64), vecPtr, bufPtr, dq, ch, cap, b5
      ir_steps
      exact IRReaches.conseq (by
        rw [show b5 ++ encodeChainField 6#32 ch = b6 by simp [b6, hsc, encodeOptChain, encodeChainField_6]]
        dsimp only [PFields, OptProtoChainOwn]; rw [hsc]; dsimp only; sep_perm) hk20
  suffices hk23 : SE 23 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b7) by
    dsimp only [PFields, VecProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_exists rcCap; ir_exists rcBuf; ir_pure_left hrcBnd
    have hpackRc :
        (ptsToU64 (selfPtr + 72#64) dq (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (selfPtr + 80#64) dq rcBuf ∗
         ptsToU64 (selfPtr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗
         (if rcCap = 0 then emp else ProtoChainSliceOwn block rcBuf dq sd.receiverChains ∗
           (if dq = .full then ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length))
              (104 * (rcCap - sd.receiverChains.length)) ∗ block rcBuf (104 * rcCap) else emp))) ⊢
        VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains := by
      dsimp only [VecProtoChainOwn]
      refine Entails.trans ?_ (sepExists_intro _ rcCap); refine Entails.trans ?_ (sepExists_intro _ rcBuf)
      exact pure_sepConj_intro_left hrcBnd (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    cases hrc : sd.receiverChains with
    | nil =>
      simp only [hrc, List.length_nil] at hrcBnd hpackRc ⊢
      ir_blk sessionEncodeRaw_ir_20; ir_branch_bv hrc0
      · exact IRReaches.conseq (by
          rw [show b7 = b6 by simp [b7, hrc, encodeChainList]]
          dsimp only [PFields]; rw [hrc]; sep_rw [hpackRc]; sep_perm) hk23
      · exfalso; simp at hrc0
    | cons ch0 chsRest =>
      have hrcCap_ne : rcCap ≠ 0 := by simp [hrc] at hrcBnd; omega
      simp only [hrc, hrcCap_ne, ↓reduceIte] at hrcBnd hpackRc ⊢
      ir_blk sessionEncodeRaw_ir_20; ir_branch_bv hrc0
      · exfalso; have hz := (ofNat64_eq_zero_iff (by simp [List.length_cons] at hrcBnd ⊢; omega)).mp hrc0; simp at hz
      ir_blk sessionEncodeRaw_ir_21
      rw [mul_104_eq (n := (ch0 :: chsRest).length) (by simp [List.length_cons] at hrcBnd ⊢; omega)]
      refine IRReaches.conseq (by sep_perm) <|
        ss_receiver_chains_loop (block := block) (dq := dq) (bufPtr := bufPtr) (cap := cap)
          chsRest ch0 rcBuf b6 _ (by simp [List.length_cons] at hrcBnd ⊢; omega)
          (by rw [← hrc]; simp only [b6, b5, b4, b3, b2, b1, List.length_append]; omega) ?_
      exact IRReaches.conseq (by
        rw [show b6 ++ encodeChainList (ch0 :: chsRest) = b7 by simp [b7, hrc]]
        dsimp only [PFields]; rw [hrc]; sep_rw [hpackRc]; sep_perm) hk23
  suffices hk47 : SE 47 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b8) by
    refine IRReaches.conseq (by dsimp only [PFields]; sep_perm) <|
      ss_pending_prekey_ir (block := block) (dq := dq) hv sd.pendingPreKey b7
        ((encodeProto3U32 0x50#8 sd.remoteRegistrationId).length + (encodeProto3U32 0x58#8 sd.localRegistrationId).length +
         (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey).length + (encodeOptPendingKyber sd.pendingKyberPreKey).length +
         (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length)
        (by simp only [b7, b6, b5, b4, b3, b2, b1, List.length_append]; omega) _
        (IRReaches.conseq (by dsimp only [PFields]; sep_perm) hk47)
  suffices hk50 : SE 50 [.i64 selfPtr, .i64 vecPtr] (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b9) by
    dsimp only [PFields, b9] at hk50 ⊢
    ir_u32_field sessionEncodeRaw_ir_47, sessionEncodeRaw_ir_48, sessionEncodeRaw_ir_49,
      vecPtr, bufPtr, cap, 0x50#8, sd.remoteRegistrationId, b8,
      (by simp only [b8, b7, b6, b5, b4, b3, b2, b1, List.length_append]; omega), hv, hc64, hk50
  suffices hk53 : ∀ r0' : BitVec 64, SE 53 [.i64 selfPtr, .i64 vecPtr, .i64 r0']
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b10) by
    dsimp only [PFields, b10] at hk53 ⊢
    ir_u32_field sessionEncodeRaw_ir_50, sessionEncodeRaw_ir_51, sessionEncodeRaw_ir_52,
      vecPtr, bufPtr, cap, 0x58#8, sd.localRegistrationId, b9,
      (by simp only [b9, b8, b7, b6, b5, b4, b3, b2, b1, List.length_append]; omega), hv, hc64, (hk53 _)
  intro r0'
  suffices hk57 : ∀ r0' : BitVec 64, SE 57 [.i64 selfPtr, .i64 vecPtr, .i64 r0']
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b11) by
    dsimp only [PFields, b11] at hk57 ⊢
    ir_bytes_field sessionEncodeRaw_ir_53, sessionEncodeRaw_ir_54, sessionEncodeRaw_ir_55, sessionEncodeRaw_ir_56,
      block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x60#64), 0x6a#8, sd.aliceBaseKey, b10,
      (by simp only [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, List.length_append]; omega), hv, hc64, (hk57 _)
  intro r0'
  suffices hk71 : ∀ r0' : BitVec 64, SE 71 [.i64 selfPtr, .i64 r0', .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b12) by
    refine IRReaches.conseq (by dsimp only [PFields]; sep_perm) <|
      ss_pending_kyber_ir (block := block) (dq := dq) hv sd.pendingKyberPreKey b11 (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length
        (by simp only [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, List.length_append]; omega) _ r0'
        (fun r0' => IRReaches.conseq (by dsimp only [PFields]; sep_perm) (hk71 r0'))
  intro r0'
  suffices hk75 : ∀ r0' : BitVec 64, SE 75 [.i64 r0']
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap (b12 ++ encodeProto3Bytes 0x7a#8 sd.pqRatchetState)) by
    dsimp only [PFields] at hk75 ⊢
    ir_bytes_field sessionEncodeRaw_ir_71, sessionEncodeRaw_ir_72, sessionEncodeRaw_ir_73, sessionEncodeRaw_ir_74,
      block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x78#64), 0x7a#8, sd.pqRatchetState, b12,
      (by simp only [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, List.length_append]; omega), hv, hc64, (hk75 _)
  intro r0'
  ir_blk sessionEncodeRaw_ir_75; dsimp only [postSS]; ir_abi_simp; dsimp only [sessionStructureEncodeRawU32Spec]
  rw [show b12 ++ encodeProto3Bytes 0x7a#8 sd.pqRatchetState = bs ++ encodeSessionStructure sd by
    simp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, encodeSessionStructure, List.append_assoc]]
  sep_rw [hpackSS]; sep_perm

public theorem session_structure_encode_raw_u32_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureEncodeRawAtom pl)
    (hchEnc : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl) (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  liftFnAtom_abi_sound_withMaxCalleeStack sessionStructureEncodeRawAtom sessionEncodeRawMachCFG
    sessionEncodeRawHints sessionEncodeRawIR (sessionEncodeRawCallees pl)
    (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) 2 1 176
    hcode sessionEncodeRaw_decompiled sessionEncodeRaw_all64 rfl rfl rfl rfl {}
    (session_encode_raw_callees_ok m hpl hchEnc hchLen hmkLen hrt hext)
    (session_encode_raw_ir_ok pl block selfPtr vecPtr bufPtr dq sd cap bs)

public theorem session_structure_encode_raw_u32_ctx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  session_structure_encode_raw_u32_atom_ok m block selfPtr vecPtr bufPtr dq sd cap bs hpl
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)) hrt hext

public theorem session_structure_encode_raw_u32_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr sessionStructureEncodeRawAtom.id)
    (m : MallocngIface onExit pl) (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  hsym ▸ session_structure_encode_raw_u32_ctx_ok m block selfPtr vecPtr bufPtr dq sd cap bs hpl hcodecs hsess hrt hext

public abbrev session_structure_encode_raw_atom_ok := @session_structure_encode_raw_u32_atom_ok
public abbrev session_structure_encode_raw_ctx_ok := @session_structure_encode_raw_u32_ctx_ok
public abbrev session_structure_encode_raw_sym_ok := @session_structure_encode_raw_u32_sym_ok

end LibsignalBinary.Proofs.Protocol.SessionEncode4
