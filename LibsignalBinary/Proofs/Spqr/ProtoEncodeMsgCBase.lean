/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
import GeneratedLean.VDec.SpqrEncEkSentCt1Decomp
import ProofLib.ABI.V2
import ProofLib.VDec.V2

/-!
# SPQR v1.6.0 `unchunked::EkSentCt1Received::encode` (`ProtoEncodeMsgCBase`)

Shared 64-byte stack-frame, `u64` / `Option<Authenticator>` / `bytes` field helpers, and the
pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::v1_state::unchunked::EkSentCt1Received` (`msgEncUcEkSentCt1RecvAtom`, hardcoded tag
`1#32`) for `LibsignalBinary`, proved via `ProofLib.VDec.V2`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  addPState subPState
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom encLenUcEkSentCt1RecvAtom msgEncAuthenticatorAtom
  msgEncUcEkSentCt1RecvAtom msgEncUcCt1SentAtom
  ProtoEncodePlacement ProtoEncodeCodeCtx
  veneer_none_of_all SpqrByteVecCapOwn uninit_split_at
  prostEncodeVarintCapSpec prostMsgEncodeFixedTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  encodeVarint_len_pos reaches_perm_from_2nd prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  ctx_code_encode_varint encodeMessage_len_eq
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs (
  lift_msgEncodeFixed_v2 msgUcPrefix_wp msgBytes5_wp msgBytes4Ret_wp
)
open GeneratedLean.VDec.SpqrEncEkSentCt1Decomp (
  spqrEncEkSentCt1MachCFG spqrEncEkSentCt1Hints spqrEncEkSentCt1IR spqrEncEkSentCt1_decompiled
)
open VDec.IR (BlockId)
open VDec.V2 (CallCfg)

/-! ## 1. 64-Byte Stack Frame, Callee-Saved Helpers, & Pure Field Lemmas -/

public section

theorem ctx_code_msg_uc_ek_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncUcEkSentCt1RecvAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem ctx_code_msg_uc_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncUcCt1SentAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem encodeUint64Field_zero (tag : BitVec 32) :
    encodeUint64Field tag 0#64 = [] := by
  simp [encodeUint64Field]

theorem encodeUint64Field_nonzero {tag : BitVec 32} {v : BitVec 64} (hv : v ≠ 0#64) :
    encodeUint64Field tag v = encodeKey tag .varint ++ encodeVarint v := by
  simp [encodeUint64Field, hv]

theorem encodeBytesField_nil (tag : BitVec 32) :
    encodeBytesField tag [] = [] := rfl

theorem encodeBytesField_pos {tag : BitVec 32} {v : List (BitVec 8)} (hpos : 1 ≤ v.length) :
    encodeBytesField tag v =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 v.length) ++ v := by
  cases v with
  | nil => simp at hpos
  | cons _ _ => rfl

theorem cmn_one_ofNat_eq_zero_false {cap : Nat} (h63 : cap < 2 ^ 63) :
    ((BitVec.ofNat 64 cap + 1#64) == 0#64) = false := by
  apply beq_false_of_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h
  change (cap + 1) % 2 ^ 64 = 0 at h
  rw [Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at h
  omega

theorem reaches_perm_after_1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post)
    (hperm : A ∗ rest ⊢ Q_rest) :
    Reaches onExit pc (A ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre
    (by sep_perm : A ∗ ctx ∗ regsOwn r ∗ rest ⊢ ctx ∗ regsOwn r ∗ (A ∗ rest))
    (reaches_perm_from_2nd h hperm)

@[expose] def MsgCSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 64#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 64#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21,
    x22 := rCur.x22, x23 := rCur.x23, x29 := rCur.x29 } rCur

theorem msgCSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : MsgCSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 64#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21,
                  x22 := rNext.x22, x23 := rNext.x23, x29 := rNext.x29,
                  sp := rNext.sp } rNext := by exact {}) :
    MsgCSavedRegs rb rNext := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := hnext.x24_eq.trans hcs.x24_eq, x25_eq := hnext.x25_eq.trans hcs.x25_eq,
    x26_eq := hnext.x26_eq.trans hcs.x26_eq, x27_eq := hnext.x27_eq.trans hcs.x27_eq,
    x28_eq := hnext.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

theorem msgCSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : MsgCSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 64#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21,
                  x22 := rMid.x22, x23 := rMid.x23, x29 := rMid.x29,
                  sp := rMid.sp } rMid := by exact {}) :
    MsgCSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := hmid.x24_eq.trans hcs.x24_eq, x25_eq := hmid.x25_eq.trans hcs.x25_eq,
    x26_eq := hmid.x26_eq.trans hcs.x26_eq, x27_eq := hmid.x27_eq.trans hcs.x27_eq,
    x28_eq := hmid.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

theorem msgCSavedRegs_epilogue {rb rCur rRet : MachineRegs}
    (hs : MsgCSavedRegs rb rCur)
    (hx19 : rRet.x19 = rb.x19 := by rfl) (hx20 : rRet.x20 = rb.x20 := by rfl)
    (hx21 : rRet.x21 = rb.x21 := by rfl) (hx22 : rRet.x22 = rb.x22 := by rfl)
    (hx23 : rRet.x23 = rb.x23 := by rfl) (hx29 : rRet.x29 = rb.x29 := by rfl)
    (hsp : rRet.sp = rb.sp := by rfl)
    (hrest : CalleeSavedPreserved
      { rCur with x19 := rRet.x19, x20 := rRet.x20, x21 := rRet.x21,
                  x22 := rRet.x22, x23 := rRet.x23, x29 := rRet.x29,
                  sp := rRet.sp } rRet := by exact {}) :
    CalleeSavedPreserved rb rRet := by
  rcases hs with ⟨_, hcs⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22, x23_eq := hx23,
    x24_eq := hrest.x24_eq.trans hcs.x24_eq, x25_eq := hrest.x25_eq.trans hcs.x25_eq,
    x26_eq := hrest.x26_eq.trans hcs.x26_eq, x27_eq := hrest.x27_eq.trans hcs.x27_eq,
    x28_eq := hrest.x28_eq.trans hcs.x28_eq, x29_eq := hx29, sp_eq := hsp,
    d8_eq := hrest.d8_eq.trans hcs.d8_eq, d9_eq := hrest.d9_eq.trans hcs.d9_eq,
    d10_eq := hrest.d10_eq.trans hcs.d10_eq, d11_eq := hrest.d11_eq.trans hcs.d11_eq,
    d12_eq := hrest.d12_eq.trans hcs.d12_eq, d13_eq := hrest.d13_eq.trans hcs.d13_eq,
    d14_eq := hrest.d14_eq.trans hcs.d14_eq, d15_eq := hrest.d15_eq.trans hcs.d15_eq }

@[expose] def MsgCStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 64#64) subStack ∗
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 64#64 + 16#64) .full rb.x23 ∗
  ptsToUninit (rb.sp - 64#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

end

/-! ## 2. ProofLib V2 Contract (`spqrEncEkSentCt1`) -/

private def deadEkBlocks : List BlockId := [15, 16, 17, 18, 19, 20, 21, 22]

public theorem prost_msg_encode_uc_ek_sent_ct1_recv_cap_with_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x30#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncUcEkSentCt1RecvAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ek_ct1 hctx
  have hvarint := ctx_code_encode_varint hctx
  have hven : ∀ off ∈ (spqrEncEkSentCt1MachCFG.markDeadBlocks deadEkBlocks).liveCallOffsets,
      pl.veneerAt msgEncUcEkSentCt1RecvAtom.id off = none := fun off hoff =>
    veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (by
      have : off ∈ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncUcEkSentCt1RecvOffs := by
        revert off hoff; decide +kernel
      exact this)
  refine lift_msgEncodeFixed_v2 msgEncUcEkSentCt1RecvAtom spqrEncEkSentCt1MachCFG
    spqrEncEkSentCt1Hints spqrEncEkSentCt1IR deadEkBlocks 112 176 msgPtr vecPtr bufPtr
    (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
    (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)
    cap bs hcode hven spqrEncEkSentCt1_decompiled
    (fun ab hfit => ?_)
    (hnoGot := by decide +kernel) (hentry0 := by decide +kernel)
    (hchkShape := by dsimp only [CallSig.c]; decide +kernel)
    (hstrong := by decide +kernel)
  have hmsg_len := encodeMessage_len_eq V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u
  have hkey1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
  have hkey3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide
  have hkey4 : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide
  have hmsg_eq : encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) ++
        V1State.Unchunked.EkSentCt1Received.encodeRaw u := by
    unfold encodeMessage; rw [hkey1]; rfl
  have hraw_def : V1State.Unchunked.EkSentCt1Received.encodeRaw u =
      encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 := rfl
  have hlen_parts : bs.length + 1 +
      (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))).length +
      (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      ((encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length) ≤ cap := by
    rw [hkey1, List.length_singleton] at hmsg_len
    dsimp only [V1State.Unchunked.EkSentCt1Received.encodedLen]
    have hrl : (V1State.Unchunked.EkSentCt1Received.encodeRaw u).length =
        (encodeUint64Field 1#32 u.epoch).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
          (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length := by
      rw [hraw_def]; simp only [List.length_append]
    omega
  have hvi : ∀ val cur, AbiCallOk onExit
      ((CallCfg.ofFn pl (spqrEncEkSentCt1MachCFG.markDeadBlocks deadEkBlocks)
        spqrEncEkSentCt1Hints 112 .sysv).symAddr 1) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur) := fun val cur => by
    change AbiCallOk onExit (pl.atomAddr encodeVarintAtom.id + 0#64) ctx _
    rw [BitVec.add_zero]
    exact prost_encode_varint_cap_atom_ok val vecPtr bufPtr cap cur hvarint
  refine msgUcPrefix_wp (authOff := 0x30#64) (epochOff := 0x60#64) (d0 := 15) (d2 := 16)
    (restFields := ⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block msgPtr dq u.dk ∗
      SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1)
    (remLen := (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length)
    (by change AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id + 0#64) ctx _; rw [BitVec.add_zero]; exact henc_len)
    hvi
    (fun a cur => by change AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id + 0#64) ctx _; rw [BitVec.add_zero]; exact hauth a cur)
    rfl rfl rfl
    (by unfold UnchunkedEkSentCt1ReceivedPBOwn; iStart as [%h [h1 [h2 [h3 h4]]]]; iFrame!)
    (by rw [hkey1, List.length_singleton] at hmsg_len; dsimp only [V1State.Unchunked.EkSentCt1Received.encodedLen]; omega)
    hlen_parts rfl rfl rfl rfl rfl rfl fun hvf rvA => ?_
  let bs4 := (((bs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))) ++
    encodeUint64Field 1#32 u.epoch) ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
  iStart as [#hctx [[%h104 [hdkO hct1O]] [hauthO [hepoch hvec]]]]
  iApply (msgBytes5_wp (block := block) (fieldOff := 0#64) (tag := 3#32) (tagByte := 0x1a#8) (tag32 := 0x1a#32)
    (fieldBs := u.dk) (curBs := bs4) (b0 := 6) (b1 := 7) (b2 := 8) (b3 := 9) (d1 := 17) (d2 := 18) (nextB := 10) (swap := true)
    (rem := (encodeBytesField 4#32 u.ct1).length)
    (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x60#64) dq u.epoch)
    rvA hvi hmemcpy rfl rfl hvf hkey3 rfl
    (by dsimp only [bs4]; simp only [List.length_append, List.length_singleton]; omega) rfl
    rfl rfl rfl rfl fun rvDk => by
      rw [BitVec.add_zero]
      iStart as [#hctx [hdkO [[%h104 [hct1O [hauthO hepoch]]] hvec]]]
      iApply (msgBytes4Ret_wp (block := block) (fieldOff := 0x18#64) (tag := 4#32) (tagByte := 0x22#8) (tag32 := 0x22#32)
        (fieldBs := u.ct1) (curBs := bs4 ++ encodeBytesField 3#32 u.dk)
        (outFull := bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)
        (b0 := 10) (b1 := 11) (b2 := 12) (b3 := 13) (d1 := 20) (d2 := 21) (retB := 14)
        (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block msgPtr dq u.dk ∗
          OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x60#64) dq u.epoch)
        rvDk hvi hmemcpy rfl rfl hvf hkey4 rfl
        (by dsimp only [bs4]; simp only [List.length_append, List.length_singleton]; omega)
        (by dsimp only [bs4]; rw [hmsg_eq, hraw_def]; simp only [List.append_assoc])
        rfl rfl rfl rfl rfl fun _ => by
          unfold UnchunkedEkSentCt1ReceivedPBOwn
          iStart as [hct1O [[%h104 [hdkO [hauthO hepoch]]] hvec]]; iFrame!)
      iFrame!)
  rw [BitVec.add_zero]
  iFrame!

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
