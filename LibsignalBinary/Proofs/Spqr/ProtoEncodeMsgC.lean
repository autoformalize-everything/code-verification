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
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
import GeneratedLean.VDec.SpqrEncCt1SentDecomp

/-!
# SPQR v1.6.0 `unchunked::Ct1Sent::encode` (`ProtoEncodeMsgC`)

Proves the pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::v1_state::unchunked::Ct1Sent` (`msgEncUcCt1SentAtom`, hardcoded tag `1#32`) via
`ProofLib.VDec.V2` + shared combinators from `ProtoEncodeMsgV2Defs`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac ptsToU64)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig)
open VDec.IR (BlockId)
open VDec.V2 (CallCfg)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encLenUcCt1SentAtom msgEncAuthenticatorAtom msgEncUcCt1SentAtom encodeVarintAtom
  ProtoEncodePlacement ProtoEncodeCodeCtx veneer_none_of_all
  prostEncodeVarintCapSpec prostMsgEncodeFixedTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (ctx_code_encode_varint encodeMessage_len_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase (ctx_code_msg_uc_ct1)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs (
  lift_msgEncodeFixed_v2 msgUcPrefix_wp msgBytes5_wp msgBytes4Ret_wp
)
open GeneratedLean.VDec.SpqrEncCt1SentDecomp (
  spqrEncCt1SentMachCFG spqrEncCt1SentHints spqrEncCt1SentIR spqrEncCt1Sent_decompiled
)

private def deadCt1Blocks : List BlockId := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]

public theorem prost_msg_encode_uc_ct1_sent_cap_with_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x48#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncUcCt1SentAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ct1 hctx
  have hvarint := ctx_code_encode_varint hctx
  have hven_live : ∀ off ∈ (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks).liveCallOffsets,
      pl.veneerAt msgEncUcCt1SentAtom.id off = none := fun off hoff =>
    veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (by
      have : off ∈ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncUcCt1SentOffs := by
        revert off hoff; decide +kernel
      exact this)
  refine lift_msgEncodeFixed_v2 msgEncUcCt1SentAtom spqrEncCt1SentMachCFG
    spqrEncCt1SentHints spqrEncCt1SentIR deadCt1Blocks 112 176 msgPtr vecPtr bufPtr
    (UnchunkedCt1SentPBOwn block msgPtr dq u)
    (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    cap bs hcode hven_live spqrEncCt1Sent_decompiled
    (fun ab hfit => ?_)
    (hnoGot := by decide +kernel) (hentry0 := by decide +kernel)
    (hchkShape := by dsimp only [CallSig.c]; decide +kernel)
    (hstrong := by decide +kernel)
  have hmsg_len := encodeMessage_len_eq V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u
  have hkey1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
  have hkey3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide
  have hkey4 : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide
  have hkey5 : encodeKey 5#32 .lengthDelimited = [0x2a#8] := by decide
  have hmsg_eq : encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) ++
        V1State.Unchunked.Ct1Sent.encodeRaw u := by
    unfold encodeMessage; rw [hkey1]; rfl
  have hraw_def : V1State.Unchunked.Ct1Sent.encodeRaw u =
      encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 := rfl
  have hlen_parts : bs.length + 1 +
      (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))).length +
      (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      ((encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
        (encodeBytesField 5#32 u.ct1).length) ≤ cap := by
    rw [hkey1, List.length_singleton] at hmsg_len
    dsimp only [V1State.Unchunked.Ct1Sent.encodedLen]
    have hrl : (V1State.Unchunked.Ct1Sent.encodeRaw u).length =
        (encodeUint64Field 1#32 u.epoch).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
          (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
          (encodeBytesField 5#32 u.ct1).length := by
      rw [hraw_def]; simp only [List.length_append]
    omega
  have hvi : ∀ val cur, AbiCallOk onExit
      ((CallCfg.ofFn pl (spqrEncCt1SentMachCFG.markDeadBlocks deadCt1Blocks)
        spqrEncCt1SentHints 112 .sysv).symAddr 1) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur) := fun val cur => by
    change AbiCallOk onExit (pl.atomAddr encodeVarintAtom.id + 0#64) ctx _
    rw [BitVec.add_zero]
    exact prost_encode_varint_cap_atom_ok val vecPtr bufPtr cap cur hvarint
  refine msgUcPrefix_wp (authOff := 0x48#64) (epochOff := 0x78#64) (d0 := 19) (d2 := 20)
    (restFields := ⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
      SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
      SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1)
    (remLen := (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
      (encodeBytesField 5#32 u.ct1).length)
    (by change AbiCallOk onExit (pl.atomAddr encLenUcCt1SentAtom.id + 0#64) ctx _; rw [BitVec.add_zero]; exact henc_len)
    hvi
    (fun a cur => by change AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id + 0#64) ctx _; rw [BitVec.add_zero]; exact hauth a cur)
    rfl rfl rfl
    (by unfold UnchunkedCt1SentPBOwn; iStart as [%h [h1 [h2 [h3 [h4 h5]]]]]; iFrame!)
    (by rw [hkey1, List.length_singleton] at hmsg_len; dsimp only [V1State.Unchunked.Ct1Sent.encodedLen]; omega)
    hlen_parts rfl rfl rfl rfl rfl rfl fun hvf rvA => ?_
  let bs4 := (((bs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))) ++
    encodeUint64Field 1#32 u.epoch) ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
  iStart as [#hctx [[%h128 [hhdrO [hesO hct1O]]] [hauthO [hepoch hvec]]]]
  iApply (msgBytes5_wp (block := block) (fieldOff := 0#64) (tag := 3#32) (tagByte := 0x1a#8) (tag32 := 0x1a#32)
    (fieldBs := u.hdr) (curBs := bs4) (b0 := 6) (b1 := 7) (b2 := 8) (b3 := 9) (d1 := 21) (d2 := 22) (nextB := 10) (swap := false)
    (rem := (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length)
    (⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
      SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
      ptsToU64 (msgPtr + 0x78#64) dq u.epoch)
    rvA hvi hmemcpy rfl rfl hvf hkey3 rfl
    (by dsimp only [bs4]; simp only [List.length_append, List.length_singleton]; omega) rfl
    rfl rfl rfl rfl fun rvH => by
      rw [BitVec.add_zero]
      iStart as [#hctx [hhdrO [[%h128 [hesO [hct1O [hauthO hepoch]]]] hvec]]]
      iApply (msgBytes5_wp (block := block) (fieldOff := 0x18#64) (tag := 4#32) (tagByte := 0x22#8) (tag32 := 0x22#32)
        (fieldBs := u.es) (curBs := bs4 ++ encodeBytesField 3#32 u.hdr)
        (b0 := 10) (b1 := 11) (b2 := 12) (b3 := 13) (d1 := 24) (d2 := 25) (nextB := 14) (swap := true)
        (rem := (encodeBytesField 5#32 u.ct1).length)
        (⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
          SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
          ptsToU64 (msgPtr + 0x78#64) dq u.epoch)
        rvH hvi hmemcpy rfl rfl hvf hkey4 rfl
        (by dsimp only [bs4]; simp only [List.length_append, List.length_singleton]; omega) rfl
        rfl rfl rfl rfl fun rvE => by
          iStart as [#hctx [hesO [[%h128 [hhdrO [hct1O [hauthO hepoch]]]] hvec]]]
          iApply (msgBytes4Ret_wp (block := block) (fieldOff := 0x30#64) (tag := 5#32) (tagByte := 0x2a#8) (tag32 := 0x2a#32)
            (fieldBs := u.ct1) (curBs := (bs4 ++ encodeBytesField 3#32 u.hdr) ++ encodeBytesField 4#32 u.es)
            (outFull := bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
            (b0 := 14) (b1 := 15) (b2 := 16) (b3 := 17) (d1 := 27) (d2 := 28) (retB := 18)
            (⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
              SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
              OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
              ptsToU64 (msgPtr + 0x78#64) dq u.epoch)
            rvE hvi hmemcpy rfl rfl hvf hkey5 rfl
            (by dsimp only [bs4]; simp only [List.length_append, List.length_singleton]; omega)
            (by dsimp only [bs4]; rw [hmsg_eq, hraw_def]; simp only [List.append_assoc])
            rfl rfl rfl rfl rfl fun _ => by
              unfold UnchunkedCt1SentPBOwn
              iStart as [hct1O [[%h128 [hhdrO [hesO [hauthO hepoch]]]] hvec]]; iFrame!)
          iFrame!)
      iFrame!)
  rw [BitVec.add_zero]
  iFrame!

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC
