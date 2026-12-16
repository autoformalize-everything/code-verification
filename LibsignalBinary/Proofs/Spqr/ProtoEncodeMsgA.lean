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
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
import GeneratedLean.VDec.SpqrEncChainParamsDecomp
import GeneratedLean.VDec.SpqrEncAuthDecomp
import GeneratedLean.VDec.SpqrEncEpochDirDecomp
import ProofLib.ABI.V2
import ProofLib.VDec.V2

/-!
# SPQR v1.6.0 `prost::encoding::message::encode` Leaf A (`LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA`)

Proves `0-sorry` pre-reserved `AbiCallOk` contracts for `ChainParams::encode`,
`Authenticator::encode`, and `EpochDirection::encode` via `ProofLib.VDec.V2`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails ptsTo ptsToU32
  sepExists_intro pure_sepConj_intro_left addPState)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ProtoAuthenticator AuthenticatorPB
  EpochDirectionPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey encodeUint32Field
  encodeBytesField encodeMessage)
open CryptoVerification.SpqrV1.ProtoRepr (u32VarintFieldEncodedLen bytesFieldEncodedLen
  chainParamsPBEncodedLen authenticatorPBEncodedLen epochDirectionPBEncodedLen
  u32VarintFieldEncodedLen_le_six chainParamsPBEncodedLen_eq_proto
  authenticatorPBEncodedLen_eq_proto epochDirectionPBEncodedLen_eq_proto)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn EpochDirectionPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (msgEncChainParamsAtom
  msgEncAuthenticatorAtom msgEncEpochDirectionAtom veneer_none_of_all ProtoEncodePlacement
  ProtoEncodeCodeCtx SpqrByteVecCapOwn uninit_split_at prostEncodeVarintCapSpec
  prostMsgEncodeChainParamsCapSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (countLeadingZeros64_bitvec_eq_clz
  hw_u32_field_len_64 bv64_ofNat_add hw_bytes_field_len list_nil_of_bv64_len_eq_zero
  encodeKey_1_varint encodeKey_2_varint
  encodeKey_1_lenDelim encodeKey_2_lenDelim encodeKey_3_lenDelim encodeUint32Field_zero
  encodeUint32Field_ne_zero encodeBytesField_nil ctx_encode_varint ctx_msg_enc_cp
  ctx_msg_enc_auth ctx_msg_enc_dir VecHdrFacts VecBody
  TwoVecFrame twoVec_pack)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  ptsToU64_eq ofNat_add_one sub_eq_cap_ne_len
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs (
  vecCap_facts vecCap_open vecCap_close_u8
  encodeVarintV2Spec fnSpecAt_encodeVarint
  lift_msgEncodeFixed_v2 lift_msgEncodeDyn1_v2 lift_chainParams_v2
  msgBytes4RegRet_wp msgBytes6Body_wp
)
open GeneratedLean.VDec.SpqrEncChainParamsDecomp (spqrEncChainParamsMachCFG spqrEncChainParamsHints
  spqrEncChainParamsIR spqrEncChainParams_decompiled
  spqrEncChainParams_ir_0 spqrEncChainParams_ir_1 spqrEncChainParams_ir_2
  spqrEncChainParams_ir_3 spqrEncChainParams_ir_4 spqrEncChainParams_ir_5
  spqrEncChainParams_ir_6 spqrEncChainParams_ir_7 spqrEncChainParams_ir_8
  spqrEncChainParams_ir_9 spqrEncChainParams_ir_10)
open GeneratedLean.VDec.SpqrEncAuthDecomp (spqrEncAuthMachCFG spqrEncAuthHints
  spqrEncAuthIR spqrEncAuth_decompiled
  spqrEncAuth_ir_0 spqrEncAuth_ir_1 spqrEncAuth_ir_2 spqrEncAuth_ir_3 spqrEncAuth_ir_4
  spqrEncAuth_ir_13 spqrEncAuth_ir_14)
open GeneratedLean.VDec.SpqrEncEpochDirDecomp (spqrEncEpochDirMachCFG spqrEncEpochDirHints
  spqrEncEpochDirIR spqrEncEpochDir_decompiled
  spqrEncEpochDir_ir_0 spqrEncEpochDir_ir_1 spqrEncEpochDir_ir_2 spqrEncEpochDir_ir_3
  spqrEncEpochDir_ir_4 spqrEncEpochDir_ir_5 spqrEncEpochDir_ir_6 spqrEncEpochDir_ir_7
  spqrEncEpochDir_ir_16 spqrEncEpochDir_ir_17 spqrEncEpochDir_ir_18)
open VDec.IR (BlockId)
open VDec.V2 (CallCfg wpBlock wpBlock_step)

/-! ## 1. Shared V2 Arithmetic, Frame Helpers & Dead-Block Tables -/

private theorem sh6_eq (v : BitVec 64) : v >>> (6 % 64) = v >>> 6 := rfl
private theorem sh3_eq (v : BitVec 32) : v <<< (3 % 32) = v <<< 3 := rfl
private theorem trunc32_zext64 (v : BitVec 32) : BitVec.truncate 32 (v.zeroExtend 64) = v := by
  bv_solve

private theorem hw_u32_ir {v : BitVec 32} (hne : v ≠ 0#32) :
    ((((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
       ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3) +
       73#64) >>> 6) + 1#64) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  simpa only [countLeadingZeros64_bitvec_eq_clz] using hw_u32_field_len_64 hne

private theorem hw_u32_or1_ir {v : BitVec 32} (hne : v ≠ 0#32) :
    ((((BitVec.ofNat 64 (Arm64.countLeadingZeros ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
       ((BitVec.ofNat 64 (Arm64.countLeadingZeros ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
       73#64) >>> 6) + 1#64) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  have h1 : (v ||| 1#32).zeroExtend 64 = v.zeroExtend 64 ||| 1#64 := by bv_solve
  rw [h1]; exact hw_u32_ir hne

private theorem hw_bytes_ir {bs : List (BitVec 8)} (hne : bs ≠ []) (hlt : bs.length < 2 ^ 63) :
    BitVec.ofNat 64 bs.length +
      (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3) +
        73#64) >>> 6) + 1#64 =
      BitVec.ofNat 64 (bytesFieldEncodedLen bs) := by
  simpa only [countLeadingZeros64_bitvec_eq_clz] using hw_bytes_field_len hne hlt

private theorem hw_u32_add1_ir {v : BitVec 32} {k : Nat} (hne : v ≠ 0#32)
    (hlt : u32VarintFieldEncodedLen v + k < 2 ^ 64) :
    (((BitVec.ofNat 64 (Arm64.countLeadingZeros ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
      73#64) >>> 6) + BitVec.ofNat 64 (1 + k) =
    BitVec.ofNat 64 (u32VarintFieldEncodedLen v + k) := by
  rw [BitVec.ofNat_add 1, ← BitVec.add_assoc, show BitVec.ofNat 64 1 = 1#64 from rfl,
    hw_u32_or1_ir hne, bv64_ofNat_add hlt]

private theorem hw_bytes_add1_ir {bs : List (BitVec 8)} {k : Nat} (hne : bs ≠ [])
    (hlt : bs.length < 2 ^ 63) (hsum : bytesFieldEncodedLen bs + k < 2 ^ 64) :
    BitVec.ofNat 64 bs.length +
      (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3) +
        73#64) >>> 6) + BitVec.ofNat 64 (1 + k) =
    BitVec.ofNat 64 (bytesFieldEncodedLen bs + k) := by
  rw [BitVec.ofNat_add 1, ← BitVec.add_assoc, show BitVec.ofNat 64 1 = 1#64 from rfl,
    hw_bytes_ir hne hlt, bv64_ofNat_add hsum]

private theorem tag_wire_eq (tag : BitVec 32) :
    ((2#32 ||| (tag <<< 3)).zeroExtend 64) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
  dsimp only [WireType.toU32]; bv_solve

private theorem tag_wire_setWidth (tag : BitVec 32) :
    BitVec.setWidth 64 (tag <<< 3) ||| BitVec.setWidth 64 WireType.lengthDelimited.toU32 =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
  bv_solve

private theorem add_cs_false {a b : Nat} (hfit : a + b < 2 ^ 64)
    (h : ConditionHolds .CS (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true) : False := by
  simp [ConditionHolds, addPState, AtomSep.AddWithCarry, BitVec.msb_eq_decide] at h; omega

private theorem add_cc_zero_false {b : Nat}
    (h : ConditionHolds .CC (addPState 0#64 (BitVec.ofNat 64 b)) = false) : False := by
  simp [ConditionHolds, addPState, AtomSep.AddWithCarry, BitVec.msb_eq_decide] at h; omega

private def twoVecPts (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (v1 v2 : List (BitVec 8)) : SepProp :=
  ptsTo msgPtr dq (leBytes64 (BitVec.ofNat 64 cap1)) ∗
  ptsTo (msgPtr + 8#64) dq (leBytes64 bufPtr1) ∗
  ptsTo (msgPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 v1.length)) ∗
  VecBody block bufPtr1 dq cap1 v1 ∗
  ptsTo (msgPtr + 24#64) dq (leBytes64 (BitVec.ofNat 64 cap2)) ∗
  ptsTo (msgPtr + 32#64) dq (leBytes64 bufPtr2) ∗
  ptsTo (msgPtr + 40#64) dq (leBytes64 (BitVec.ofNat 64 v2.length)) ∗
  VecBody block bufPtr2 dq cap2 v2

private abbrev twoVecRest1 (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat)
    (v1 v2 : List (BitVec 8)) : SepProp :=
  ptsTo msgPtr dq (leBytes64 (BitVec.ofNat 64 cap1)) ∗
  ptsTo (msgPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 v1.length)) ∗
  ptsTo (msgPtr + 24#64) dq (leBytes64 (BitVec.ofNat 64 cap2)) ∗
  ptsTo (msgPtr + 32#64) dq (leBytes64 bufPtr2) ∗
  ptsTo (msgPtr + 40#64) dq (leBytes64 (BitVec.ofNat 64 v2.length)) ∗
  VecBody block bufPtr2 dq cap2 v2

private abbrev twoVecRest2 (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat)
    (v1 v2 : List (BitVec 8)) : SepProp :=
  ptsTo msgPtr dq (leBytes64 (BitVec.ofNat 64 cap1)) ∗
  ptsTo (msgPtr + 8#64) dq (leBytes64 bufPtr1) ∗
  ptsTo (msgPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 v1.length)) ∗
  VecBody block bufPtr1 dq cap1 v1 ∗
  ptsTo (msgPtr + 24#64) dq (leBytes64 (BitVec.ofNat 64 cap2)) ∗
  ptsTo (msgPtr + 40#64) dq (leBytes64 (BitVec.ofNat 64 v2.length))

private theorem twoVecPts_eq (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (v1 v2 : List (BitVec 8)) :
    twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 =
      TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 := rfl

private theorem ptsToU32_eq (p : BitVec 64) (dq : Dfrac) (w : BitVec 32) :
    ptsToU32 p dq w = ptsTo p dq (leBytes32 w) := rfl

private theorem twoVec_open (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (v1 v2 : List (BitVec 8)) :
    (SpqrByteVecOwn block msgPtr dq v1 ∗ SpqrByteVecOwn block (msgPtr + 24#64) dq v2) ⊢
      ∃ₛ cap1 : Nat, ∃ₛ bufPtr1 : BitVec 64, ∃ₛ cap2 : Nat, ∃ₛ bufPtr2 : BitVec 64,
        ⌜VecHdrFacts msgPtr bufPtr1 cap1 v1 ∧ VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 v2⌝ ∗
        twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 := by
  unfold SpqrByteVecOwn
  iStart as [h1 h2]
  iDestruct h1 as ⟨%c1, %b1, %hp1, hc1, hp1W, hl1, hb1⟩
  iDestruct h2 as ⟨%c2, %b2, %hp2, hc2, hp2W, hl2, hb2⟩
  have hoff32 : msgPtr + 24#64 + 8#64 = msgPtr + 32#64 := by bv_solve
  have hoff40 : msgPtr + 24#64 + 16#64 = msgPtr + 40#64 := by bv_solve
  rw [hoff32, hoff40]; simp only [ptsToU64_eq]
  iExists c1; iExists b1; iExists c2; iExists b2
  dsimp only [twoVecPts, VecBody]; iFrame!

private def dirFramePts (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat)
    (ed : EpochDirectionPB) (pad : List (BitVec 8)) : SepProp :=
  twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev ∗
  ptsTo (msgPtr + 48#64) dq (leBytes32 ed.ctr) ∗
  ptsTo (msgPtr + 52#64) dq pad

private theorem dirFramePts_pack (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat)
    (ed : EpochDirectionPB) (pad : List (BitVec 8))
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev) :
    dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ⊢
      EpochDirectionPBOwn block msgPtr dq ed := by
  dsimp only [dirFramePts, EpochDirectionPBOwn]
  rw [twoVecPts_eq, ← ptsToU32_eq]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left hpad ?_
  exact Entails.trans
    (AtomSep.sepConj_mono_left _ (twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev hp1 hp2))
    (by sep_perm)

private def deadCpBlocks : List BlockId := [11, 12]
private def deadAuthBlocks : List BlockId := [16, 17, 18, 19, 20, 21, 22]
private def deadDirBlocks : List BlockId := [20, 21, 22, 23, 24, 25, 26]

private theorem encodeMessage_len {α : Type} (f : α → List (BitVec 8)) (tag : BitVec 32) (x : α) :
    (encodeMessage f tag x).length =
      (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 (f x).length)).length + (f x).length := by
  unfold encodeMessage; rw [List.length_append, List.length_append]

private theorem mk_hvi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {vecPtr bufPtr : BitVec 64} {cap : Nat} {addr : BitVec 64}
    (haddr : addr = pl.atomAddr ProtoVarintBase.encodeVarintAtom.id + 0#64)
    (hvarint : ctx ⊢ CodeAtomLoaded ProtoVarintBase.encodeVarintAtom pl) :
    ∀ val cur, AbiCallOk onExit addr ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur) :=
  fun val cur => by
    rw [haddr, BitVec.add_zero]
    exact prost_encode_varint_cap_atom_ok val vecPtr bufPtr cap cur hvarint

private theorem mk_hmem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {dq : Dfrac} {addr : BitVec 64}
    (haddr : addr = pl.symAddr "memcpy")
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    ∀ srcBs, AbiCallOk onExit addr ctx (VerifiedLibraries.MuslRust.memcpyUninitSpec dq srcBs) :=
  fun srcBs => by
    rw [haddr]; exact AbiCallOk.mono_ctx hmemcpy (memcpy_uninit_sym_ok dq srcBs hsym)

/-! ## 2. Public Pre-Reserved `AbiCallOk` Contracts -/

set_option hygiene false in
local macro "prove_hven" hfield:term "," offs:term : tactic =>
  `(tactic| (
    intro off hoff
    exact veneer_none_of_all $hfield (by
      have : off ∈ $offs := by revert off hoff; decide +kernel
      exact this)))

set_option hygiene false in
local macro "step_blk" k:term "," blk:ident : tactic =>
  `(tactic| (
    iApply (wpBlock_step (rfl : ir.blocks[$k]? = some $blk))
    unfold $blk
    wp_steps))

set_option hygiene false in
local macro "cp_finish_len" hlenEq:term "," br1:tacticSeq "," br2:tacticSeq : tactic =>
  `(tactic| (
    rw [$hlenEq:term]
    msg_call_varint_fit (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length), bs1, rv2,
      (dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega)
    wp_steps; wp_branch hj'
    · $br1
    · $br2))

/-- Pre-reserved `prost::encoding::message::encode<ChainParams, Vec<u8>>`. -/
public theorem prost_msg_encode_chain_params_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncChainParamsAtom.id) ctx
      (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) := by
  have hcode := ctx_msg_enc_cp hctx
  have hvarint := ctx_encode_varint hctx
  have hven : ∀ off ∈ (spqrEncChainParamsMachCFG.markDeadBlocks deadCpBlocks).liveCallOffsets,
      pl.veneerAt msgEncChainParamsAtom.id off = none := by
    prove_hven hpl.ven_msg_enc_cp, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncChainParamsOffs
  refine lift_chainParams_v2 msgEncChainParamsAtom spqrEncChainParamsMachCFG
    spqrEncChainParamsHints spqrEncChainParamsIR deadCpBlocks 48 tag p vecPtr bufPtr cap bs
    hcode hven spqrEncChainParams_decompiled
    (fun ab x0 x1 x2 hx0 hx1 hx2 _ _ hfit => ?_)
    (hnoGot := by decide +kernel) (hentry0 := by decide +kernel)
    (hchkShape := by dsimp only [CallSig.c]; decide +kernel)
    (hstrong := by decide +kernel)
  let cfg := CallCfg.ofFn pl (spqrEncChainParamsMachCFG.markDeadBlocks deadCpBlocks)
    spqrEncChainParamsHints 48 .sysv
  let ir := spqrEncChainParamsIR.markDeadBlocks deadCpBlocks
  let outFull := bs ++ encodeMessage ChainParamsPB.encodeRaw tag p
  let post : List VDec.IR.Val → SepProp := fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull
  iStart as [#hctx hvec]
  iDestruct (vecCap_facts) with [hvec] as [%hpv hvec]
  rcases hpv with ⟨hvf, hle0⟩
  have ⟨_, hc63, _, hbbd⟩ := hvf
  have hmsg_len := encodeMessage_len ChainParamsPB.encodeRaw tag p
  have hraw_len_eq : (ChainParamsPB.encodeRaw p).length = chainParamsPBEncodedLen p :=
    chainParamsPBEncodedLen_eq_proto p
  have hul_j := u32VarintFieldEncodedLen_le_six p.maxJump
  have hul_o := u32VarintFieldEncodedLen_le_six p.maxOooKeys
  let bs1 := bs ++ encodeKey tag .lengthDelimited
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)
  have hout2 : bs2 ++ ChainParamsPB.encodeRaw p = outFull := by
    dsimp only [bs2, bs1, outFull, encodeMessage]; simp only [List.append_assoc]
  have hfit_raw : bs2.length + (ChainParamsPB.encodeRaw p).length ≤ cap := by
    dsimp only [bs2, bs1]; rw [List.length_append, List.length_append]; rw [hmsg_len] at hfit; omega
  have hB4 : ∀ {curBs : List (BitVec 8)}, p.maxOooKeys ≠ 0#32 →
      curBs.length + (encodeUint32Field 2#32 p.maxOooKeys).length ≤ cap →
      curBs ++ encodeUint32Field 2#32 p.maxOooKeys = outFull →
      (□ ctx ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
        wpBlock onExit cfg ir ab post 4 [.i64 vecPtr, .i64 (p.maxOooKeys.zeroExtend 64)] post := by
    intro curBs hooo_ne hfit_o hout_o
    have henc_o : encodeUint32Field 2#32 p.maxOooKeys =
        [0x10#8] ++ encodeVarint (p.maxOooKeys.zeroExtend 64) := by
      rw [encodeUint32Field_ne_zero 2#32 p.maxOooKeys hooo_ne, encodeKey_2_varint]
    have hvpos := encodeVarint_len_pos (p.maxOooKeys.zeroExtend 64)
    have hfit_1 : curBs.length + 1 + (encodeVarint (p.maxOooKeys.zeroExtend 64)).length ≤ cap := by
      rw [henc_o, List.length_append, List.length_singleton] at hfit_o; omega
    have hout' : (curBs ++ [0x10#8]) ++ encodeVarint (p.maxOooKeys.zeroExtend 64) = outFull := by
      rw [List.append_assoc, ← henc_o]; exact hout_o
    iStart as [#hctx hvec]
    iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    msg_push_u8 (rfl : ir.blocks[4]? = some spqrEncChainParams_ir_4), spqrEncChainParams_ir_4,
      (rfl : ir.blocks[5]? = some spqrEncChainParams_ir_5), spqrEncChainParams_ir_5, curBs, 0x10#8
    simp only [trunc32_zext64]
    wp_tail_call (encodeVarintV2Spec (p.maxOooKeys.zeroExtend 64) vecPtr bufPtr cap (curBs ++ [0x10#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (p.maxOooKeys.zeroExtend 64) vecPtr bufPtr cap (curBs ++ [0x10#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    rw [show ir.allocas = [] from rfl]
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]; simp only [AtomSep.emp_sepConj]
    iIntros %rv hvec; iModIntro; rw [hout']; iExact hvec
  have hB3 : ∀ (rv : BitVec 64), p.maxJump = 0#32 →
      (□ ctx ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ⊢
        wpBlock onExit cfg ir ab post 3 [.i64 (p.maxOooKeys.zeroExtend 64), .i64 rv, .i64 vecPtr] post := by
    intro rv hj0
    have hraw_j0 : ChainParamsPB.encodeRaw p = encodeUint32Field 2#32 p.maxOooKeys := by
      unfold ChainParamsPB.encodeRaw; rw [hj0, encodeUint32Field_zero, List.nil_append]
    iStart as [#hctx hvec]
    step_blk 3, spqrEncChainParams_ir_3
    wp_branch hooo
    · have hooo0 : p.maxOooKeys = 0#32 := by simpa using hooo
      rw [hraw_j0, hooo0, encodeUint32Field_zero, List.append_nil] at hout2
      step_blk 10, spqrEncChainParams_ir_10
      wp_ret_raw; rw [hout2]; iExact hvec
    · iApply (hB4 (by simpa using hooo) (by rw [← hraw_j0]; exact hfit_raw) (by rw [← hraw_j0]; exact hout2))
      iFrame!
  have hB8 : p.maxJump ≠ 0#32 →
      (□ ctx ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ⊢
        wpBlock onExit cfg ir ab post 8
          [.i64 vecPtr, .i64 (p.maxJump.zeroExtend 64), .i64 (p.maxOooKeys.zeroExtend 64)] post := by
    intro hj_ne
    have henc_j : encodeUint32Field 1#32 p.maxJump =
        [0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64) := by
      rw [encodeUint32Field_ne_zero 1#32 p.maxJump hj_ne, encodeKey_1_varint]
    have hraw_eq : ChainParamsPB.encodeRaw p =
        ([0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64)) ++ encodeUint32Field 2#32 p.maxOooKeys := by
      unfold ChainParamsPB.encodeRaw; rw [henc_j]
    have hvpos := encodeVarint_len_pos (p.maxJump.zeroExtend 64)
    have hfit_j : bs2.length + 1 + (encodeVarint (p.maxJump.zeroExtend 64)).length +
        (encodeUint32Field 2#32 p.maxOooKeys).length ≤ cap := by
      rw [hraw_eq] at hfit_raw; simp only [List.length_append, List.length_singleton] at hfit_raw; omega
    iStart as [#hctx hvec]
    iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    msg_push_u8 (rfl : ir.blocks[8]? = some spqrEncChainParams_ir_8), spqrEncChainParams_ir_8,
      (rfl : ir.blocks[9]? = some spqrEncChainParams_ir_9), spqrEncChainParams_ir_9, bs2, 0x08#8
    simp only [trunc32_zext64]
    msg_call_varint_fit (p.maxJump.zeroExtend 64), (bs2 ++ [0x08#8]), rv,
      (dsimp only [BitVec.zeroExtend] at *; omega)
    let bsAfterJ := (bs2 ++ [0x08#8]) ++ encodeVarint (p.maxJump.zeroExtend 64)
    have hout_after : bsAfterJ ++ encodeUint32Field 2#32 p.maxOooKeys = outFull := by
      dsimp only [bsAfterJ]
      rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x08#8], ← hraw_eq, hout2]
    wp_steps; wp_branch hooo
    · iApply (hB4 (by simpa using hooo)
        (by dsimp only [bsAfterJ]; simp only [List.length_append, List.length_singleton]; omega) hout_after)
      iFrame!
    · have hooo0 : p.maxOooKeys = 0#32 := by simpa using hooo
      rw [hooo0, encodeUint32Field_zero, List.append_nil] at hout_after
      step_blk 10, spqrEncChainParams_ir_10
      wp_ret_raw
      rw [show (bs2 ++ [0x08#8]) ++ encodeVarint (p.maxJump.zeroExtend 64) = outFull from hout_after]
      iExact hvec
  step_blk 0, spqrEncChainParams_ir_0
  rw [hx0, hx1, hx2, sh3_eq, tag_wire_eq]
  msg_call_varint_fit (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64), bs, rv,
    (rw [tag_wire_setWidth]; rw [hmsg_len] at hfit; unfold encodeKey at hfit; omega)
  wp_steps; wp_branch hj
  · have hj0 : p.maxJump = 0#32 := by simpa using hj
    step_blk 6, spqrEncChainParams_ir_6
    wp_branch ho
    · have ho_ne : p.maxOooKeys ≠ 0#32 := by simpa using ho
      step_blk 2, spqrEncChainParams_ir_2
      simp only [trunc32_zext64]; rw [hw_u32_or1_ir ho_ne]
      cp_finish_len (show BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxOooKeys) =
          BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [hj0, u32VarintFieldEncodedLen]),
        (exfalso; simp [hj0] at hj'), (iApply (hB3 rv2 hj0); iFrame!)
    · have ho0 : p.maxOooKeys = 0#32 := by simpa using ho
      step_blk 7, spqrEncChainParams_ir_7
      cp_finish_len (show (0#64 : BitVec 64) = BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [hj0, ho0, u32VarintFieldEncodedLen]),
        (iApply (hB3 rv2 hj0); iFrame!), (exfalso; simp [hj0] at hj')
  · have hj_ne : p.maxJump ≠ 0#32 := by simpa using hj
    step_blk 1, spqrEncChainParams_ir_1
    simp only [trunc32_zext64]; rw [hw_u32_or1_ir hj_ne]
    wp_branch ho
    · have ho0 : p.maxOooKeys = 0#32 := by simpa using ho
      step_blk 7, spqrEncChainParams_ir_7
      rw [BitVec.zero_add]
      cp_finish_len (show BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump) =
          BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [ho0, u32VarintFieldEncodedLen]),
        (exfalso; exact hj_ne (by simpa using hj')), (iApply (hB8 hj_ne); iFrame!)
    · have ho_ne : p.maxOooKeys ≠ 0#32 := by simpa using ho
      step_blk 2, spqrEncChainParams_ir_2
      simp only [trunc32_zext64]
      rw [hw_u32_add1_ir ho_ne (by omega)]
      cp_finish_len (show BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxOooKeys +
          u32VarintFieldEncodedLen p.maxJump) = BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; rw [Nat.add_comm]),
        (iApply (hB8 hj_ne); iFrame!), (exfalso; exact hj_ne (by simpa using hj'))

/-- Pre-reserved `prost::encoding::message::encode<Authenticator, Vec<u8>>` (hardcoded tag `2`). -/
public theorem prost_msg_encode_authenticator_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (a : AuthenticatorPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoAuthenticatorOwn block msgPtr dq a)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs 112) := by
  have hcode := ctx_msg_enc_auth hctx
  have hvarint := ctx_encode_varint hctx
  have hven : ∀ off ∈ (spqrEncAuthMachCFG.markDeadBlocks deadAuthBlocks).liveCallOffsets,
      pl.veneerAt msgEncAuthenticatorAtom.id off = none := by
    prove_hven hpl.ven_msg_enc_auth, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncAuthenticatorOffs
  refine lift_msgEncodeFixed_v2 msgEncAuthenticatorAtom spqrEncAuthMachCFG
    spqrEncAuthHints spqrEncAuthIR deadAuthBlocks 48 112 msgPtr vecPtr bufPtr
    (ProtoAuthenticatorOwn block msgPtr dq a) (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a)
    cap bs hcode hven spqrEncAuth_decompiled
    (fun ab hfit => ?_)
    (hnoGot := by decide +kernel) (hentry0 := by decide +kernel)
    (hchkShape := by dsimp only [CallSig.c]; decide +kernel)
    (hstrong := by decide +kernel)
  let cfg := CallCfg.ofFn pl (spqrEncAuthMachCFG.markDeadBlocks deadAuthBlocks) spqrEncAuthHints 48 .sysv
  let ir := spqrEncAuthIR.markDeadBlocks deadAuthBlocks
  let outFull := bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a
  let post : List VDec.IR.Val → SepProp := fun _ =>
    ProtoAuthenticatorOwn block msgPtr dq a ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull
  iStart as [#hctx [hauth hvec]]
  have hmsg_eq : encodeMessage ProtoAuthenticator.encodeRaw 2#32 a =
      [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) ++
        ProtoAuthenticator.encodeRaw a := by
    unfold encodeMessage; rw [encodeKey_2_lenDelim]
  have hraw_def : ProtoAuthenticator.encodeRaw a =
      encodeBytesField 1#32 a.rootKey ++ encodeBytesField 2#32 a.macKey := rfl
  have hmsg_len := encodeMessage_len ProtoAuthenticator.encodeRaw 2#32 a
  rw [encodeKey_2_lenDelim, List.length_singleton] at hmsg_len
  have hraw_len_eq : (ProtoAuthenticator.encodeRaw a).length = authenticatorPBEncodedLen a :=
    authenticatorPBEncodedLen_eq_proto a
  iDestruct (vecCap_open (by omega)) with [hvec] as [%hpv [hvCap [hvBuf [hvLen [hbuf hu]]]]]
  rcases hpv with ⟨hvf, hle0⟩
  have ⟨_, hc63, _, hbbd⟩ := hvf
  unfold ProtoAuthenticatorOwn
  iDestruct hauth as [%hmsg48 hvecs]
  iDestruct (twoVec_open block msgPtr dq a.rootKey a.macKey)
    with [hvecs] as ⟨%cap1, %bufPtr1, %cap2, %bufPtr2, %hauthP, htv⟩
  rcases hauthP with ⟨hp1, hp2⟩
  have ⟨_, hr_le, hr_63, _, hr_bd⟩ := hp1
  have ⟨_, hm_le, hm_63, _, hm_bd⟩ := hp2
  have hr_lt63 : a.rootKey.length < 2 ^ 63 := by omega
  have hm_lt63 : a.macKey.length < 2 ^ 63 := by omega
  have hraw_lt64 : bytesFieldEncodedLen a.rootKey + bytesFieldEncodedLen a.macKey < 2 ^ 64 := by
    have : (ProtoAuthenticator.encodeRaw a).length < 2 ^ 63 := by omega
    rw [hraw_len_eq] at this; unfold authenticatorPBEncodedLen at this; omega
  have hpack_auth : twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ⊢
      ProtoAuthenticatorOwn block msgPtr dq a := by
    rw [twoVecPts_eq]
    exact pure_sepConj_intro_left hmsg48
      (twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey hp1 hp2)
  have hvi := mk_hvi (onExit := onExit) (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
    (addr := cfg.symAddr 1) rfl hvarint
  have hmem := mk_hmem (onExit := onExit) (dq := dq) (addr := cfg.symAddr 0) rfl hsym_memcpy hmemcpy
  have hB8 : ∀ {curBs : List (BitVec 8)} (rv : BitVec 64),
      curBs.length + (encodeBytesField 2#32 a.macKey).length ≤ cap →
      curBs ++ encodeBytesField 2#32 a.macKey = outFull →
      (□ ctx ∗ twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlock onExit cfg ir ab post 8
        [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 rv, .i64 vecPtr, .i64 msgPtr] post := by
    intro curBs rv hfit_m hout_m
    dsimp only [twoVecPts]
    iStart as [#hctx [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] hvec]]
    iApply (msgBytes4RegRet_wp (block := block) (ptrOff := 0x20#64) (tag := 2#32) (tagByte := 0x12#8) (tag32 := 0x12#32)
      (b0 := 8) (b1 := 9) (b2 := 10) (b3 := 11) (d1 := 20) (d2 := 21) (retB := 12)
      (twoVecRest2 block msgPtr bufPtr1 dq cap1 cap2 a.rootKey a.macKey)
      rv hvi hmem rfl rfl hvf hm_le hm_63 hm_bd encodeKey_2_lenDelim rfl hfit_m hout_m
      rfl rfl rfl rfl rfl fun _ => by
        dsimp only [twoVecRest2]
        iStart as [hp2W [hb2 [[hc1 [hp1W [hl1 [hb1 [hc2 hl2]]]]] hvec]]]
        dsimp only [post]
        iSplitL [hc1 hp1W hl1 hb1 hc2 hp2W hl2 hb2]
        · iApply (hpack_auth); dsimp only [twoVecPts]; iFrame!
        · iExact hvec)
    dsimp only [twoVecRest2]; iFrame!
  have hB4 : (□ ctx ∗ twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ [0x12#8])) ⊢
      wpBlock onExit cfg ir ab post 4
        [.i64 vecPtr, .i64 (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length),
         .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length), .i64 msgPtr] post := by
    let bs1 := bs ++ [0x12#8]
    let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)
    iStart as [#hctx [htwo hvec]]
    step_blk 4, spqrEncAuth_ir_4
    msg_call_varint_fit (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length), bs1, rv,
      (dsimp only [bs1]; simp only [List.length_append, List.length_singleton]; omega)
    wp_steps; wp_branch hr
    · have hr0 : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hr)
      have hraw_r0 : ProtoAuthenticator.encodeRaw a = encodeBytesField 2#32 a.macKey := by
        rw [hraw_def, hr0, encodeBytesField_nil, List.nil_append]
      iApply (hB8 (curBs := bs2) rv
        (by dsimp only [bs2, bs1]; rw [← hraw_r0]; simp only [List.length_append, List.length_singleton]; omega)
        (by dsimp only [bs2, bs1, outFull]; rw [← hraw_r0, hmsg_eq]; simp only [List.append_assoc]))
      iFrame!
    · have hr_ne' : a.rootKey ≠ [] := fun h => by simp [h] at hr
      have hraw_len : (ProtoAuthenticator.encodeRaw a).length =
          (encodeBytesField 1#32 a.rootKey).length + (encodeBytesField 2#32 a.macKey).length := by
        rw [hraw_def, List.length_append]
      dsimp only [twoVecPts]
      iDestruct htwo as [hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]]
      iApply (msgBytes6Body_wp (block := block) (curBs := bs2) (tag := 1#32) (tagByte := 0x0a#8) (tag32 := 0x0a#32)
        (b1 := 5) (b2 := 6) (b3 := 7) (d1 := 17) (d2 := 18) (nextB := 8)
        (rem := (encodeBytesField 2#32 a.macKey).length)
        (twoVecRest1 block msgPtr bufPtr2 dq cap1 cap2 a.rootKey a.macKey)
        hvi hmem rfl rfl hvf hr_ne' hr_le hr_63 hr_bd encodeKey_1_lenDelim rfl
        (by dsimp only [bs2, bs1]; simp only [List.length_append, List.length_singleton]; omega) rfl
        rfl rfl rfl fun rv3 => by
          dsimp only [twoVecRest1]
          iStart as [#hctx [hp1W [hb1 [[hc1 [hl1 [hc2 [hp2W [hl2 hb2]]]]] hvec]]]]
          iApply (hB8 (curBs := bs2 ++ encodeBytesField 1#32 a.rootKey) rv3
            (by dsimp only [bs2, bs1]; simp only [List.length_append, List.length_singleton]; omega)
            (by dsimp only [bs2, bs1, outFull]; rw [hmsg_eq, hraw_def]; simp only [List.append_assoc]))
          dsimp only [twoVecPts]; iFrame!)
      dsimp only [twoVecRest1]; iFrame!
  dsimp only [twoVecPts]
  iDestruct htv as [hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]]
  msg_push_u8 (rfl : ir.blocks[0]? = some spqrEncAuth_ir_0), spqrEncAuth_ir_0,
    (rfl : ir.blocks[1]? = some spqrEncAuth_ir_1), spqrEncAuth_ir_1, bs, 0x12#8
  wp_branch hr
  · have hr0 : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hr)
    step_blk 13, spqrEncAuth_ir_13
    wp_branch hm
    · have hm_ne : a.macKey ≠ [] := fun h => by simp [h] at hm
      step_blk 3, spqrEncAuth_ir_3
      rw [sh6_eq, hw_bytes_ir hm_ne hm_lt63]
      wp_branch hov
      · exact False.elim (add_cs_false (a := bytesFieldEncodedLen a.macKey) (b := 0) (by omega) hov)
      rw [show BitVec.ofNat 64 (bytesFieldEncodedLen a.macKey) =
          BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
        rw [hraw_len_eq]; unfold authenticatorPBEncodedLen; simp [hr0, bytesFieldEncodedLen]]
      iApply (hB4); dsimp only [twoVecPts, VecBody]; iFrame!
    · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hm)
      step_blk 14, spqrEncAuth_ir_14
      wp_branch hcc
      · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
          rw [hraw_len_eq]; unfold authenticatorPBEncodedLen; simp [hr0, hm0, bytesFieldEncodedLen]]
        iApply (hB4); dsimp only [twoVecPts, VecBody]; iFrame!
      · exfalso; simp [ConditionHolds, addPState, AtomSep.AddWithCarry] at hcc
  · have hr_ne : a.rootKey ≠ [] := fun h => by simp [h] at hr
    step_blk 2, spqrEncAuth_ir_2
    rw [sh6_eq, hw_bytes_ir hr_ne hr_lt63]
    wp_branch hm
    · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hm)
      step_blk 14, spqrEncAuth_ir_14
      wp_branch hcc
      · rw [show (0#64 : BitVec 64) + BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey) =
            BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
          rw [BitVec.zero_add, hraw_len_eq]; unfold authenticatorPBEncodedLen; simp [hm0, bytesFieldEncodedLen]]
        iApply (hB4); dsimp only [twoVecPts, VecBody]; iFrame!
      · exact False.elim (add_cc_zero_false hcc)
    · have hm_ne : a.macKey ≠ [] := fun h => by simp [h] at hm
      step_blk 3, spqrEncAuth_ir_3
      rw [sh6_eq, hw_bytes_ir hm_ne hm_lt63]
      wp_branch hov
      · exact False.elim (add_cs_false (by omega) hov)
      rw [hw_bytes_add1_ir hm_ne hm_lt63 (by omega),
        show BitVec.ofNat 64 (bytesFieldEncodedLen a.macKey + bytesFieldEncodedLen a.rootKey) =
          BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
        rw [hraw_len_eq]; unfold authenticatorPBEncodedLen; rw [Nat.add_comm]]
      iApply (hB4); dsimp only [twoVecPts, VecBody]; iFrame!

private theorem dir_blk4_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {tag : BitVec 32}
    {msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64} {dq : Dfrac}
    {ed : EpochDirectionPB} {pad : List (BitVec 8)} {cap cap1 cap2 : Nat}
    {bs : List (BitVec 8)} {ab : VDec.IR.AllocaId → BitVec 64}
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvarint : ctx ⊢ CodeAtomLoaded ProtoVarintBase.encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hvf : ProtoEncodeMsgABase.VecCapFacts vecPtr bufPtr cap)
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev)
    (hfit : bs.length + (encodeMessage EpochDirectionPB.encodeRaw tag ed).length ≤ cap) :
    (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeKey tag .lengthDelimited)) ⊢
    wpBlock onExit
      (CallCfg.ofFn pl (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks) spqrEncEpochDirHints 48 .sysv)
      (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks) ab
      (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed))
      4 [.i64 vecPtr, .i64 (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length),
         .i64 (ed.ctr.zeroExtend 64), .i64 (BitVec.ofNat 64 ed.next.length),
         .i64 (BitVec.ofNat 64 ed.prev.length), .i64 msgPtr]
      (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed)) := by
  let cfg := CallCfg.ofFn pl (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks) spqrEncEpochDirHints 48 .sysv
  let ir := spqrEncEpochDirIR.markDeadBlocks deadDirBlocks
  let outFull := bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed
  let post : List VDec.IR.Val → SepProp := fun _ =>
    EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull
  have ⟨_, hc63, _, hbbd⟩ := hvf
  have ⟨_, hn_le, hn_63, _, hn_bd⟩ := hp1
  have ⟨_, hp_le, hp_63, _, hp_bd⟩ := hp2
  have hraw_def : EpochDirectionPB.encodeRaw ed =
      encodeUint32Field 1#32 ed.ctr ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := rfl
  have hmsg_len := encodeMessage_len EpochDirectionPB.encodeRaw tag ed
  rw [hmsg_len] at hfit
  have hpack := dirFramePts_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad hpad hp1 hp2
  have hvi := mk_hvi (onExit := onExit) (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
    (addr := cfg.symAddr 1) rfl hvarint
  have hmem := mk_hmem (onExit := onExit) (dq := dq) (addr := cfg.symAddr 0) rfl hsym_memcpy hmemcpy
  have hB11 : ∀ {curBs : List (BitVec 8)} (rv : BitVec 64),
      curBs.length + (encodeBytesField 3#32 ed.prev).length ≤ cap →
      curBs ++ encodeBytesField 3#32 ed.prev = outFull →
      (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlock onExit cfg ir ab post 11
        [.i64 (BitVec.ofNat 64 ed.prev.length), .i64 rv, .i64 vecPtr, .i64 msgPtr] post := by
    intro curBs rv hfit_p hout_p
    dsimp only [dirFramePts, twoVecPts]
    iStart as [#hctx [[[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]] hvec]]
    iApply (msgBytes4RegRet_wp (block := block) (ptrOff := 0x20#64) (tag := 3#32) (tagByte := 0x1a#8) (tag32 := 0x1a#32)
      (b0 := 11) (b1 := 12) (b2 := 13) (b3 := 14) (d1 := 24) (d2 := 25) (retB := 15)
      (twoVecRest2 block msgPtr bufPtr1 dq cap1 cap2 ed.next ed.prev ∗
        ptsTo (msgPtr + 48#64) dq (leBytes32 ed.ctr) ∗ ptsTo (msgPtr + 52#64) dq pad)
      rv hvi hmem rfl rfl hvf hp_le hp_63 hp_bd encodeKey_3_lenDelim rfl hfit_p hout_p
      rfl rfl rfl rfl rfl fun _ => by
        dsimp only [twoVecRest2]
        iStart as [hp2W [hb2 [[[[hc1 [hp1W [hl1 [hb1 [hc2 hl2]]]]] [hctr hpadW]]] hvec]]]
        dsimp only [post]
        iSplitL [hc1 hp1W hl1 hb1 hc2 hp2W hl2 hb2 hctr hpadW]
        · iApply (hpack); dsimp only [dirFramePts, twoVecPts]; iFrame!
        · iExact hvec)
    dsimp only [twoVecRest2]; iFrame!
  have hB7 : ∀ {curBs : List (BitVec 8)} (rv : BitVec 64),
      curBs.length + (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length ≤ cap →
      curBs ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev = outFull →
      (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlock onExit cfg ir ab post 7
        [.i64 (BitVec.ofNat 64 ed.next.length), .i64 (BitVec.ofNat 64 ed.prev.length),
         .i64 vecPtr, .i64 msgPtr, .i64 rv] post := by
    intro curBs rv hfit_np hout_np
    iStart as [#hctx [hdir hvec]]
    step_blk 7, spqrEncEpochDir_ir_7
    wp_branch hn
    · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hn)
      rw [hn0, encodeBytesField_nil, List.append_nil] at hout_np
      iApply (hB11 rv (by rw [hn0, encodeBytesField_nil] at hfit_np; simpa using hfit_np) hout_np)
      iFrame!
    · have hn_ne' : ed.next ≠ [] := fun h => by simp [h] at hn
      dsimp only [dirFramePts, twoVecPts]
      iDestruct hdir as [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]]
      iApply (msgBytes6Body_wp (block := block) (tag := 2#32) (tagByte := 0x12#8) (tag32 := 0x12#32)
        (b1 := 8) (b2 := 9) (b3 := 10) (d1 := 21) (d2 := 22) (nextB := 11)
        (rem := (encodeBytesField 3#32 ed.prev).length)
        (twoVecRest1 block msgPtr bufPtr2 dq cap1 cap2 ed.next ed.prev ∗
          ptsTo (msgPtr + 48#64) dq (leBytes32 ed.ctr) ∗ ptsTo (msgPtr + 52#64) dq pad)
        hvi hmem rfl rfl hvf hn_ne' hn_le hn_63 hn_bd encodeKey_2_lenDelim rfl
        (by omega) rfl rfl rfl rfl fun rv3 => by
          dsimp only [twoVecRest1]
          iStart as [#hctx [hp1W [hb1 [[[[hc1 [hl1 [hc2 [hp2W [hl2 hb2]]]]] [hctr hpadW]]] hvec]]]]
          iApply (hB11 rv3 (by rw [List.length_append]; omega) hout_np)
          dsimp only [dirFramePts, twoVecPts]; iFrame!)
      dsimp only [twoVecRest1]; iFrame!
  let bs1 := bs ++ encodeKey tag .lengthDelimited
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)
  iStart as [#hctx [hdir hvec]]
  step_blk 4, spqrEncEpochDir_ir_4
  msg_call_varint_fit (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length), bs1, rv,
    (dsimp only [bs1]; rw [List.length_append]; omega)
  wp_steps; wp_branch hc
  · have hc0 : ed.ctr = 0#32 := by simpa using hc
    have hraw_c0 : EpochDirectionPB.encodeRaw ed =
        encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := by
      rw [hraw_def, hc0, encodeUint32Field_zero, List.nil_append]
    iApply (hB7 (curBs := bs2) rv
      (by
        have hlen_c0 : (EpochDirectionPB.encodeRaw ed).length =
            (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length := by
          rw [hraw_c0, List.length_append]
        dsimp only [bs2, bs1]; rw [List.length_append, List.length_append]; omega)
      (by dsimp only [bs2, bs1, outFull, encodeMessage]; rw [hraw_c0]; simp only [List.append_assoc]))
    iFrame!
  · have hc_ne : ed.ctr ≠ 0#32 := by simpa using hc
    have henc_c : encodeUint32Field 1#32 ed.ctr = [0x08#8] ++ encodeVarint (ed.ctr.zeroExtend 64) := by
      rw [encodeUint32Field_ne_zero 1#32 ed.ctr hc_ne, encodeKey_1_varint]
    have hraw_c : EpochDirectionPB.encodeRaw ed =
        ([0x08#8] ++ encodeVarint (ed.ctr.zeroExtend 64)) ++
          encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := by
      rw [hraw_def, henc_c]
    have hlen_c : (EpochDirectionPB.encodeRaw ed).length =
        1 + (encodeVarint (ed.ctr.zeroExtend 64)).length +
          (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length := by
      rw [hraw_c]; simp only [List.length_append, List.length_singleton]
    have hvpos_c := encodeVarint_len_pos (ed.ctr.zeroExtend 64)
    have hfit_c : bs2.length + 1 + (encodeVarint (ed.ctr.zeroExtend 64)).length +
        (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length ≤ cap := by
      dsimp only [bs2, bs1]; simp only [List.length_append]; omega
    iDestruct (vecCap_open (bs := bs2) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    msg_push_u8 (rfl : ir.blocks[5]? = some spqrEncEpochDir_ir_5), spqrEncEpochDir_ir_5,
      (rfl : ir.blocks[6]? = some spqrEncEpochDir_ir_6), spqrEncEpochDir_ir_6, bs2, 0x08#8
    msg_call_varint_fit (ed.ctr.zeroExtend 64), (bs2 ++ [0x08#8]), rv2,
      (dsimp only [BitVec.zeroExtend] at *; omega)
    wp_steps; wp_jump
    iApply (hB7 (curBs := (bs2 ++ [0x08#8]) ++ encodeVarint (ed.ctr.zeroExtend 64)) rv2
      (by simp only [List.length_append, List.length_singleton]; omega)
      (by dsimp only [bs2, bs1, outFull, encodeMessage]; rw [hraw_c]; simp only [List.append_assoc]))
    iFrame!

/-- Pre-reserved `prost::encoding::message::encode<EpochDirection, Vec<u8>>` (dynamic tag). -/
public theorem prost_msg_encode_epoch_direction_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ed : EpochDirectionPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncEpochDirectionAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (EpochDirectionPBOwn block msgPtr dq ed)
        (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112) := by
  have hcode := ctx_msg_enc_dir hctx
  have hvarint := ctx_encode_varint hctx
  have hven : ∀ off ∈ (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks).liveCallOffsets,
      pl.veneerAt msgEncEpochDirectionAtom.id off = none := by
    prove_hven hpl.ven_msg_enc_dir, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncEpochDirOffs
  refine lift_msgEncodeDyn1_v2 msgEncEpochDirectionAtom spqrEncEpochDirMachCFG
    spqrEncEpochDirHints spqrEncEpochDirIR deadDirBlocks 48 112 tag msgPtr vecPtr bufPtr
    (EpochDirectionPBOwn block msgPtr dq ed) (encodeMessage EpochDirectionPB.encodeRaw tag ed)
    cap bs hcode hven spqrEncEpochDir_decompiled
    (fun ab x0 hx0 _ _ hfit => ?_)
    (hnoGot := by decide +kernel) (hentry0 := by decide +kernel)
    (hchkShape := by dsimp only [CallSig.c]; decide +kernel)
    (hstrong := by decide +kernel)
  let cfg := CallCfg.ofFn pl (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks) spqrEncEpochDirHints 48 .sysv
  let ir := spqrEncEpochDirIR.markDeadBlocks deadDirBlocks
  let outFull := bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed
  let post : List VDec.IR.Val → SepProp := fun _ =>
    EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull
  iStart as [#hctx [hed hvec]]
  iDestruct (vecCap_facts) with [hvec] as [%hpv hvec]
  rcases hpv with ⟨hvf, hle0⟩
  have ⟨_, hc63, _, hbbd⟩ := hvf
  unfold EpochDirectionPBOwn
  iDestruct hed as ⟨%pad, %hpad, hnext, hprev, hctr, hpadW⟩
  rw [ptsToU32_eq]
  iDestruct (twoVec_open block msgPtr dq ed.next ed.prev)
    with [hnext hprev] as ⟨%cap1, %bufPtr1, %cap2, %bufPtr2, %hedP, htv⟩
  rcases hedP with ⟨hp1, hp2⟩
  have ⟨_, hn_le, hn_63, _, _⟩ := hp1
  have ⟨_, hp_le, hp_63, _, _⟩ := hp2
  have hn_lt63 : ed.next.length < 2 ^ 63 := by omega
  have hp_lt63 : ed.prev.length < 2 ^ 63 := by omega
  have hraw_len_eq : (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed :=
    epochDirectionPBEncodedLen_eq_proto ed
  have hmsg_len := encodeMessage_len EpochDirectionPB.encodeRaw tag ed
  have hraw_lt64 : epochDirectionPBEncodedLen ed < 2 ^ 64 := by omega
  have hB4 := dir_blk4_wp (onExit := onExit) (block := block) (dq := dq) (ab := ab)
    hsym_memcpy hvarint hmemcpy hvf hpad hp1 hp2 hfit
  have hB3_prev : ∀ (acc : Nat),
      ed.prev ≠ [] → acc + bytesFieldEncodedLen ed.prev = epochDirectionPBEncodedLen ed →
      (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeKey tag .lengthDelimited)) ⊢
      wpBlock onExit cfg ir ab post 3
        [.i64 (BitVec.ofNat 64 ed.prev.length), .i64 (BitVec.ofNat 64 acc),
         .i64 vecPtr, .i64 (ed.ctr.zeroExtend 64),
         .i64 (BitVec.ofNat 64 ed.next.length), .i64 msgPtr] post := by
    intro acc hp_ne hacc
    iStart as [#hctx [hdir hvec]]
    step_blk 3, spqrEncEpochDir_ir_3
    rw [sh6_eq, hw_bytes_ir hp_ne hp_lt63]
    wp_branch hov
    · exact False.elim (add_cs_false (by omega) hov)
    rw [hw_bytes_add1_ir hp_ne hp_lt63 (by omega),
      show BitVec.ofNat 64 (bytesFieldEncodedLen ed.prev + acc) =
        BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
      rw [hraw_len_eq, ← hacc, Nat.add_comm]]
    iApply (hB4); iFrame!
  have hB18_prev : ∀ (acc : Nat),
      ed.prev = [] → acc = epochDirectionPBEncodedLen ed →
      (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeKey tag .lengthDelimited)) ⊢
      wpBlock onExit cfg ir ab post 18
        [.i64 (BitVec.ofNat 64 acc), .i64 vecPtr, .i64 (ed.ctr.zeroExtend 64),
         .i64 (BitVec.ofNat 64 ed.next.length), .i64 (BitVec.ofNat 64 ed.prev.length), .i64 msgPtr] post := by
    intro acc hp0 hacc
    iStart as [#hctx [hdir hvec]]
    step_blk 18, spqrEncEpochDir_ir_18
    wp_branch hcc
    · rw [BitVec.zero_add,
        show BitVec.ofNat 64 acc = BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
          rw [hraw_len_eq, hacc]]
      iApply (hB4); iFrame!
    · exact False.elim (add_cc_zero_false hcc)
  have hB17 : ed.next = [] →
      (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeKey tag .lengthDelimited)) ⊢
      wpBlock onExit cfg ir ab post 17
        [.i64 msgPtr, .i64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)),
         .i64 vecPtr, .i64 (ed.ctr.zeroExtend 64), .i64 0#64] post := by
    intro hn0
    iStart as [#hctx [hdir hvec]]
    dsimp only [dirFramePts, twoVecPts]
    iDestruct hdir as [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]]
    step_blk 17, spqrEncEpochDir_ir_17
    rw [BitVec.zero_add, show (0#64 : BitVec 64) = BitVec.ofNat 64 ed.next.length by simp [hn0]]
    wp_branch hp
    · iApply (hB3_prev (u32VarintFieldEncodedLen ed.ctr) (fun h => by simp [h] at hp)
        (by unfold epochDirectionPBEncodedLen; simp [hn0, bytesFieldEncodedLen]))
      dsimp only [dirFramePts, twoVecPts]; iFrame!
    · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hp)
      iApply (hB18_prev (u32VarintFieldEncodedLen ed.ctr) hp0
        (by unfold epochDirectionPBEncodedLen; simp [hn0, hp0, bytesFieldEncodedLen]))
      dsimp only [dirFramePts, twoVecPts]; iFrame!
  have hB2 : ed.next ≠ [] →
      (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeKey tag .lengthDelimited)) ⊢
      wpBlock onExit cfg ir ab post 2
        [.i64 (BitVec.ofNat 64 ed.next.length), .i64 msgPtr,
         .i64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)),
         .i64 vecPtr, .i64 (ed.ctr.zeroExtend 64)] post := by
    intro hn_ne
    iStart as [#hctx [hdir hvec]]
    dsimp only [dirFramePts, twoVecPts]
    iDestruct hdir as [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]]
    step_blk 2, spqrEncEpochDir_ir_2
    rw [sh6_eq, hw_bytes_add1_ir hn_ne hn_lt63 (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega)]
    wp_branch hp
    · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hp)
      iApply (hB18_prev (bytesFieldEncodedLen ed.next + u32VarintFieldEncodedLen ed.ctr) hp0
        (by unfold epochDirectionPBEncodedLen; simp [hp0, bytesFieldEncodedLen, Nat.add_comm]))
      dsimp only [dirFramePts, twoVecPts]; iFrame!
    · iApply (hB3_prev (bytesFieldEncodedLen ed.next + u32VarintFieldEncodedLen ed.ctr)
        (fun h => by simp [h] at hp)
        (by unfold epochDirectionPBEncodedLen; omega))
      dsimp only [dirFramePts, twoVecPts]; iFrame!
  dsimp only [twoVecPts]
  iDestruct htv as [hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]]
  step_blk 0, spqrEncEpochDir_ir_0
  rw [hx0, sh3_eq, tag_wire_eq]
  msg_call_varint_fit (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64), bs, rv,
    (rw [tag_wire_setWidth]; rw [hmsg_len] at hfit; unfold encodeKey at hfit; omega)
  wp_steps; wp_branch hc
  · have hc0 : ed.ctr = 0#32 := by simpa using hc
    step_blk 16, spqrEncEpochDir_ir_16
    have h0 : (0#64 : BitVec 64) = BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) := by
      simp [hc0, u32VarintFieldEncodedLen]
    wp_branch hn
    · rw [h0]; iApply (hB2 (fun h => by simp [h] at hn))
      dsimp only [dirFramePts, twoVecPts, VecBody]; unfold encodeKey; iFrame!
    · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hn)
      rw [h0, show BitVec.ofNat 64 ed.next.length = 0#64 by simp [hn0]]
      iApply (hB17 hn0); dsimp only [dirFramePts, twoVecPts, VecBody]; unfold encodeKey
      rw [show BitVec.ofNat 64 ed.next.length = 0#64 by simp [hn0]]; iFrame!
  · have hc_ne : ed.ctr ≠ 0#32 := by simpa using hc
    step_blk 1, spqrEncEpochDir_ir_1
    rw [sh6_eq, hw_u32_ir hc_ne]; wp_branch hn
    · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hn)
      rw [show BitVec.ofNat 64 ed.next.length = 0#64 by simp [hn0]]
      iApply (hB17 hn0); dsimp only [dirFramePts, twoVecPts, VecBody]; unfold encodeKey
      rw [show BitVec.ofNat 64 ed.next.length = 0#64 by simp [hn0]]; iFrame!
    · iApply (hB2 (fun h => by simp [h] at hn))
      dsimp only [dirFramePts, twoVecPts, VecBody]; unfold encodeKey; iFrame!

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA
