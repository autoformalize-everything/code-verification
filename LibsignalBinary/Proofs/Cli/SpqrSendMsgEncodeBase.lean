/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase

/-!
# SPQR `prost::encoding::message::encode` Specs, Base Helpers, & `ChainParams` (`Cli.SpqrSendMsgEncodeBase`)

Defines pre-reserved `AbiSpec` contracts, delegates pure/spatial helpers to `Spqr.ProtoEncodeMsgABase`,
and proves `msg_enc_chain_params_cap_atom_ok` (`msgEncChainParamsAtom`, `80i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint32Field encodeBytesField encodeMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (
  u32VarintFieldEncodedLen chainParamsPBEncodedLen
  u32VarintFieldEncodedLen_le_six chainParamsPBEncodedLen_eq_proto
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
  ratchetEncodeVarintAtom msgEncChainParamsAtom msgEncAuthenticatorAtom msgEncEpochDirectionAtom
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  uninit_split_at encodeVarint_len_pos bv64_cap_ne_len ratchet_encode_varint_cap_code_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  ubfm_eq_true orr_tag_w_eq hw_u32_field_len_64 bv64_ofNat_add
  encodeKey_1_varint encodeKey_2_varint encodeUint32Field_zero encodeUint32Field_ne_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  MsgBSavedRegs msgBSavedRegs_step msgBSavedRegs_after_call
)

/-! ## 1. `AbiSpec` Contracts (`@[simp]` `FrameX16` & `FrameX30`) -/

/-- Generic `prost::Message::encoded_len(&self @ x0) -> usize @ x0` contract. -/
@[expose] def prostEncodedLenSpec (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr ∧ encLen < 2 ^ 63⌝ ∗ ownPred
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 encLen⌝ ∗ ownPred

#derive_abi_frames prostEncodedLenSpec

/-- Pre-reserved `ChainParams::encode(tag @ w0, maxJump @ w1, maxOooKeys @ w2, vecPtr @ x3)`. -/
@[expose] def prostMsgEncodeChainParamsCapSpec (tag : BitVec 32) (p : ChainParamsPB)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1.truncate 32 = p.maxJump ∧
      rb.x2.truncate 32 = p.maxOooKeys ∧ rb.x3 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap⌝ ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p)

#derive_abi_frames prostMsgEncodeChainParamsCapSpec

/-- Generic pre-reserved `message::encode` with hardcoded field tag (`x0 = msgPtr, x1 = vecPtr`). -/
@[expose] def prostMsgEncodeFixedTagCapSpec (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat)
    (bs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧ bs.length + outBytes.length ≤ cap⌝ ∗
    ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes)

#derive_abi_frames prostMsgEncodeFixedTagCapSpec

/-- Generic pre-reserved `message::encode` with dynamic field tag (`w0 = tag, x1 = msgPtr, x2 = vecPtr`). -/
@[expose] def prostMsgEncodeDynTagCapSpec (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat)
    (bs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = msgPtr ∧ rb.x2 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBytes.length ≤ cap⌝ ∗
    ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes)

#derive_abi_frames prostMsgEncodeDynTagCapSpec

/-! ## 2. Pure/Spatial Helpers (Delegated to `Spqr.ProtoEncodeMsgABase`) & Context Extractors -/

theorem countLeadingZeros64_bitvec_eq_clz (bv : BitVec 64) :
    BitVec.ofNat 64 (Arm64.countLeadingZeros bv) = bv.clz :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.countLeadingZeros64_bitvec_eq_clz bv

theorem encodeBytesField_nil (tag : BitVec 32) : encodeBytesField tag [] = [] := rfl

abbrev VecCapFacts (vecPtr bufPtr : BitVec 64) (cap : Nat) : Prop :=
  vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64

theorem reaches_extract_vecCapFacts {onExit : ProcessOutcome → Prop}
    {pc vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    {A B C : SepProp} {post : BitVec 64 → SepProp}
    (hk : VecCapFacts vecPtr bufPtr cap →
      Reaches onExit pc (A ∗ B ∗ C ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) post :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.reaches_extract_vecCapFacts hk

theorem spqrByteVecCapOwn_drop_pure {vecPtr bufPtr : BitVec 64} (cap : Nat)
    (bs : List (BitVec 8)) (hpos : 0 < cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.spqrByteVecCapOwn_drop_pure cap bs hpos

theorem spqrByteVecCapOwn_close_byte {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + 1#64) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.spqrByteVecCapOwn_close_byte curBs b hvf hle

theorem spqrByteVecCapOwn_close_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + fbs.length ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length))
        (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ fbs) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle

theorem ctx_encode_varint {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_msg_enc_cp {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncChainParamsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_msg_enc_auth {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncAuthenticatorAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_msg_enc_dir {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncEpochDirectionAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

/-! ## 3. `ChainParams::encode` Pre-Reserved (`msg_enc_chain_params_cap_atom_ok`) -/

private theorem mov_w_eq (v : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v)) =
      v.zeroExtend 64 := by congr 1; ext i hi; simp

private theorem orr_w_one_eq (v : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v ||| 4294967297#64)) =
      v.zeroExtend 64 ||| 1#64 := by
  ext i hi; by_cases h32 : i < 32
  · simp [BitVec.getElem_or, BitVec.getElem_setWidth, h32, BitVec.getLsbD_eq_getElem]
  · simp [BitVec.getElem_or, BitVec.getElem_setWidth]

private abbrev CpStackFrame (rb : MachineRegs) : SepProp :=
  StackBelow (rb.sp - 48#64) 48 ∗
  ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x21) ∗
  ptsToUninit (rb.sp - 48#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private abbrev CpPost (vecPtr bufPtr : BitVec 64) (cap : Nat) (outFull : List (BitVec 8))
    (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp 96 ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull

section ChainParamsStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (vecPtr bufPtr : BitVec 64) (cap : Nat) (outFull : List (BitVec 8)) (rb : MachineRegs)
  (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat) (hvf : VecCapFacts vecPtr bufPtr cap)
  (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
include hsp hsp_bound hvf hpl hctx

private theorem cp_at_80 (maxOooKeys : BitVec 32) (curBs : List (BitVec 8)) {rCur : MachineRegs}
    (hooo_ne : maxOooKeys ≠ 0#32)
    (hfit_ooo : curBs.length + (encodeUint32Field 2#32 maxOooKeys).length ≤ cap)
    (hout : curBs ++ encodeUint32Field 2#32 maxOooKeys = outFull)
    (hs : MsgBSavedRegs rb rCur) (hx19 : rCur.x19 = vecPtr) (hx20 : rCur.x20 = maxOooKeys.zeroExtend 64) :
    Reaches onExit (pl.atomAddr msgEncChainParamsAtom.id + 0x80#64)
      (ctx ∗ regsOwn rCur ∗ (CpStackFrame rb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs))
      (CpPost vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_cp hctx; have hvarint := ctx_encode_varint hctx
  have hvb8 := hpl.no_veneers msgEncChainParamsAtom.id 0xb8
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have henc_ooo : encodeUint32Field 2#32 maxOooKeys = [0x10#8] ++ encodeVarint (maxOooKeys.zeroExtend 64) := by
    rw [encodeUint32Field_ne_zero 2#32 maxOooKeys hooo_ne, encodeKey_2_varint]
  have hvpos := encodeVarint_len_pos (maxOooKeys.zeroExtend 64)
  have hlen2 : curBs.length + 1 + (encodeVarint (maxOooKeys.zeroExtend 64)).length ≤ cap := by
    rw [henc_ooo, List.length_append, List.length_singleton] at hfit_ooo; omega
  have hsp_cur := hs.1; have hcs := hs.2
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x19 := vecPtr, x20 := maxOooKeys.zeroExtend 64, sp := rb.sp - 48#64 } by
    cases rCur; dsimp at hx19 hx20 hsp_cur; subst hx19 hx20 hsp_cur; rfl]
  sep_rw [spqrByteVecCapOwn_drop_pure cap curBs (by omega)]
  dsimp only [CpStackFrame, CpPost]; sym_steps; sym_branch hcap_eq
  · exfalso; exact bv64_cap_ne_len (by omega) hc63 hcap_eq
  · rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
    sym_steps to 0xb8; sym_stack_free
    sep_rw [spqrByteVecCapOwn_close_byte curBs 0x10#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)]
    rw [show outFull = (curBs ++ [0x10#8]) ++ encodeVarint (maxOooKeys.zeroExtend 64) by
      rw [List.append_assoc, ← henc_ooo, hout]]
    sym_call (ratchet_encode_varint_cap_code_ok (maxOooKeys.zeroExtend 64) vecPtr bufPtr cap
      (curBs ++ [0x10#8]) hvarint)

private theorem cp_at_7c (p : ChainParamsPB) (curBs : List (BitVec 8)) {rCur : MachineRegs}
    (hj0 : p.maxJump = 0#32)
    (hfit_raw : curBs.length + (ChainParamsPB.encodeRaw p).length ≤ cap)
    (hout : curBs ++ ChainParamsPB.encodeRaw p = outFull)
    (hs : MsgBSavedRegs rb rCur) (hx19 : rCur.x19 = vecPtr)
    (hx20 : rCur.x20 = p.maxOooKeys.zeroExtend 64) (hx21 : rCur.x21 = p.maxJump.zeroExtend 64) :
    Reaches onExit (pl.atomAddr msgEncChainParamsAtom.id + 0x7c#64)
      (ctx ∗ regsOwn rCur ∗ (CpStackFrame rb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs))
      (CpPost vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_cp hctx; have hsp_cur := hs.1; have hcs := hs.2
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x19 := vecPtr, x20 := p.maxOooKeys.zeroExtend 64, x21 := p.maxJump.zeroExtend 64,
      sp := rb.sp - 48#64 } by
    cases rCur; dsimp at hx19 hx20 hx21 hsp_cur; subst hx19 hx20 hx21 hsp_cur; rfl]
  have hraw_j0 : ChainParamsPB.encodeRaw p = encodeUint32Field 2#32 p.maxOooKeys := by
    unfold ChainParamsPB.encodeRaw; simp [hj0, encodeUint32Field_zero]
  sym_branch hbr_ooo
  · have hooo0 : p.maxOooKeys = 0#32 := beq_iff_eq.mp (by simpa using hbr_ooo)
    rw [hraw_j0, hooo0, encodeUint32Field_zero, List.append_nil] at hout
    subst hout; dsimp only [CpStackFrame, CpPost]; sym_steps; sym_stack_free; sym_ret
  · have hooo_ne : p.maxOooKeys ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_ooo)
    exact reaches_perm_from_2nd
      (cp_at_80 vecPtr bufPtr cap outFull rb hsp hsp_bound hvf hpl hctx p.maxOooKeys curBs
        hooo_ne (by rw [← hraw_j0]; exact hfit_raw) (by rw [← hraw_j0]; exact hout)
        (msgBSavedRegs_step hs) rfl rfl) (by dsimp only [CpStackFrame]; sep_perm)

private theorem cp_at_d4 (p : ChainParamsPB) (curBs : List (BitVec 8)) {rCur : MachineRegs}
    (hj_ne : p.maxJump ≠ 0#32)
    (hfit_raw : curBs.length + (ChainParamsPB.encodeRaw p).length ≤ cap)
    (hout : curBs ++ ChainParamsPB.encodeRaw p = outFull)
    (hs : MsgBSavedRegs rb rCur) (hx19 : rCur.x19 = vecPtr)
    (hx20 : rCur.x20 = p.maxOooKeys.zeroExtend 64) (hx21 : rCur.x21 = p.maxJump.zeroExtend 64) :
    Reaches onExit (pl.atomAddr msgEncChainParamsAtom.id + 0xd4#64)
      (ctx ∗ regsOwn rCur ∗ (CpStackFrame rb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs))
      (CpPost vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_cp hctx; have hvarint := ctx_encode_varint hctx
  have hv100 := hpl.no_veneers msgEncChainParamsAtom.id 0x100; have hsp_cur := hs.1
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x19 := vecPtr, x20 := p.maxOooKeys.zeroExtend 64, x21 := p.maxJump.zeroExtend 64,
      sp := rb.sp - 48#64 } by
    cases rCur; dsimp at hx19 hx20 hx21 hsp_cur; subst hx19 hx20 hx21 hsp_cur; rfl]
  have henc_j : encodeUint32Field 1#32 p.maxJump = [0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64) := by
    rw [encodeUint32Field_ne_zero 1#32 p.maxJump hj_ne, encodeKey_1_varint]
  have hraw_eq : ChainParamsPB.encodeRaw p =
      ([0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64)) ++ encodeUint32Field 2#32 p.maxOooKeys := by
    unfold ChainParamsPB.encodeRaw; rw [henc_j]
  have hvpos := encodeVarint_len_pos (p.maxJump.zeroExtend 64)
  have hfit_j : curBs.length + 1 + (encodeVarint (p.maxJump.zeroExtend 64)).length +
      (encodeUint32Field 2#32 p.maxOooKeys).length ≤ cap := by
    rw [hraw_eq, List.length_append, List.length_append, List.length_singleton] at hfit_raw; omega
  sep_rw [spqrByteVecCapOwn_drop_pure cap curBs (by omega)]
  dsimp only [CpStackFrame, CpPost]; sym_steps; sym_branch hcap_eq
  · exfalso; exact bv64_cap_ne_len (by omega) hc63 hcap_eq
  · rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]; sym_steps
    sep_rw [spqrByteVecCapOwn_close_byte curBs 0x08#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)]
    sym_call (ratchet_encode_varint_cap_code_ok (p.maxJump.zeroExtend 64) vecPtr bufPtr cap
      (curBs ++ [0x08#8]) hvarint)
    have hs_j := msgBSavedRegs_after_call hs hcs
    let bsAfterJ := (curBs ++ [0x08#8]) ++ encodeVarint (p.maxJump.zeroExtend 64)
    have hout_after : bsAfterJ ++ encodeUint32Field 2#32 p.maxOooKeys = outFull := by
      dsimp only [bsAfterJ]; rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x08#8], ← hraw_eq, hout]
    sym_branch hbr_ooo
    · have hooo_ne : p.maxOooKeys ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_ooo)
      exact reaches_perm_from_2nd
        (cp_at_80 vecPtr bufPtr cap outFull rb hsp hsp_bound ⟨hv24, hc63, hbne, hbbd⟩ hpl hctx
          p.maxOooKeys bsAfterJ hooo_ne
          (by dsimp only [bsAfterJ]; simp only [List.length_append, List.length_singleton]; omega)
          hout_after (msgBSavedRegs_step hs_j) rfl rfl)
        (by dsimp only [CpStackFrame, bsAfterJ]; sep_perm)
    · have hooo0 : p.maxOooKeys = 0#32 := beq_iff_eq.mp (by simpa using hbr_ooo)
      rw [show (curBs ++ [0x08#8]) ++ encodeVarint (p.maxJump.zeroExtend 64) = outFull by
        rw [hooo0, encodeUint32Field_zero, List.append_nil] at hout_after; exact hout_after]
      sym_steps; sym_stack_free; have _ := hs_j.2; sym_ret
end ChainParamsStages

set_option hygiene false in
local macro "cp_emit_len_go" targetFn:ident "," argProof:term : tactic =>
  `(tactic| (
    sym_call (ratchet_encode_varint_cap_code_ok
      (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) vecPtr bufPtr cap bs1 hvarint)
    have hs2 := msgBSavedRegs_after_call hs1 hcs
    sym_branch
    exact reaches_perm_from_2nd
      ($targetFn vecPtr bufPtr cap outFull rb hsp hsp_bound hvf hpl hctx p bs2 $argProof
        hfit_raw hout2 (msgBSavedRegs_step hs2) rfl rfl rfl)
      (by dsimp only [CpStackFrame, bs2, bs1]; sep_perm)))

/-- Pre-reserved `prost::encoding::message::encode<ChainParams, Vec<u8>>` (`msgEncChainParamsAtom`, `80i`). -/
theorem msg_enc_chain_params_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncChainParamsAtom.id) ctx
      (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) := by
  have hcode := ctx_msg_enc_cp hctx; have hvarint := ctx_encode_varint hctx
  have hv28 := hpl.no_veneers msgEncChainParamsAtom.id 0x28
  have hv74 := hpl.no_veneers msgEncChainParamsAtom.id 0x74
  have hvcc := hpl.no_veneers msgEncChainParamsAtom.id 0xcc
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostMsgEncodeChainParamsCapSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hx3, _, _, hfit⟩ => ?_
  refine reaches_extract_vecCapFacts fun ⟨hv24, hc63, hbne, hbbd⟩ => ?_
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  have hmsg_eq : encodeMessage ChainParamsPB.encodeRaw tag p =
      encodeKey tag .lengthDelimited ++
        encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
        ChainParamsPB.encodeRaw p := rfl
  have hmsg_len : (encodeMessage ChainParamsPB.encodeRaw tag p).length =
      (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)).length +
        (ChainParamsPB.encodeRaw p).length := by rw [hmsg_eq, List.length_append, List.length_append]
  have hraw_len_eq : (ChainParamsPB.encodeRaw p).length = chainParamsPBEncodedLen p :=
    chainParamsPBEncodedLen_eq_proto p
  have hul_j := u32VarintFieldEncodedLen_le_six p.maxJump
  have hul_o := u32VarintFieldEncodedLen_le_six p.maxOooKeys
  sym_stack_alloc 48; sym_steps; rw [hx0, hx1, hx2, hx3]
  conv => arg 3; arg 2; arg 1; simp only [orr_tag_w_eq, mov_w_eq]
  simp only [BitVec.add_assoc]; rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
  have hs0 : MsgBSavedRegs rb { rb with
      x0 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
      x1 := vecPtr, x3 := vecPtr, x8 := 2#64, x19 := vecPtr,
      x20 := p.maxOooKeys.zeroExtend 64, x21 := p.maxJump.zeroExtend 64,
      x29 := rb.sp - 48#64, sp := rb.sp - 48#64 } := ⟨rfl, {}⟩
  have _ : bs.length + (encodeKey tag .lengthDelimited).length ≤ cap := by rw [hmsg_len] at hfit; omega
  sym_call (ratchet_encode_varint_cap_code_ok
    (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) vecPtr bufPtr cap bs hvarint)
  have hs1 := msgBSavedRegs_after_call hs0 hcs
  let bs1 := bs ++ encodeKey tag .lengthDelimited
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)
  let outFull := bs ++ encodeMessage ChainParamsPB.encodeRaw tag p
  have hout2 : bs2 ++ ChainParamsPB.encodeRaw p = outFull := by
    dsimp only [bs2, bs1, outFull]; rw [hmsg_eq, List.append_assoc, List.append_assoc, List.append_assoc]
  have _ : bs1.length + (encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)).length ≤ cap := by
    dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega
  have hfit_raw : bs2.length + (ChainParamsPB.encodeRaw p).length ≤ cap := by
    dsimp only [bs2, bs1]; rw [List.length_append, List.length_append]; rw [hmsg_len] at hfit; omega
  sym_branch hbr_j
  · have hj0 : p.maxJump = 0#32 := beq_iff_eq.mp (by simpa using hbr_j)
    sym_steps; sym_branch hbr_o
    · have ho_ne : p.maxOooKeys ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_o)
      sym_steps
      have hx0_eq : BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxOooKeys) =
          BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [hj0, u32VarintFieldEncodedLen]
      conv => arg 3; arg 2; arg 1; simp only [orr_w_one_eq, countLeadingZeros64_bitvec_eq_clz,
        ubfm_eq_true, ↓reduceIte, BitVec.add_zero, hw_u32_field_len_64 ho_ne, hx0_eq]
      cp_emit_len_go cp_at_7c, hj0
    · have ho0 : p.maxOooKeys = 0#32 := beq_iff_eq.mp (by simpa using hbr_o)
      sym_steps
      have hraw0 : (ChainParamsPB.encodeRaw p).length = 0 := by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [hj0, ho0, u32VarintFieldEncodedLen]
      conv => arg 3; arg 2; arg 1; simp only [BitVec.zero_add, ← hraw0]
      cp_emit_len_go cp_at_7c, hj0
  · have hj_ne : p.maxJump ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_j)
    sym_steps; sym_branch hbr_o
    · have ho0 : p.maxOooKeys = 0#32 := beq_iff_eq.mp (by simpa using hbr_o)
      sym_steps
      have hx0_eq : BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump) =
          BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [ho0, u32VarintFieldEncodedLen]
      conv => arg 3; arg 2; arg 1; simp only [orr_w_one_eq, countLeadingZeros64_bitvec_eq_clz,
        ubfm_eq_true, ↓reduceIte, BitVec.zero_add, hw_u32_field_len_64 hj_ne, hx0_eq]
      cp_emit_len_go cp_at_d4, hj_ne
    · have ho_ne : p.maxOooKeys ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_o)
      sym_steps
      have hx0_eq : BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxOooKeys) +
          BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump) =
          BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
        rw [bv64_ofNat_add (by omega), hraw_len_eq]; unfold chainParamsPBEncodedLen; rw [Nat.add_comm]
      conv => arg 3; arg 2; arg 1; simp only [orr_w_one_eq, countLeadingZeros64_bitvec_eq_clz,
        ubfm_eq_true, ↓reduceIte, hw_u32_field_len_64 ho_ne, hw_u32_field_len_64 hj_ne, hx0_eq]
      cp_emit_len_go cp_at_d4, hj_ne

end LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
