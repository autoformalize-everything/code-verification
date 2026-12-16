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
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase

/-!
# SPQR `unchunked::{EkSentCt1Received, Ct1Sent}::encode` & Umbrella Exports (`Cli.SpqrSendMsgEncode`)

Provides shared 64-byte stack-frame, `Option<Authenticator>` / `bytes` field combinators, `0-sorry`
pre-reserved `AbiCallOk` contracts for `msgEncEkSentCt1ReceivedAtom` (`150i`) and `msgEncCt1SentAtom`
(`197i`), and umbrella re-exports in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeKey encodeUint64Field
  encodeBytesField encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  encLenEkSentCt1ReceivedAtom msgEncEkSentCt1ReceivedAtom encLenCt1SentAtom msgEncCt1SentAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn
  reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentPBOwn SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (bv64_ofNat_add_one bv64_cap_ne_len
  encodeVarint_len_pos uninit_split_at ptsTo_append_at ratchet_encode_varint_cap_code_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (ctx_memcpy_uninit_ok bv64_ofNat_eq_zero_iff
  bv64_ofNat_ne_zero_iff bv64_sub_lt_iff bv64_add_ofNat reaches_perm_after_2 unpack_vec_elem
  vecElemTail_pos pack_vec_elem pack_byteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostEncodedLenSpec
  prostMsgEncodeFixedTagCapSpec encodeBytesField_nil ctx_encode_varint)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (reaches_cap_bounds store_byte_cap_close)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (encodeKey_pos encodeMessage_len_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase (encodeUint64Field_zero
  encodeUint64Field_nonzero encodeBytesField_pos reaches_perm_after_1 MsgCSavedRegs
  msgCSavedRegs_step msgCSavedRegs_after_call)

export LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec
  ratchet_encode_varint_cap_code_ok ratchet_encode_varint_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (prostBytesEncodeRepeatedCapSpec
  ratchet_bytes_encode_repeated_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostEncodedLenSpec
  prostMsgEncodeChainParamsCapSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  msg_enc_chain_params_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok
  msg_enc_epoch_direction_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (msg_enc_poly_decoder_cap_atom_ok
  msg_enc_proto_poly_decoder_cap_atom_ok msg_enc_poly_encoder_cap_atom_ok
  msg_enc_proto_poly_encoder_cap_atom_ok)

/-! ## 1. Shared 64-Byte Frame, Ownership Helpers, & Unchunked Step Macros -/

private theorem ctx_code_msg_uc_ek_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncEkSentCt1ReceivedAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem ctx_code_msg_uc_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncCt1SentAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

@[expose] def MsgCStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 64#64) subStack ∗
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 64#64 + 16#64) .full rb.x23 ∗
  ptsToUninit (rb.sp - 64#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem memcpy_cap_bounds {midLen vLen cap : Nat} {bufPtr srcPtr : BitVec 64}
    (hvPos : 1 ≤ vLen) (hfit : midLen + vLen ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64) (hsrcBd : srcPtr.toNat + vLen ≤ 2 ^ 64) :
    vLen = (BitVec.ofNat 64 vLen).toNat ∧
    (bufPtr + BitVec.ofNat 64 midLen).toNat + (BitVec.ofNat 64 vLen).toNat ≤ 2 ^ 64 ∧
    srcPtr.toNat + (BitVec.ofNat 64 vLen).toNat ≤ 2 ^ 64 := by
  have hv64 : vLen < 2 ^ 64 := by omega
  have hm64 : midLen < 2 ^ 64 := by omega
  have hadd : (bufPtr + BitVec.ofNat 64 midLen).toNat = bufPtr.toNat + midLen := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midLen < 2 ^ 64)]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
  · rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega

private theorem opt_auth_none_close (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (tail : List (BitVec 8)) (ha48 : p.toNat + 48 ≤ 2 ^ 64) (htail40 : tail.length = 40) :
    (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) ⊢
      OptProtoAuthenticatorOwn block p dq none := by
  unfold OptProtoAuthenticatorOwn
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left ⟨ha48, htail40⟩ (by sep_perm)

private theorem opt_auth_some_pack (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (a : ProtoAuthenticator) (ha48 : p.toNat + 48 ≤ 2 ^ 64) :
    (SpqrByteVecOwn block p dq a.rootKey ∗ SpqrByteVecOwn block (p + 24#64) dq a.macKey) ⊢
      ProtoAuthenticatorOwn block p dq a :=
  pure_sepConj_intro_left ha48 (by sep_perm)

private theorem uc_bytes_append_cap_close (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (midBs vBs : List (BitVec 8))
    (hpos : 1 ≤ cap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hfit : midBs.length + vBs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 vBs.length) ∗
      ptsTo bufPtr .full midBs ∗
      ptsTo (bufPtr + BitVec.ofNat 64 midBs.length) .full vBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (midBs.length + vBs.length)) (cap - (midBs.length + vBs.length))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap (midBs ++ vBs) := by
  have hpts := ptsTo_append_at bufPtr midBs vBs (by omega)
  have hml : (midBs ++ vBs).length = midBs.length + vBs.length := List.length_append ..
  refine Entails.trans ?_ (pack_byteVecCapOwn vecPtr bufPtr cap (midBs ++ vBs)
    hpos hvec24 (by rw [hml]; exact hfit) hcap63 hbufNe hbufBd)
  rw [bv64_add_ofNat, ← hml, ← hpts]; sep_perm

set_option hygiene false in
local macro "step_uc_bytes_nonzero_prefix" tag:term "," tagByte:term "," vField:term ","
    curBs:ident "," hcurLe:ident "," hsCur:ident "," srcPtr:ident "," srcCap:ident ","
    midId:ident "," hsMId:ident : tactic =>
  `(tactic| (
    have hv_pos : 1 ≤ ($vField).length :=
      (bv64_ofNat_ne_zero_iff (by omega : ($vField).length < 2 ^ 64)).mp (by simpa using hcbz_v)
    have hfield_eq : encodeBytesField $tag ($vField) =
        [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($vField).length) ++ ($vField) := by
      rw [encodeBytesField_pos hv_pos]; rfl
    have hvar_pos := encodeVarint_len_pos (BitVec.ofNat 64 ($vField).length)
    have hcur_lt : ($curBs).length < cap := by
      rw [hfield_eq] at $hcurLe:ident; simp [List.length_append] at $hcurLe:ident; omega
    sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte]
    sym_steps; sym_branch hbeq_v
    · exfalso; exact bv64_cap_ne_len hcur_lt hcap63 hbeq_v
    rw [uninit_split_at bufPtr ($curBs).length 1 cap (by omega) hbufBd]
    sym_steps; rw [bv64_ofNat_add_one (by omega : ($curBs).length + 1 < 2 ^ 64)]
    sep_rw [store_byte_cap_close vecPtr bufPtr cap $curBs $tagByte hvec24 (by omega) hcap63 hbufNe hbufBd]
    have hcall_v := ratchet_encode_varint_cap_code_ok (onExit := onExit)
      (BitVec.ofNat 64 ($vField).length) vecPtr bufPtr cap ($curBs ++ [$tagByte]) hvarint
    have hfit_v : ($curBs).length + 1 + (encodeVarint (BitVec.ofNat 64 ($vField).length)).length ≤ cap := by
      rw [hfield_eq] at $hcurLe:ident; simp at $hcurLe:ident; omega
    sym_call hcall_v
    have hs_v := msgCSavedRegs_after_call $hsCur ‹CalleeSavedPreserved _ _›
    generalize hmid_def : ($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($vField).length) = $midId
    have hmid_fit : ($midId).length + ($vField).length ≤ cap := by
      rw [← hmid_def]; rw [hfield_eq] at $hcurLe:ident; simp at $hcurLe:ident ⊢; omega
    sym_open_inv SpqrByteVecCapOwn as ⟨_, hmid_le, _, _, _⟩; simp only [hc0, ↓reduceIte]
    sym_steps; sym_branch hhi_v
    · exfalso
      have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : ($vField).length < 2 ^ 63)).mp
        (by simpa using hhi_v)
      omega
    rw [vecElemTail_pos block $srcPtr dq $srcCap ($vField) (by omega)]
    rw [uninit_split_at bufPtr ($midId).length ($vField).length cap hmid_fit hbufBd]
    sym_steps
    have hm_v := ctx_memcpy_uninit_ok (onExit := onExit) dq ($vField) hpl hctx
    have hpure_mv := memcpy_cap_bounds hv_pos hmid_fit hcap63 hbufBd (by omega : ($srcPtr).toNat + ($vField).length ≤ 2 ^ 64)
    sym_call hm_v
    have $hsMId := msgCSavedRegs_after_call hs_v ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨_⟩))

set_option hygiene false in
local macro "step_uc_bytes_tail_off" fieldAddr:term "," off8:term "," off16:term ","
    tag:term "," tagByte:term "," vField:term "," curBs:ident "," hcurLe:ident ","
    houtEq:ident "," rCur:ident "," hsCur:ident "," hx19:ident "," hx20:ident ","
    closeThm:term "," finalMsg:term : tactic =>
  `(tactic| (
    dsimp only [MsgCStackFrame]; have hsp_c := ($hsCur).1
    conv => arg 3; arg 2; arg 1; rw [show $rCur = { $rCur with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
      cases $rCur:term; dsimp at $hx19 $hx20 hsp_c; subst $hx19 $hx20 hsp_c; rfl]
    rw [unpack_vec_elem block $fieldAddr dq $vField]
    sym_open_inv as ⟨fCap, fPtr, hf24, hf_le, hf63, hfNe, hfBd⟩
    have h_o8 : ($fieldAddr) + 8#64 = $off8 := by rw [BitVec.add_assoc]; rfl
    have h_o16 : ($fieldAddr) + 16#64 = $off16 := by rw [BitVec.add_assoc]; rfl
    rw [h_o8, h_o16]; sym_steps; sym_branch hcbz_v
    · have hfnil : $vField = [] := List.eq_nil_of_length_eq_zero
        ((bv64_ofNat_eq_zero_iff (by omega : ($vField).length < 2 ^ 64)).mp (by simpa using hcbz_v))
      sym_steps; have hcs_fields := ($hsCur).2; cases hcs_fields; sym_stack_free; sym_ret
      refine Entails.trans ?_ (AtomSep.bupd_intro _); rw [← h_o8, ← h_o16]
      sep_rw [pack_vec_elem block $fieldAddr fPtr dq fCap $vField hf24 hf_le hf63 hfNe hfBd]
      have hclose_tail := $closeThm; sep_rw [hclose_tail]
      rw [show $curBs = $finalMsg by simpa [hfnil, encodeBytesField_nil] using $houtEq]
      dsimp only [UnchunkedEkSentCt1ReceivedPBOwn, UnchunkedCt1SentPBOwn]; sep_frame
    · step_uc_bytes_nonzero_prefix $tag, $tagByte, $vField, $curBs, $hcurLe, $hsCur, fPtr, fCap, midF, hs_mf
      sym_steps; have hcs_fields := hs_mf.2; cases hcs_fields; sym_stack_free; sym_ret
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      sep_rw [uc_bytes_append_cap_close vecPtr bufPtr cap midF $vField hpos_cap hvec24 hmid_fit hcap63 hbufNe hbufBd]
      rw [show midF ++ $vField = $finalMsg by
        have : midF ++ $vField = $curBs ++ encodeBytesField $tag $vField := by simp [← hmid_def, hfield_eq, List.append_assoc]
        exact this.trans $houtEq, ← h_o8, ← h_o16]
      sep_rw [Entails.of_eq (vecElemTail_pos block fPtr dq fCap $vField (by omega)).symm]
      sep_rw [pack_vec_elem block $fieldAddr fPtr dq fCap $vField hf24 hf_le hf63 hfNe hfBd]
      have hclose_tail := $closeThm; sep_rw [hclose_tail]
      dsimp only [UnchunkedEkSentCt1ReceivedPBOwn, UnchunkedCt1SentPBOwn]; sep_frame))

set_option hygiene false in
local macro "step_uc_bytes_mid_off" fieldAddr:term "," off8:term "," off16:term ","
    tag:term "," tagByte:term "," vField:term "," curBs:ident "," nextBs:ident "," hcurLe:ident ","
    rCur:ident "," hsCur:ident "," hx19:ident "," hx20:ident ","
    nextPc:num "," hnext:ident : tactic =>
  `(tactic| (
    dsimp only [MsgCStackFrame]; have hsp_c := ($hsCur).1
    conv => arg 3; arg 2; arg 1; rw [show $rCur = { $rCur with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
      cases $rCur:term; dsimp at $hx19 $hx20 hsp_c; subst $hx19 $hx20 hsp_c; rfl]
    rw [unpack_vec_elem block $fieldAddr dq $vField]
    sym_open_inv as ⟨fCap, fPtr, hf24, hf_le, hf63, hfNe, hfBd⟩
    have h_o8 : ($fieldAddr) + 8#64 = $off8 := by (try rw [BitVec.add_assoc]); rfl
    have h_o16 : ($fieldAddr) + 16#64 = $off16 := by (try rw [BitVec.add_assoc]); rfl
    rw [h_o8, h_o16]; sym_steps; sym_branch hcbz_v
    · have hfnil : $vField = [] := List.eq_nil_of_length_eq_zero
        ((bv64_ofNat_eq_zero_iff (by omega : ($vField).length < 2 ^ 64)).mp (by simpa using hcbz_v))
      rw [← h_o8, ← h_o16]
      sep_rw [pack_vec_elem block $fieldAddr fPtr dq fCap $vField hf24 hf_le hf63 hfNe hfBd]
      exact reaches_perm_after_1 ($hnext (msgCSavedRegs_step $hsCur) rfl rfl)
        (by rw [show $curBs = $nextBs by simp [$nextBs:ident, hfnil, encodeBytesField_nil]]; dsimp only [MsgCStackFrame]; sep_perm)
    · step_uc_bytes_nonzero_prefix $tag, $tagByte, $vField, $curBs, $hcurLe, $hsCur, fPtr, fCap, midF, hs_mf
      sym_steps to $nextPc
      sep_rw [uc_bytes_append_cap_close vecPtr bufPtr cap midF $vField hpos_cap hvec24 hmid_fit hcap63 hbufNe hbufBd]
      rw [show midF ++ $vField = $nextBs by simp [$nextBs:ident, ← hmid_def, hfield_eq, List.append_assoc], ← h_o8, ← h_o16]
      sep_rw [Entails.of_eq (vecElemTail_pos block fPtr dq fCap $vField (by omega)).symm]
      sep_rw [pack_vec_elem block $fieldAddr fPtr dq fCap $vField hf24 hf_le hf63 hfNe hfBd]
      exact reaches_perm_after_2 ($hnext (msgCSavedRegs_step hs_mf) rfl rfl)
        (by dsimp only [MsgCStackFrame]; sep_perm)))

set_option hygiene false in
local macro "step_uc_prefix_hdr_epoch" encRaw:term "," encLenFn:term "," ownPred:term : tactic =>
  `(tactic| (
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostMsgEncodeFixedTagCapSpec]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧
          bs.length + (encodeMessage $encRaw 1#32 u).length ≤ cap⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 176 ∗ $ownPred block msgPtr dq u ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
      (Reaches.pure_left fun ⟨hx0, hx1, hfit⟩ => ?_)
    have hmsg_len := encodeMessage_len_eq $encRaw 1#32 u
    have hraw_len_eq : ($encRaw u).length = $encLenFn u := rfl
    rw [hraw_len_eq] at hmsg_len
    have hkey1 : encodeKey 1#32 .lengthDelimited = [10#8] := by decide
    have hkpos := encodeKey_pos 1#32 .lengthDelimited
    have hpos_cap : 1 ≤ cap := by omega
    have hc0 : cap ≠ 0 := by omega
    conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x0 := msgPtr, x1 := vecPtr } by
      cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl]
    refine reaches_cap_bounds hpos_cap (by sep_frame; exact Entails.rfl)
      fun hvec24 _ hcap63 hbufNe hbufBd => ?_
    sym_stack_alloc 64; sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
    simp only [hc0, ↓reduceIte]; sym_steps; sym_branch hbeq0
    · exfalso; exact bv64_cap_ne_len (by omega : bs.length < cap) hcap63 hbeq0
    rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbufBd]
    sym_steps; rw [bv64_ofNat_add_one (by omega : bs.length + 1 < 2 ^ 64)]
    sep_rw [store_byte_cap_close vecPtr bufPtr cap bs 10#8 hvec24 (by omega) hcap63 hbufNe hbufBd]
    have hs0 : MsgCSavedRegs rb { rb with
        x0 := msgPtr, x1 := BitVec.ofNat 64 bs.length, x8 := bufPtr,
        x9 := BitVec.zeroExtend 64 (BitVec.truncate 32 10#64), x10 := BitVec.ofNat 64 (bs.length + 1),
        x19 := vecPtr, x20 := msgPtr, x29 := rb.sp - 64#64, sp := rb.sp - 64#64,
        pstate := AtomSep.subPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 bs.length) } := ⟨rfl, {}⟩
    have hpure_len : msgPtr = msgPtr ∧ $encLenFn u < 2 ^ 63 := ⟨rfl, by omega⟩
    sym_call henc_len112; have hs_len := msgCSavedRegs_after_call hs0 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hx0_len⟩; sym_steps
    have hcall_l := ratchet_encode_varint_cap_code_ok (onExit := onExit)
      (BitVec.ofNat 64 ($encLenFn u)) vecPtr bufPtr cap (bs ++ [10#8]) hvarint
    have hfit_l : bs.length + 1 + (encodeVarint (BitVec.ofNat 64 ($encLenFn u))).length ≤ cap := by
      rw [hkey1] at hmsg_len; simp at hmsg_len; omega
    have hpure_l := And.intro hx0_len (And.intro (rfl : vecPtr = vecPtr) hfit_l)
    sym_call hcall_l; have hs_l := msgCSavedRegs_after_call hs_len ‹CalleeSavedPreserved _ _›
    generalize hbs0_def : (bs ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 ($encLenFn u)) = bs0))

set_option hygiene false in
local macro "step_uc_epoch_branch" hnext:ident : tactic =>
  `(tactic| (
    sym_steps; sym_branch hcbz1
    · have hz : u.epoch = 0#64 := by simpa using hcbz1
      exact reaches_perm_from_2nd ($hnext (msgCSavedRegs_step hs_l) rfl rfl)
        (by rw [show bs0 = bs1 by simp [bs1, hz, encodeUint64Field_zero]]; dsimp only [MsgCStackFrame]; sep_perm)
    · have hnz : u.epoch ≠ 0#64 := by simpa using hcbz1
      have he1 : encodeUint64Field 1#32 u.epoch = [8#8] ++ encodeVarint u.epoch := by
        rw [encodeUint64Field_nonzero hnz]; rfl
      have hv_pos := encodeVarint_len_pos u.epoch
      have hbs0_lt : bs0.length < cap := by rw [he1] at hbs0_le; simp at hbs0_le; omega
      generalize hb0_gen : bs0 = b0Atom; rw [hb0_gen] at hbs0_lt hbs0_le
      sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte]
      sym_steps; sym_branch hbeq1
      · exfalso; exact bv64_cap_ne_len hbs0_lt hcap63 hbeq1
      · rw [uninit_split_at bufPtr b0Atom.length 1 cap (by omega) hbufBd]
        sym_steps; rw [bv64_ofNat_add_one (by omega : b0Atom.length + 1 < 2 ^ 64)]
        sep_rw [store_byte_cap_close vecPtr bufPtr cap b0Atom 8#8 hvec24 (by omega) hcap63 hbufNe hbufBd]
        have hcall_u1 := ratchet_encode_varint_cap_code_ok (onExit := onExit)
          u.epoch vecPtr bufPtr cap (b0Atom ++ [8#8]) hvarint
        have hfit_u1 : b0Atom.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
          rw [he1] at hbs0_le; simp at hbs0_le; omega
        sym_call hcall_u1; have hs_u1 := msgCSavedRegs_after_call hs_l ‹CalleeSavedPreserved _ _›
        exact reaches_perm_from_2nd ($hnext (msgCSavedRegs_step hs_u1) rfl rfl) (by
          rw [show (b0Atom ++ [8#8]) ++ encodeVarint u.epoch = bs1 by simp [bs1, ← hb0_gen, he1, List.append_assoc]]
          dsimp only [MsgCStackFrame]; sep_perm)))

set_option hygiene false in
local macro "step_uc_opt_auth" authOff:term "," authOff8:term "," authOff16:term "," hnext:ident : tactic =>
  `(tactic| (
    dsimp only [MsgCStackFrame]; have hsp1 := hs1.1
    conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
      cases r1; dsimp at hx19_1 hx20_1 hsp1; subst hx19_1 hx20_1 hsp1; rfl]
    cases hopt : u.auth with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail, ha48, htail40⟩; sym_steps to 0x9c
      have hnone := opt_auth_none_close block (msgPtr + $authOff) dq tail ha48 htail40
      rw [show (msgPtr + $authOff) + 8#64 = msgPtr + $authOff8 by rw [BitVec.add_assoc]; rfl] at hnone
      sep_rw [hnone]
      exact reaches_perm_after_1 ($hnext (msgCSavedRegs_step hs1) rfl rfl)
        (by rw [hopt, show bs1 = bs2 by simp [bs2, hopt, encodeOptMessage]]; dsimp only [MsgCStackFrame]; sep_perm)
    | some a =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; sym_open_inv as ⟨ha48⟩
      rw [unpack_vec_elem block (msgPtr + $authOff) dq a.rootKey]
      sym_open_inv as ⟨rkCap, rkPtr, hrk24, hrk_le, hrk63, hrkNe, hrkBd⟩
      have hoff_rk8 : (msgPtr + $authOff) + 8#64 = msgPtr + $authOff8 := by rw [BitVec.add_assoc]; rfl
      have hoff_rk16 : (msgPtr + $authOff) + 16#64 = msgPtr + $authOff16 := by rw [BitVec.add_assoc]; rfl
      rw [hoff_rk8, hoff_rk16]; sym_steps; sym_branch hcmn
      · exfalso
        have hnat := congrArg BitVec.toNat (by simpa using hcmn : BitVec.ofNat 64 rkCap + 1#64 = 0#64)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
      · sym_steps; rw [← hoff_rk8, ← hoff_rk16]
        sep_rw [pack_vec_elem block (msgPtr + $authOff) rkPtr dq rkCap a.rootKey hrk24 hrk_le hrk63 hrkNe hrkBd]
        sep_rw [opt_auth_some_pack block (msgPtr + $authOff) dq a ha48]
        have hcall_a := msg_enc_authenticator_cap_atom_ok (onExit := onExit)
          block (msgPtr + $authOff) vecPtr bufPtr dq a cap bs1 hpl hctx
        have hpure_a : msgPtr + $authOff = msgPtr + $authOff ∧ vecPtr = vecPtr ∧
            bs1.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap :=
          ⟨rfl, rfl, by simpa [hopt, encodeOptMessage] using hbs1_le⟩
        sym_call hcall_a; have hs_a := msgCSavedRegs_after_call hs1 ‹CalleeSavedPreserved _ _›
        exact reaches_perm_from_2nd ($hnext (msgCSavedRegs_step hs_a) rfl rfl) (by
          rw [hopt, show bs1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = bs2 by simp [bs2, hopt, encodeOptMessage]]
          dsimp only [MsgCStackFrame, OptProtoAuthenticatorOwn]; sep_perm)))

/-! ## 2. `unchunked::{EkSentCt1Received, Ct1Sent}::encode` -/

private abbrev UcPost (rb : MachineRegs) (ownP : SepProp) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (outBs : List (BitVec 8)) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp 176 ∗ (ownP ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outBs)

local macro "EkFields" block:term:max msgPtr:term:max dq:term:max u:term:max : term =>
  `(SpqrByteVecOwn $block $msgPtr $dq ($u).dk ∗ SpqrByteVecOwn $block ($msgPtr + 0x18#64) $dq ($u).ct1 ∗
    OptProtoAuthenticatorOwn $block ($msgPtr + 0x30#64) $dq ($u).auth ∗ ptsToU64 ($msgPtr + 0x60#64) $dq ($u).epoch)

local macro "Ct1Fields" block:term:max msgPtr:term:max dq:term:max u:term:max : term =>
  `(SpqrByteVecOwn $block $msgPtr $dq ($u).hdr ∗ SpqrByteVecOwn $block ($msgPtr + 0x18#64) $dq ($u).es ∗
    SpqrByteVecOwn $block ($msgPtr + 0x30#64) $dq ($u).ct1 ∗
    OptProtoAuthenticatorOwn $block ($msgPtr + 0x48#64) $dq ($u).auth ∗ ptsToU64 ($msgPtr + 0x78#64) $dq ($u).epoch)

section UcTails
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {rb : MachineRegs} (block : BitVec 64 → Nat → SepProp)
  (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
  (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
  (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat) (hpos_cap : 1 ≤ cap) (hc0 : cap ≠ 0)
  (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
  (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)

include hpl hctx hsp hsp_bound hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd

private theorem ek_sent_tail_at_108 {r3 : MachineRegs} (u : V1State.Unchunked.EkSentCt1Received)
    (bs3 : List (BitVec 8)) (hmsg104 : msgPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hbs3_le : bs3.length + (encodeBytesField 4#32 u.ct1).length ≤ cap)
    (hbs4_eq : bs3 ++ encodeBytesField 4#32 u.ct1 = bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)
    (hs3 : MsgCSavedRegs rb r3) (hx19_3 : r3.x19 = vecPtr) (hx20_3 : r3.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncEkSentCt1ReceivedAtom.id + 0x108#64)
      (ctx ∗ regsOwn r3 ∗ MsgCStackFrame rb 112 ∗ EkFields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3)
      (UcPost rb (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u) vecPtr bufPtr cap
        (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)) := by
  have hcode := ctx_code_msg_uc_ek_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have _hv140 := hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id 0x140
  have _hv168 := hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id 0x168
  step_uc_bytes_tail_off (msgPtr + 0x18#64), (msgPtr + 0x20#64), (msgPtr + 0x28#64),
    4#32, 34#8, u.ct1, bs3, hbs3_le, hbs4_eq, r3, hs3, hx19_3, hx20_3,
    (pure_sepConj_intro_left hmsg104 (by sep_perm) : EkFields block msgPtr dq u ⊢ UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u),
    (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)

private theorem ek_sent_from_9c {r2 : MachineRegs} (u : V1State.Unchunked.EkSentCt1Received)
    (bs2 : List (BitVec 8)) (hmsg104 : msgPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hbs2_le : bs2.length + (encodeBytesField 3#32 u.dk).length ≤ cap)
    (hbs3_le : (bs2 ++ encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap)
    (hbs4_eq : (bs2 ++ encodeBytesField 3#32 u.dk) ++ encodeBytesField 4#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)
    (hs2 : MsgCSavedRegs rb r2) (hx19_2 : r2.x19 = vecPtr) (hx20_2 : r2.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncEkSentCt1ReceivedAtom.id + 0x9c#64)
      (ctx ∗ regsOwn r2 ∗ MsgCStackFrame rb 112 ∗ EkFields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2)
      (UcPost rb (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u) vecPtr bufPtr cap
        (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)) := by
  have hcode := ctx_code_msg_uc_ek_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have _hvd4 := hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id 0xd4
  have _hvfc := hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id 0xfc
  let bs3 := bs2 ++ encodeBytesField 3#32 u.dk
  have h_at_108 : ∀ {r3 : MachineRegs}, MsgCSavedRegs rb r3 → r3.x19 = vecPtr → r3.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncEkSentCt1ReceivedAtom.id + 0x108#64)
        (ctx ∗ regsOwn r3 ∗ MsgCStackFrame rb 112 ∗ EkFields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) _ :=
    fun hs3 hx19_3 hx20_3 => ek_sent_tail_at_108 block msgPtr vecPtr bufPtr dq cap bs hpl hctx
      hsp hsp_bound hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd u bs3 hmsg104 hbs3_le hbs4_eq hs3 hx19_3 hx20_3
  step_uc_bytes_mid_off msgPtr, (msgPtr + 8#64), (msgPtr + 16#64), 3#32, 26#8, u.dk,
    bs2, bs3, hbs2_le, r2, hs2, hx19_2, hx20_2, 0x108, h_at_108

private theorem ct1_sent_tail_at_174 {r4 : MachineRegs} (u : V1State.Unchunked.Ct1Sent)
    (bs4 : List (BitVec 8)) (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs4_le : bs4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs5_eq : bs4 ++ encodeBytesField 5#32 u.ct1 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    (hs4 : MsgCSavedRegs rb r4) (hx19_4 : r4.x19 = vecPtr) (hx20_4 : r4.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x174#64)
      (ctx ∗ regsOwn r4 ∗ MsgCStackFrame rb 112 ∗ Ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs4)
      (UcPost rb (UnchunkedCt1SentPBOwn block msgPtr dq u) vecPtr bufPtr cap
        (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)) := by
  have hcode := ctx_code_msg_uc_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have _hv1ac := hpl.no_veneers msgEncCt1SentAtom.id 0x1ac
  have _hv1d4 := hpl.no_veneers msgEncCt1SentAtom.id 0x1d4
  step_uc_bytes_tail_off (msgPtr + 0x30#64), (msgPtr + 0x38#64), (msgPtr + 0x40#64),
    5#32, 42#8, u.ct1, bs4, hbs4_le, hbs5_eq, r4, hs4, hx19_4, hx20_4,
    (pure_sepConj_intro_left hmsg128 (by sep_perm) : Ct1Fields block msgPtr dq u ⊢ UnchunkedCt1SentPBOwn block msgPtr dq u),
    (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)

private theorem ct1_sent_mid_at_108 {r3 : MachineRegs} (u : V1State.Unchunked.Ct1Sent)
    (bs3 : List (BitVec 8)) (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs3_le : bs3.length + (encodeBytesField 4#32 u.es).length ≤ cap)
    (hbs4_le : (bs3 ++ encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs5_eq : (bs3 ++ encodeBytesField 4#32 u.es) ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    (hs3 : MsgCSavedRegs rb r3) (hx19_3 : r3.x19 = vecPtr) (hx20_3 : r3.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x108#64)
      (ctx ∗ regsOwn r3 ∗ MsgCStackFrame rb 112 ∗ Ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3)
      (UcPost rb (UnchunkedCt1SentPBOwn block msgPtr dq u) vecPtr bufPtr cap
        (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)) := by
  have hcode := ctx_code_msg_uc_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have _hv140 := hpl.no_veneers msgEncCt1SentAtom.id 0x140
  have _hv168 := hpl.no_veneers msgEncCt1SentAtom.id 0x168
  let bs4 := bs3 ++ encodeBytesField 4#32 u.es
  have h_at_174 : ∀ {r4 : MachineRegs}, MsgCSavedRegs rb r4 → r4.x19 = vecPtr → r4.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x174#64)
        (ctx ∗ regsOwn r4 ∗ MsgCStackFrame rb 112 ∗ Ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs4) _ :=
    fun hs4 hx19_4 hx20_4 => ct1_sent_tail_at_174 block msgPtr vecPtr bufPtr dq cap bs hpl hctx
      hsp hsp_bound hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd u bs4 hmsg128 hbs4_le hbs5_eq hs4 hx19_4 hx20_4
  step_uc_bytes_mid_off (msgPtr + 0x18#64), (msgPtr + 0x20#64), (msgPtr + 0x28#64), 4#32, 34#8, u.es,
    bs3, bs4, hbs3_le, r3, hs3, hx19_3, hx20_3, 0x174, h_at_174

private theorem ct1_sent_from_9c {r2 : MachineRegs} (u : V1State.Unchunked.Ct1Sent)
    (bs2 : List (BitVec 8)) (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs2_le : bs2.length + (encodeBytesField 3#32 u.hdr).length ≤ cap)
    (hbs3_le : (bs2 ++ encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length ≤ cap)
    (hbs4_le : ((bs2 ++ encodeBytesField 3#32 u.hdr) ++ encodeBytesField 4#32 u.es).length +
      (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs5_eq : ((bs2 ++ encodeBytesField 3#32 u.hdr) ++ encodeBytesField 4#32 u.es) ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    (hs2 : MsgCSavedRegs rb r2) (hx19_2 : r2.x19 = vecPtr) (hx20_2 : r2.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x9c#64)
      (ctx ∗ regsOwn r2 ∗ MsgCStackFrame rb 112 ∗ Ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2)
      (UcPost rb (UnchunkedCt1SentPBOwn block msgPtr dq u) vecPtr bufPtr cap
        (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)) := by
  have hcode := ctx_code_msg_uc_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have _hvd4 := hpl.no_veneers msgEncCt1SentAtom.id 0xd4
  have _hvfc := hpl.no_veneers msgEncCt1SentAtom.id 0xfc
  let bs3 := bs2 ++ encodeBytesField 3#32 u.hdr
  have h_at_108 : ∀ {r3 : MachineRegs}, MsgCSavedRegs rb r3 → r3.x19 = vecPtr → r3.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x108#64)
        (ctx ∗ regsOwn r3 ∗ MsgCStackFrame rb 112 ∗ Ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) _ :=
    fun hs3 hx19_3 hx20_3 => ct1_sent_mid_at_108 block msgPtr vecPtr bufPtr dq cap bs hpl hctx
      hsp hsp_bound hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd u bs3 hmsg128 hbs3_le hbs4_le hbs5_eq hs3 hx19_3 hx20_3
  step_uc_bytes_mid_off msgPtr, (msgPtr + 8#64), (msgPtr + 16#64), 3#32, 26#8, u.hdr,
    bs2, bs3, hbs2_le, r2, hs2, hx19_2, hx20_2, 0x108, h_at_108

end UcTails

/-- Pre-reserved `prost::encoding::message::encode<EkSentCt1Received, Vec<u8>>` (`msgEncEkSentCt1ReceivedAtom`, `150i`). -/
theorem msg_enc_ek_sent_ct1_received_cap_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8))
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenEkSentCt1ReceivedAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) encLenStack))
    (hsn : encLenStack ≤ 112 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncEkSentCt1ReceivedAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ek_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have henc_len112 := AbiCallOk.mono_stackNeed hsn henc_len
  have _hv44 := hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id 0x44
  have _hv4c := hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id 0x4c
  have _hv80 := hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id 0x80
  have _hv98 := hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id 0x98
  step_uc_prefix_hdr_epoch V1State.Unchunked.EkSentCt1Received.encodeRaw,
    V1State.Unchunked.EkSentCt1Received.encodedLen, UnchunkedEkSentCt1ReceivedPBOwn
  let bs1 := bs0 ++ encodeUint64Field 1#32 u.epoch
  let bs2 := bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
  let bs3 := bs2 ++ encodeBytesField 3#32 u.dk
  let bs4 := bs3 ++ encodeBytesField 4#32 u.ct1
  have hbs4_eq : bs4 = bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
    simp [bs4, bs3, bs2, bs1, ← hbs0_def, encodeMessage, hkey1, V1State.Unchunked.EkSentCt1Received.encodeRaw,
      V1State.Unchunked.EkSentCt1Received.encodedLen, List.append_assoc]
  have hbs4_le : bs4.length ≤ cap := by rw [hbs4_eq, List.length_append]; exact hfit
  have hbs3_le : bs3.length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
    simpa [bs4, List.length_append] using hbs4_le
  have hbs2_le : bs2.length + (encodeBytesField 3#32 u.dk).length ≤ cap := by
    simp only [bs3, List.length_append] at hbs3_le; omega
  have hbs1_le : bs1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
    simp only [bs2, List.length_append] at hbs2_le; omega
  have hbs0_le : bs0.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
    simp only [bs1, List.length_append] at hbs1_le; omega
  sym_open_inv [UnchunkedEkSentCt1ReceivedPBOwn] as ⟨hmsg104⟩
  suffices h_at_84 : ∀ {r1 : MachineRegs}, MsgCSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncEkSentCt1ReceivedAtom.id + 0x84#64)
        (ctx ∗ regsOwn r1 ∗ MsgCStackFrame rb 112 ∗ EkFields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1) _ by
    step_uc_epoch_branch h_at_84
  intro r1 hs1 hx19_1 hx20_1
  have h_at_9c : ∀ {r2 : MachineRegs}, MsgCSavedRegs rb r2 → r2.x19 = vecPtr → r2.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncEkSentCt1ReceivedAtom.id + 0x9c#64)
        (ctx ∗ regsOwn r2 ∗ MsgCStackFrame rb 112 ∗ EkFields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) _ :=
    fun hs2 hx19_2 hx20_2 => ek_sent_from_9c block msgPtr vecPtr bufPtr dq cap bs hpl hctx
      hsp (by omega) hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd u bs2 hmsg104 hbs2_le hbs3_le hbs4_eq hs2 hx19_2 hx20_2
  step_uc_opt_auth 0x30#64, 0x38#64, 0x40#64, h_at_9c

/-- Pre-reserved `prost::encoding::message::encode<Ct1Sent, Vec<u8>>` (`msgEncCt1SentAtom`, `197i`). -/
theorem msg_enc_ct1_sent_cap_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8))
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) encLenStack))
    (hsn : encLenStack ≤ 112 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncCt1SentAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have henc_len112 := AbiCallOk.mono_stackNeed hsn henc_len
  have _hv44 := hpl.no_veneers msgEncCt1SentAtom.id 0x44
  have _hv4c := hpl.no_veneers msgEncCt1SentAtom.id 0x4c
  have _hv80 := hpl.no_veneers msgEncCt1SentAtom.id 0x80
  have _hv98 := hpl.no_veneers msgEncCt1SentAtom.id 0x98
  step_uc_prefix_hdr_epoch V1State.Unchunked.Ct1Sent.encodeRaw,
    V1State.Unchunked.Ct1Sent.encodedLen, UnchunkedCt1SentPBOwn
  let bs1 := bs0 ++ encodeUint64Field 1#32 u.epoch
  let bs2 := bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
  let bs3 := bs2 ++ encodeBytesField 3#32 u.hdr
  let bs4 := bs3 ++ encodeBytesField 4#32 u.es
  let bs5 := bs4 ++ encodeBytesField 5#32 u.ct1
  have hbs5_eq : bs5 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
    simp [bs5, bs4, bs3, bs2, bs1, ← hbs0_def, encodeMessage, hkey1, V1State.Unchunked.Ct1Sent.encodeRaw,
      V1State.Unchunked.Ct1Sent.encodedLen, List.append_assoc]
  have hbs5_le : bs5.length ≤ cap := by rw [hbs5_eq, List.length_append]; exact hfit
  have hbs4_le : bs4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
    simpa [bs5, List.length_append] using hbs5_le
  have hbs3_le : bs3.length + (encodeBytesField 4#32 u.es).length ≤ cap := by
    simp only [bs4, List.length_append] at hbs4_le; omega
  have hbs2_le : bs2.length + (encodeBytesField 3#32 u.hdr).length ≤ cap := by
    simp only [bs3, List.length_append] at hbs3_le; omega
  have hbs1_le : bs1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
    simp only [bs2, List.length_append] at hbs2_le; omega
  have hbs0_le : bs0.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
    simp only [bs1, List.length_append] at hbs1_le; omega
  sym_open_inv [UnchunkedCt1SentPBOwn] as ⟨hmsg128⟩
  suffices h_at_84 : ∀ {r1 : MachineRegs}, MsgCSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x84#64)
        (ctx ∗ regsOwn r1 ∗ MsgCStackFrame rb 112 ∗ Ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1) _ by
    step_uc_epoch_branch h_at_84
  intro r1 hs1 hx19_1 hx20_1
  have h_at_9c : ∀ {r2 : MachineRegs}, MsgCSavedRegs rb r2 → r2.x19 = vecPtr → r2.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x9c#64)
        (ctx ∗ regsOwn r2 ∗ MsgCStackFrame rb 112 ∗ Ct1Fields block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) _ :=
    fun hs2 hx19_2 hx20_2 => ct1_sent_from_9c block msgPtr vecPtr bufPtr dq cap bs hpl hctx
      hsp (by omega) hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd u bs2 hmsg128 hbs2_le hbs3_le hbs4_le hbs5_eq hs2 hx19_2 hx20_2
  step_uc_opt_auth 0x48#64, 0x50#64, 0x58#64, h_at_9c

end LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode
