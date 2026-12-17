/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase

/-!
# SPQR `PolynomialDecoder::encode` & `PolynomialEncoder::encode` (`Cli.SpqrSendMsgEncodePolyDec`)

Provides shared `Vec<Vec<u8>>` slice-extraction, `store_byte_cap_close`, and 48-byte stack-frame
helpers alongside `0-sorry` pre-reserved `AbiCallOk` contracts for `msgEncPolyDecoderAtom` (`92i`)
and `msgEncPolyEncoderAtom` (`55i`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_mono_right sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder ProtoPolynomialDecoder
  pbToProtoPolyDecoder protoPolyDecoderToPb PolynomialEncoder ProtoPolynomialEncoder
  pbToProtoPolyEncoder protoPolyEncoderToPb)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey encodeUint32Field
  encodeBoolField encodeRepeatedBytes encodeMessage)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  encLenPolyDecoderAtom msgEncPolyDecoderAtom encLenPolyEncoderAtom msgEncPolyEncoderAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoPolyDecoderOwn ProtoPolyEncoderOwn reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolynomialDecoderPBOwn PolynomialEncoderPBOwn
  SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (bv64_ofNat_add_one bv64_cap_ne_len
  encodeVarint_len_pos uninit_split_at ratchet_encode_varint_cap_code_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (key_orr_eq
  ratchet_bytes_encode_repeated_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostEncodedLenSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec ctx_encode_varint)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (encodeUint32Field_zero encodeUint32Field_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (encodeKey_pos encodeMessage_len_eq
  MsgBSavedRegs msgBSavedRegs_step msgBSavedRegs_after_call)

/-! ## 1. Shared Code-Context, `Vec<Vec<u8>>`, & 48-Byte Stack Helpers -/

theorem reaches_cap_bounds {onExit : ProcessOutcome → Prop} {pc vecPtr bufPtr : BitVec 64}
    {cap : Nat} {bs : List (BitVec 8)} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hpos : 1 ≤ cap) (hextract : P ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ F)
    (hk : vecPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc (SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ F) post) :
    Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase.reaches_cap_bounds hpos hextract hk

theorem store_byte_cap_close (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hfit : curBs.length + 1 ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (curBs.length + 1)) ∗
      ptsTo bufPtr .full curBs ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 curBs.length) .full b ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase.store_byte_cap_close
    vecPtr bufPtr cap curBs b hvec24 hfit h63 hne hbd

theorem ctx_code_msg_poly_dec {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncPolyDecoderAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_code_msg_poly_enc {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncPolyEncoderAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

@[expose] def NestedVecRest (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (vCap vLen : Nat) : SepProp :=
  ptsToU64 hdrPtr dq (BitVec.ofNat 64 vCap) ∗
  ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 vLen) ∗
  (if vCap = 0 then emp
   else if dq = .full then
     ptsToUninit (bufPtr + BitVec.ofNat 64 (vLen * 24)) ((vCap - vLen) * 24) ∗
     block bufPtr (vCap * 24)
   else emp)

theorem nestedByteVec_unpack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) :
    SpqrNestedByteVecOwn block hdrPtr dq vecs ⊢
      ∃ₛ vCap : Nat, ∃ₛ vBufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ vCap ∧ vCap * 24 < 2 ^ 63 ∧
          vBufPtr ≠ 0#64 ∧ vBufPtr.toNat % 8 = 0 ∧ vBufPtr.toNat + vCap * 24 ≤ 2 ^ 64 ∧
          vBufPtr.toNat + 24 * vecs.length ≤ 2 ^ 64⌝ ∗
        SpqrByteVecSliceOwn block vBufPtr dq vecs ∗
        NestedVecRest block hdrPtr vBufPtr dq vCap vecs.length := by
  unfold SpqrNestedByteVecOwn NestedVecRest
  apply sepExists_elim; intro vCap; apply sepExists_elim; intro vBufPtr
  apply pure_sepConj_elim_left; intro ⟨hhdr, hle, h63, hne, hal, hbd⟩
  refine Entails.trans ?_ (sepExists_intro _ vCap)
  refine Entails.trans ?_ (sepExists_intro _ vBufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, hne, hal, hbd, by omega⟩ ?_
  by_cases hc : vCap = 0
  · have hvnil : vecs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc hvnil; simp only [↓reduceIte, SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

theorem nestedByteVec_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr vBufPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (vecs : List (List (BitVec 8)))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : vecs.length ≤ vCap) (h63 : vCap * 24 < 2 ^ 63)
    (hne : vBufPtr ≠ 0#64) (hal : vBufPtr.toNat % 8 = 0)
    (hbd : vBufPtr.toNat + vCap * 24 ≤ 2 ^ 64) :
    (SpqrByteVecSliceOwn block vBufPtr dq vecs ∗
      NestedVecRest block hdrPtr vBufPtr dq vCap vecs.length) ⊢
    SpqrNestedByteVecOwn block hdrPtr dq vecs := by
  unfold SpqrNestedByteVecOwn NestedVecRest
  refine Entails.trans ?_ (sepExists_intro _ vCap)
  refine Entails.trans ?_ (sepExists_intro _ vBufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, hne, hal, hbd⟩ ?_
  by_cases hc : vCap = 0
  · have hvnil : vecs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc hvnil; simp only [↓reduceIte, SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

theorem nestedByteVec_pack_flat (block : BitVec 64 → Nat → SepProp)
    (hdrPtr vBufPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (vecs : List (List (BitVec 8)))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : vecs.length ≤ vCap) (h63 : vCap * 24 < 2 ^ 63)
    (hne : vBufPtr ≠ 0#64) (hal : vBufPtr.toNat % 8 = 0)
    (hbd : vBufPtr.toNat + vCap * 24 ≤ 2 ^ 64) :
    (SpqrByteVecSliceOwn block vBufPtr dq vecs ∗
      ptsToU64 hdrPtr dq (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (hdrPtr + 8#64) dq vBufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 vecs.length) ∗
      (if vCap = 0 then emp
       else if dq = .full then
         ptsToUninit (vBufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((vCap - vecs.length) * 24) ∗
         block vBufPtr (vCap * 24)
       else emp)) ⊢
    SpqrNestedByteVecOwn block hdrPtr dq vecs :=
  Entails.trans (by unfold NestedVecRest; sep_perm)
    (nestedByteVec_pack block hdrPtr vBufPtr dq vCap vecs hhdr hle h63 hne hal hbd)

@[expose] def MsgBStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 48#64) subStack ∗
  ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 48#64 + 16#64) .full rb.x21 ∗
  ptsToUninit (rb.sp - 48#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-! ## 2. Shared `MsgB` Field Macros (`u32` & `repeated bytes`) -/

set_option hygiene false in
local macro "step_msgB_u32" tag:term "," tagByte:term "," val:term ","
    curBs:ident "," nextBs:ident "," hle:ident "," hsCur:ident "," hnext:ident : tactic =>
  `(tactic| (
    sym_steps; sym_branch hcbz
    · have hz : $val = 0#32 := by simpa using hcbz
      have he : $curBs = $nextBs := by simp [$nextBs:ident, hz, encodeUint32Field_zero]
      exact reaches_perm_from_2nd ($hnext (msgBSavedRegs_step $hsCur) rfl rfl)
        (by rw [he]; dsimp only [MsgBStackFrame]; sep_perm)
    · have hnz : $val ≠ 0#32 := by simpa using hcbz
      have he : encodeUint32Field $tag $val = [$tagByte] ++ encodeVarint (($val).zeroExtend 64) := by
        rw [encodeUint32Field_ne_zero $tag $val hnz]; rfl
      have hv_pos := encodeVarint_len_pos (($val).zeroExtend 64)
      have hlt : ($curBs).length < cap := by rw [he] at $hle:ident; simp at $hle:ident; omega
      generalize hgen : $curBs = bAtom; rw [hgen] at hlt $hle:ident
      sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte]
      sym_steps; sym_branch hbeq
      · exfalso; exact bv64_cap_ne_len hlt hcap63 hbeq
      · rw [uninit_split_at bufPtr bAtom.length 1 cap (by omega) hbufBd]
        sym_steps; rw [bv64_ofNat_add_one (by omega : bAtom.length + 1 < 2 ^ 64)]
        sep_rw [store_byte_cap_close vecPtr bufPtr cap bAtom $tagByte
          hvec24 (by omega) hcap63 hbufNe hbufBd]
        have hcall_u := ratchet_encode_varint_cap_code_ok (onExit := onExit)
          (($val).zeroExtend 64) vecPtr bufPtr cap (bAtom ++ [$tagByte]) hvarint
        have hfit_u : bAtom.length + 1 + (encodeVarint (($val).zeroExtend 64)).length ≤ cap := by
          rw [he] at $hle:ident; simp at $hle:ident ⊢; omega
        sym_call hcall_u; have hs_u := msgBSavedRegs_after_call $hsCur ‹CalleeSavedPreserved _ _›
        have hnext_eq : (bAtom ++ [$tagByte]) ++ encodeVarint (($val).zeroExtend 64) = $nextBs := by
          simp [$nextBs:ident, ← hgen, he, List.append_assoc]
        exact reaches_perm_from_2nd ($hnext (msgBSavedRegs_step hs_u) rfl rfl)
          (by rw [hnext_eq]; dsimp only [MsgBStackFrame]; sep_perm)))

set_option hygiene false in
local macro "step_msgB_rep_call" tag:term "," tag64:term "," field:term ","
    curBs:ident "," hle:ident "," hsCur:ident "," hsOut:ident : tactic =>
  `(tactic| (
    sep_rw [nestedByteVec_unpack block msgPtr dq $field]
    sym_open_inv [NestedVecRest] as ⟨rCap, rBufPtr, hr24, hr_le, hr63, hrNe, hrAl, hrBd, hrSlBd⟩
    sym_steps
    have hcall_rep := ratchet_bytes_encode_repeated_cap_atom_ok (onExit := onExit)
      block $tag rBufPtr vecPtr bufPtr dq $field cap $curBs hpl hctx
    have hpure_rep : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 $tag64)) = $tag ∧
        rBufPtr = rBufPtr ∧ BitVec.ofNat 64 ($field).length = BitVec.ofNat 64 ($field).length ∧
        vecPtr = vecPtr ∧ 1 ≤ ($tag).toNat ∧ ($tag).toNat < 2 ^ 29 ∧
        rBufPtr.toNat + 24 * ($field).length ≤ 2 ^ 64 ∧
        ($curBs).length + (encodeRepeatedBytes $tag $field).length ≤ cap :=
      ⟨rfl, rfl, rfl, rfl, by decide, by decide, hrSlBd, $hle⟩
    sym_call hcall_rep; have $hsOut := msgBSavedRegs_after_call $hsCur ‹CalleeSavedPreserved _ _›
    sep_rw [nestedByteVec_pack_flat block msgPtr rBufPtr dq rCap $field hr24 hr_le hr63 hrNe hrAl hrBd]))

/-! ## 3. `PolynomialDecoder::encode` (`msg_enc_poly_decoder_cap_atom_ok`) -/

private theorem close_poly_dec_pb (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) (pad : List (BitVec 8))
    (hmsg40 : msgPtr.toNat + 40 ≤ 2 ^ 64) (hpad7 : pad.length = 7) :
    (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
      ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
      ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
      ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x21#64) dq pad) ⊢
    PolynomialDecoderPBOwn block msgPtr dq pb := by
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn; dsimp only [pbToProtoPolyDecoder]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hmsg40, hpad7⟩ (by sep_perm)

/-- Pre-reserved `prost::encoding::message::encode<PolynomialDecoder, Vec<u8>>` (`msgEncPolyDecoderAtom`, `92i`). -/
theorem msg_enc_poly_decoder_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : PolynomialDecoder) (cap : Nat) (bs : List (BitVec 8)) {encLenStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialDecoderPBOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen pb) encLenStack))
    (hsn : encLenStack ≤ 128 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyDecoderAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (PolynomialDecoderPBOwn block msgPtr dq pb)
        (encodeMessage PolynomialDecoder.encodeRaw tag pb) cap bs 176) := by
  have hcode := ctx_code_msg_poly_dec hctx; have hvarint := ctx_encode_varint hctx
  have henc_len128 := AbiCallOk.mono_stackNeed hsn henc_len
  have _hv24 := hpl.no_veneers msgEncPolyDecoderAtom.id 0x24
  have _hv2c := hpl.no_veneers msgEncPolyDecoderAtom.id 0x2c
  have _hv34 := hpl.no_veneers msgEncPolyDecoderAtom.id 0x34
  have _hv68 := hpl.no_veneers msgEncPolyDecoderAtom.id 0x68
  have _hv9c := hpl.no_veneers msgEncPolyDecoderAtom.id 0x9c
  have _hvac := hpl.no_veneers msgEncPolyDecoderAtom.id 0xac
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostMsgEncodeDynTagCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = msgPtr ∧ rb.x2 = vecPtr ∧
        1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
        bs.length + (encodeMessage PolynomialDecoder.encodeRaw tag pb).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 176 ∗
        PolynomialDecoderPBOwn block msgPtr dq pb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, _, _, hfit⟩ => ?_)
  have hmsg_len := encodeMessage_len_eq PolynomialDecoder.encodeRaw tag pb
  have hraw_len_eq : (PolynomialDecoder.encodeRaw pb).length = PolynomialDecoder.encodedLen pb := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkpos := encodeKey_pos tag .lengthDelimited
  have hpos_cap : 1 ≤ cap := by omega
  have hc0 : cap ≠ 0 := by omega
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x1 := msgPtr, x2 := vecPtr } by
    cases rb; dsimp at hx1 hx2; subst hx1 hx2; rfl]
  refine reaches_cap_bounds hpos_cap (by sep_frame; exact Entails.rfl)
    fun hvec24 _ hcap63 hbufNe hbufBd => ?_
  sym_stack_alloc 48; sym_steps; rw [key_orr_eq hx0]
  have hs0 : MsgBSavedRegs rb { rb with
      x0 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
      x1 := vecPtr, x2 := vecPtr, x8 := BitVec.zeroExtend 64 (BitVec.truncate 32 2#64),
      x19 := vecPtr, x20 := msgPtr, x29 := rb.sp - 48#64, sp := rb.sp - 48#64 } := ⟨rfl, {}⟩
  have hcall_k := ratchet_encode_varint_cap_code_ok (onExit := onExit)
    (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) vecPtr bufPtr cap bs hvarint
  have hfit_k : bs.length + (encodeVarint (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)).length ≤ cap := by
    change bs.length + (encodeKey tag .lengthDelimited).length ≤ cap; omega
  sym_call hcall_k; have hs_k := msgBSavedRegs_after_call hs0 ‹CalleeSavedPreserved _ _›
  sym_steps; have hpure_len : msgPtr = msgPtr ∧ PolynomialDecoder.encodedLen pb < 2 ^ 63 := ⟨rfl, by omega⟩
  sym_call henc_len128; have hs_len := msgBSavedRegs_after_call hs_k ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_len⟩; sym_steps
  let bsH1 := bs ++ encodeKey tag .lengthDelimited
  have hcall_l := ratchet_encode_varint_cap_code_ok (onExit := onExit)
    (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb)) vecPtr bufPtr cap bsH1 hvarint
  have hpure_l : _ ∧ vecPtr = vecPtr ∧
      bsH1.length + (encodeVarint (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb))).length ≤ cap :=
    ⟨hx0_len, rfl, by simp [bsH1, List.length_append]; omega⟩
  sym_call hcall_l; have hs_l := msgBSavedRegs_after_call hs_len ‹CalleeSavedPreserved _ _›
  generalize hbs0_def : bsH1 ++ encodeVarint (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb)) = bs0
  have hraw_def : PolynomialDecoder.encodeRaw pb =
      encodeUint32Field 1#32 pb.ptsNeeded ++ encodeUint32Field 2#32 pb.polys ++
        encodeRepeatedBytes 3#32 pb.pts ++ encodeBoolField 4#32 pb.isComplete := rfl
  sym_open_inv [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn] as ⟨pad, hmsg40, hpad7⟩
  simp only [pbToProtoPolyDecoder] at *
  let bs1 := bs0 ++ encodeUint32Field 1#32 pb.ptsNeeded
  let bs2 := bs1 ++ encodeUint32Field 2#32 pb.polys
  let bs3 := bs2 ++ encodeRepeatedBytes 3#32 pb.pts
  let bs4 := bs3 ++ encodeBoolField 4#32 pb.isComplete
  have hbs4_eq : bs4 = bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb := by
    simp [bs4, bs3, bs2, bs1, ← hbs0_def, bsH1, encodeMessage, hraw_def,
      PolynomialDecoder.encodedLen, List.append_assoc]
  have hbs4_le : bs4.length ≤ cap := by rw [hbs4_eq, List.length_append]; exact hfit
  have hbs3_le : bs3.length + (encodeBoolField 4#32 pb.isComplete).length ≤ cap := by
    rw [← List.length_append]; exact hbs4_le
  have hbs2_le : bs2.length + (encodeRepeatedBytes 3#32 pb.pts).length ≤ cap := by
    have : bs2.length + (encodeRepeatedBytes 3#32 pb.pts).length ≤ bs3.length := by simp [bs3]
    omega
  have hbs1_le : bs1.length + (encodeUint32Field 2#32 pb.polys).length ≤ cap := by
    have : bs1.length + (encodeUint32Field 2#32 pb.polys).length ≤ bs2.length := by simp [bs2]
    omega
  have hbs0_u1_le : bs0.length + (encodeUint32Field 1#32 pb.ptsNeeded).length ≤ cap := by
    have : bs0.length + (encodeUint32Field 1#32 pb.ptsNeeded).length ≤ bs1.length := by simp [bs1]
    omega
  suffices h_at_6c : ∀ {r1 : MachineRegs}, MsgBSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncPolyDecoderAtom.id + 0x6c#64)
        (ctx ∗ regsOwn r1 ∗ MsgBStackFrame rb 128 ∗ SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
          ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗ ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
          ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
          ptsTo (msgPtr + 0x21#64) dq pad ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1) _ by
    step_msgB_u32 1#32, 8#8, pb.ptsNeeded, bs0, bs1, hbs0_u1_le, hs_l, h_at_6c
  intro r1 hs1 hx19_1 hx20_1
  suffices h_at_a0 : ∀ {r2 : MachineRegs}, MsgBSavedRegs rb r2 → r2.x19 = vecPtr → r2.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncPolyDecoderAtom.id + 0xa0#64)
        (ctx ∗ regsOwn r2 ∗ MsgBStackFrame rb 128 ∗ SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
          ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗ ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
          ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
          ptsTo (msgPtr + 0x21#64) dq pad ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) _ by
    dsimp only [MsgBStackFrame]; have hsp1 := hs1.1
    conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 48#64 } by
      cases r1; dsimp at hx19_1 hx20_1 hsp1; subst hx19_1 hx20_1 hsp1; rfl]
    step_msgB_u32 2#32, 16#8, pb.polys, bs1, bs2, hbs1_le, hs1, h_at_a0
  intro r2 hs2 hx19_2 hx20_2; dsimp only [MsgBStackFrame]; have hsp2 := hs2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 48#64 } by
    cases r2; dsimp at hx19_2 hx20_2 hsp2; subst hx19_2 hx20_2 hsp2; rfl]
  step_msgB_rep_call 3#32, 3#64, pb.pts, bs2, hbs2_le, hs2, hs_rep
  cases hcomp : pb.isComplete
  · sym_steps; have hcs_fields := hs_rep.2; cases hcs_fields; sym_stack_free; sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    have hpb := close_poly_dec_pb block msgPtr dq pb pad hmsg40 hpad7
    simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hpb; sep_rw [hpb]
    rw [show bs2 ++ encodeRepeatedBytes 3#32 pb.pts = bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb by
      have : bs3 = bs4 := by simp [bs4, hcomp, encodeBoolField]
      simpa [bs3] using this.trans hbs4_eq]; sep_frame
  · have hbf : encodeBoolField 4#32 true = [32#8, 1#8] := by decide
    have hbs3_fit2 : bs3.length + 2 ≤ cap := by rw [hcomp, hbf] at hbs3_le; exact hbs3_le
    generalize hb3_gen : bs2 ++ encodeRepeatedBytes 3#32 pb.pts = b3Atom
    have hb3_eq_bs3 : b3Atom = bs3 := hb3_gen.symm; rw [← hb3_eq_bs3] at hbs3_fit2
    sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte]
    sym_steps; sym_branch hbeq_b1
    · exfalso; exact bv64_cap_ne_len (by omega : b3Atom.length < cap) hcap63 hbeq_b1
    · rw [uninit_split_at bufPtr b3Atom.length 1 cap (by omega) hbufBd]
      sym_steps; rw [bv64_ofNat_add_one (by omega : b3Atom.length + 1 < 2 ^ 64)]
      sym_branch hbeq_b2
      · exfalso; exact bv64_cap_ne_len (by omega : b3Atom.length + 1 < cap) hcap63 hbeq_b2
      · rw [uninit_split_at bufPtr (b3Atom.length + 1) 1 cap (by omega) hbufBd]
        sym_steps; rw [bv64_ofNat_add_one (by omega : (b3Atom.length + 1) + 1 < 2 ^ 64)]
        have hcs_fields := hs_rep.2; cases hcs_fields; sym_stack_free; sym_ret
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        have hclose2 :
            (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
              ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (b3Atom.length + 1 + 1)) ∗
              ptsTo bufPtr .full b3Atom ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 b3Atom.length) .full 32#8 ∗
              ptsToU8 (bufPtr + BitVec.ofNat 64 (b3Atom.length + 1)) .full 1#8 ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (b3Atom.length + 1 + 1)) (cap - (b3Atom.length + 1 + 1))) ⊢
            SpqrByteVecCapOwn vecPtr bufPtr cap ((b3Atom ++ [32#8]) ++ [1#8]) := by
          have h1 := store_byte_cap_close vecPtr bufPtr cap b3Atom 32#8 hvec24 (by omega) hcap63 hbufNe hbufBd
          have h2 := store_byte_cap_close vecPtr bufPtr cap (b3Atom ++ [32#8]) 1#8 hvec24 (by simp; omega) hcap63 hbufNe hbufBd
          simp only [List.length_append, List.length_singleton] at h2
          unfold SpqrByteVecCapOwn at h1; simp only [hc0, ↓reduceIte] at h1
          have hpts1 : ptsTo bufPtr .full b3Atom ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 b3Atom.length) .full 32#8 =
              ptsTo bufPtr .full (b3Atom ++ [32#8]) := by
            simpa [AtomSep.ptsToU8] using (SpqrSendVarint.ptsTo_append_at bufPtr b3Atom [32#8] (by simp; omega))
          sep_rw [Entails.of_eq hpts1]; exact Entails.trans (by sep_perm) h2
        sep_rw [hclose2]
        rw [show (b3Atom ++ [32#8]) ++ [1#8] = bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb by
          rw [hb3_eq_bs3, List.append_assoc]; simpa [bs4, hcomp, hbf] using hbs4_eq]
        have hpb := close_poly_dec_pb block msgPtr dq pb pad hmsg40 hpad7
        simp only [hcomp, ↓reduceIte] at hpb; sep_rw [hpb]; sep_frame

theorem msg_enc_proto_poly_decoder_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : ProtoPolynomialDecoder) (cap : Nat) (bs : List (BitVec 8)) {encLenStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (ProtoPolyDecoderOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen (protoPolyDecoderToPb pb)) encLenStack))
    (hsn : encLenStack ≤ 128 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyDecoderAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (ProtoPolyDecoderOwn block msgPtr dq pb)
        (encodeMessage PolynomialDecoder.encodeRaw tag (protoPolyDecoderToPb pb)) cap bs 176) := by
  cases pb
  exact msg_enc_poly_decoder_cap_atom_ok block tag msgPtr vecPtr bufPtr dq
    (protoPolyDecoderToPb _) cap bs hpl hctx henc_len hsn

/-! ## 4. `PolynomialEncoder::encode` (`msg_enc_poly_encoder_cap_atom_ok`) -/

/-- Pre-reserved `prost::encoding::message::encode<PolynomialEncoder, Vec<u8>>` (`msgEncPolyEncoderAtom`, `55i`). -/
theorem msg_enc_poly_encoder_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : PolynomialEncoder) (cap : Nat) (bs : List (BitVec 8)) {encLenStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialEncoderPBOwn block msgPtr dq pb)
        (PolynomialEncoder.encodedLen pb) encLenStack))
    (hsn : encLenStack ≤ 128 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyEncoderAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (PolynomialEncoderPBOwn block msgPtr dq pb)
        (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) cap bs 176) := by
  have hcode := ctx_code_msg_poly_enc hctx; have hvarint := ctx_encode_varint hctx
  have henc_len128 := AbiCallOk.mono_stackNeed hsn henc_len
  have _hv40 := hpl.no_veneers msgEncPolyEncoderAtom.id 0x40
  have _hv48 := hpl.no_veneers msgEncPolyEncoderAtom.id 0x48
  have _hv7c := hpl.no_veneers msgEncPolyEncoderAtom.id 0x7c
  have _hv8c := hpl.no_veneers msgEncPolyEncoderAtom.id 0x8c
  have _hva8 := hpl.no_veneers msgEncPolyEncoderAtom.id 0xa8
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostMsgEncodeFixedTagCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧
        bs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 176 ∗
        PolynomialEncoderPBOwn block msgPtr dq pb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hfit⟩ => ?_)
  have hmsg_len := encodeMessage_len_eq PolynomialEncoder.encodeRaw 2#32 pb
  have hraw_len_eq : (PolynomialEncoder.encodeRaw pb).length = PolynomialEncoder.encodedLen pb := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkey2 : encodeKey 2#32 .lengthDelimited = [18#8] := by decide
  have hkpos := encodeKey_pos 2#32 .lengthDelimited
  have hpos_cap : 1 ≤ cap := by omega
  have hc0 : cap ≠ 0 := by omega
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x0 := msgPtr, x1 := vecPtr } by
    cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl]
  refine reaches_cap_bounds hpos_cap (by sep_frame; exact Entails.rfl)
    fun hvec24 _ hcap63 hbufNe hbufBd => ?_
  sym_stack_alloc 48; sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
  simp only [hc0, ↓reduceIte]; sym_steps; sym_branch hbeq0
  · exfalso; exact bv64_cap_ne_len (by omega : bs.length < cap) hcap63 hbeq0
  · rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbufBd]
    sym_steps; rw [bv64_ofNat_add_one (by omega : bs.length + 1 < 2 ^ 64)]
    sep_rw [store_byte_cap_close vecPtr bufPtr cap bs 18#8 hvec24 (by omega) hcap63 hbufNe hbufBd]
    have hs0 : MsgBSavedRegs rb { rb with
        x0 := msgPtr, x1 := BitVec.ofNat 64 bs.length, x8 := bufPtr,
        x9 := BitVec.zeroExtend 64 (BitVec.truncate 32 18#64),
        x10 := BitVec.ofNat 64 (bs.length + 1), x19 := vecPtr, x20 := msgPtr,
        x29 := rb.sp - 48#64, sp := rb.sp - 48#64,
        pstate := AtomSep.subPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 bs.length) } := ⟨rfl, {}⟩
    have hpure_len : msgPtr = msgPtr ∧ PolynomialEncoder.encodedLen pb < 2 ^ 63 := ⟨rfl, by omega⟩
    sym_call henc_len128; have hs_len := msgBSavedRegs_after_call hs0 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hx0_len⟩; sym_steps
    have hcall_l := ratchet_encode_varint_cap_code_ok (onExit := onExit)
      (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pb)) vecPtr bufPtr cap (bs ++ [18#8]) hvarint
    have hfit_l : bs.length + 1 + (encodeVarint (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pb))).length ≤ cap := by
      rw [hkey2] at hmsg_len; simp at hmsg_len ⊢; omega
    have hpure_l := And.intro hx0_len (And.intro (rfl : vecPtr = vecPtr) hfit_l)
    sym_call hcall_l; have hs_l := msgBSavedRegs_after_call hs_len ‹CalleeSavedPreserved _ _›
    generalize hbs0_def : (bs ++ [18#8]) ++ encodeVarint (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pb)) = bs0
    let bs1 := bs0 ++ encodeUint32Field 1#32 pb.idx
    let bs2 := bs1 ++ encodeRepeatedBytes 2#32 pb.pts
    let bs3 := bs2 ++ encodeRepeatedBytes 3#32 pb.polys
    have hraw_def : PolynomialEncoder.encodeRaw pb =
        encodeUint32Field 1#32 pb.idx ++ encodeRepeatedBytes 2#32 pb.pts ++ encodeRepeatedBytes 3#32 pb.polys := rfl
    have hbs3_eq : bs3 = bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb := by
      simp [bs3, bs2, bs1, ← hbs0_def, encodeMessage, hkey2, hraw_def,
        PolynomialEncoder.encodedLen, List.append_assoc]
    have hbs3_le : bs3.length ≤ cap := by rw [hbs3_eq, List.length_append]; exact hfit
    have hbs2_le : bs2.length + (encodeRepeatedBytes 3#32 pb.polys).length ≤ cap := by
      simpa [bs3, List.length_append] using hbs3_le
    have hbs1_le : bs1.length + (encodeRepeatedBytes 2#32 pb.pts).length ≤ cap := by
      have : bs1.length + (encodeRepeatedBytes 2#32 pb.pts).length ≤ bs2.length := by simp [bs2]
      omega
    have hbs0_le : bs0.length + (encodeUint32Field 1#32 pb.idx).length ≤ cap := by
      have : bs0.length + (encodeUint32Field 1#32 pb.idx).length ≤ bs1.length := by simp [bs1]
      omega
    sym_open_inv [PolynomialEncoderPBOwn, ProtoPolyEncoderOwn] as ⟨pad, hmsg56, hpad4⟩
    dsimp only [pbToProtoPolyEncoder] at *
    suffices h_at_80 : ∀ {r1 : MachineRegs}, MsgBSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncPolyEncoderAtom.id + 0x80#64)
          (ctx ∗ regsOwn r1 ∗ MsgBStackFrame rb 128 ∗ SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
            SpqrNestedByteVecOwn block (msgPtr + 0x18#64) dq pb.polys ∗
            ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗ ptsTo (msgPtr + 0x34#64) dq pad ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs1) _ by
      step_msgB_u32 1#32, 8#8, pb.idx, bs0, bs1, hbs0_le, hs_l, h_at_80
    intro r1 hs1 hx19_1 hx20_1; dsimp only [MsgBStackFrame]; have hsp1 := hs1.1
    conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 48#64 } by
      cases r1; dsimp at hx19_1 hx20_1 hsp1; subst hx19_1 hx20_1 hsp1; rfl]
    step_msgB_rep_call 2#32, 2#64, pb.pts, bs1, hbs1_le, hs1, hs_rep1
    sep_rw [nestedByteVec_unpack block (msgPtr + 0x18#64) dq pb.polys]
    sym_open_inv [NestedVecRest] as ⟨plCap, plBufPtr, hpl24, hpl_le, hpl63, hplNe, hplAl, hplBd, hplSlBd⟩
    have hoff32 : (msgPtr + 0x18#64) + 8#64 = msgPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have hoff40 : (msgPtr + 0x18#64) + 16#64 = msgPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    rw [hoff32, hoff40]; sym_steps to 0xa8
    have hcs_fields := hs_rep1.2; cases hcs_fields; sym_stack_free
    refine Reaches.mono_post
      (post' := fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 176 ∗
        (SpqrByteVecSliceOwn block plBufPtr dq pb.polys ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs2 ++ encodeRepeatedBytes 3#32 pb.polys) ∗
          ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 plCap) ∗
          ptsToU64 (msgPtr + 0x20#64) dq plBufPtr ∗
          ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 pb.polys.length) ∗
          (if plCap = 0 then emp
           else if dq = .full then
             ptsToUninit (plBufPtr + BitVec.ofNat 64 (pb.polys.length * 24)) ((plCap - pb.polys.length) * 24) ∗
             block plBufPtr (plCap * 24)
           else emp) ∗
          SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
          ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗ ptsTo (msgPtr + 0x34#64) dq pad)) ?_ ?_
    · intro pc'
      apply sepConj_mono_right; apply AtomSep.sepExists_mono; intro rb'
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      rw [← hoff32, ← hoff40, show bs2 ++ encodeRepeatedBytes 3#32 pb.polys =
        bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb from hbs3_eq]
      sep_rw [nestedByteVec_pack_flat block (msgPtr + 0x18#64) plBufPtr dq plCap pb.polys
        hpl24 hpl_le hpl63 hplNe hplAl hplBd]
      have hpb_close : (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
            SpqrNestedByteVecOwn block (msgPtr + 0x18#64) dq pb.polys ∗
            ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗ ptsTo (msgPtr + 0x34#64) dq pad) ⊢
          PolynomialEncoderPBOwn block msgPtr dq pb := by
        unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn; dsimp only [pbToProtoPolyEncoder]
        refine Entails.trans ?_ (sepExists_intro _ pad)
        exact pure_sepConj_intro_left ⟨hmsg56, hpad4⟩ (by sep_perm)
      sep_rw [hpb_close]; sep_perm
    · have hcall_rep2 := ratchet_bytes_encode_repeated_cap_atom_ok (onExit := onExit)
        block 3#32 plBufPtr vecPtr bufPtr dq pb.polys cap bs2 hpl hctx
      have hpure_rep2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#32 ∧
          plBufPtr = plBufPtr ∧ BitVec.ofNat 64 pb.polys.length = BitVec.ofNat 64 pb.polys.length ∧
          vecPtr = vecPtr ∧ 1 ≤ (3#32).toNat ∧ (3#32).toNat < 2 ^ 29 ∧
          plBufPtr.toNat + 24 * pb.polys.length ≤ 2 ^ 64 ∧
          bs2.length + (encodeRepeatedBytes 3#32 pb.polys).length ≤ cap :=
        ⟨rfl, rfl, rfl, rfl, by decide, by decide, hplSlBd, hbs2_le⟩
      sym_call hcall_rep2

theorem msg_enc_proto_poly_encoder_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : ProtoPolynomialEncoder) (cap : Nat) (bs : List (BitVec 8)) {encLenStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (ProtoPolyEncoderOwn block msgPtr dq pb)
        (PolynomialEncoder.encodedLen (protoPolyEncoderToPb pb)) encLenStack))
    (hsn : encLenStack ≤ 128 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyEncoderAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoPolyEncoderOwn block msgPtr dq pb)
        (encodeMessage PolynomialEncoder.encodeRaw 2#32 (protoPolyEncoderToPb pb)) cap bs 176) := by
  cases pb
  exact msg_enc_poly_encoder_cap_atom_ok block msgPtr vecPtr bufPtr dq
    (protoPolyEncoderToPb _) cap bs hpl hctx henc_len hsn

end LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec
