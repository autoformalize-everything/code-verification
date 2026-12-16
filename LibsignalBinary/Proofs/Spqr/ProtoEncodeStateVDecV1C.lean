/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.High.Fuse
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` VDec V2 `V1State` Arms & Switch (`ProtoEncodeStateVDecV1C`)

Verifies all 11 `V1State.InnerState` switch arms (`B89..B286`) and the `B88` `.rodata`
jump-table switch dispatcher `b88_v1_switch_ok` over `pqEncIR` (`ProofLib.VDec.V2`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1C

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  addPState subPState sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint64Field encodeBytesField
  encodeMessage encodeOptMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecJtAtom SpqrByteVecCapOwn uninit_split_at encodeMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice bv64_len_toNat bv64_dst_bound
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  msg_wrap_eq ofNat_add_eq ofNat_add_comm_eq
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  v2_wpOps_load16_u32_slice v2_wpOps_nil_switch
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  PqEncWP PqEncDeps pq_conseq symAddr_jt pq_wpSwitch_of_find
  pq_call_encLen pq_call_varint pq_call_memcpy pq_call_msgFixed
  pack_ex_pure pack_byteVec
  encodeVarint_length_eq encodeKey_1_varint encodeKey_3_lenDelim
  encodeUint64Field_zero encodeUint64Field_ne_zero
  encodeBytesField_zero encodeBytesField_ne_zero
  hw_varint_vdec hi_msg_wrap ls_msg_wrap cs_add_ofNat
  eq_cap_add1 sub_hi_false sub_eq_false_of_lt
  wp_pull_ex wp_pull_pure wp_peek_opt_niche1 wp_peek_vec_head wp_peek_opt_niche2_auth
  wp_peek_optAuth wp_peek_optUcEkSentCt1Recv wp_peek_optUcCt1Sent
  wp_peek_optPolyDec wp_peek_optPolyEnc V1Word0Spec
  b128_polyDec_ok b220_polyDec_ok b261_polyDec_ok b285_polyEnc_ok b286_polyEnc_ok
)
open VDec.IR (Val)

/-! ## 1. Thin Option-Niche Peek Wrappers -/

private theorem wp_peek_optUcHdrSent {Q : SepProp}
    {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderSent)
    (hperm : P ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedHeaderSentPBOwn block p dq) 104 rfl
    (fun u hk' => wp_peek_vec_head p dq u.ek hk') hperm
    (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

private theorem wp_peek_optUcHdrRecv {Q : SepProp}
    {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderReceived)
    (hperm : P ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedHeaderReceivedPBOwn block p dq) 80 rfl
    (fun u hk' => wp_peek_vec_head p dq u.hdr hk') hperm
    (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

private theorem wp_peek_optUcCt1SentEkRecv {Q : SepProp}
    {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1SentEkReceived)
    (hperm : P ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedCt1SentEkReceivedPBOwn block p dq) 128 rfl
    (fun u hk' => wp_peek_vec_head p dq u.es hk') hperm
    (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

private theorem wp_peek_optUcNoHdrRecv {Q : SepProp}
    {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.NoHeaderReceived)
    (hperm : P ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .NE (addPState w 2#64) = opt.isSome →
      ConditionHolds .EQ (addPState w 2#64) = opt.isNone →
      (∀ u, opt = some u → ConditionHolds .EQ (addPState w 1#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche2_auth (block := block) p dq opt
    (OptUnchunkedNoHeaderReceivedPBOwn block p dq)
    (fun u => u.auth) (fun u => ptsToU64 (p + 0x30#64) dq u.epoch)
    (fun _ => p.toNat + 0x38 ≤ 2 ^ 64) rfl (fun _ => rfl) hperm hk

private theorem wp_peek_optUcCt2Sent {Q : SepProp}
    {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct2Sent)
    (hperm : P ⊢ OptUnchunkedCt2SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .NE (addPState w 2#64) = opt.isSome →
      ConditionHolds .EQ (addPState w 2#64) = opt.isNone →
      (∀ u, opt = some u → ConditionHolds .EQ (addPState w 1#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt2SentPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche2_auth (block := block) p dq opt
    (OptUnchunkedCt2SentPBOwn block p dq)
    (fun u => u.auth) (fun u => ptsToU64 (p + 0x30#64) dq u.epoch)
    (fun _ => p.toNat + 0x38 ≤ 2 ^ 64) rfl (fun _ => rfl) hperm hk

/-! ## 2. Shared V1 Arm Combinator Macros -/

/-- Shared 2-poly tail (`OptPolyEncoder` then `OptPolyDecoder` -> `b128_polyDec_ok`)
    used by both `headerSent` (`B113` -> `B115`) and `ct1Sampled` (`B124` -> `B126`). -/
local macro "v1_poly_pair_body"
    bDec:num "," chTy:ident "," chOwn:ident "," chTag:term ","
    baseOff:term "," encOff:term "," decOff:term ","
    ucEnc:term "," ucOptOwn:ident "," sendFld:term "," recvFld:term ","
    haSe:ident "," haRe:ident : tactic => do
  let chEnc := Lean.mkIdent (Lean.Name.str chTy.getId "encodeRaw")
  let onExit := Lean.mkIdent `onExit; let pl := Lean.mkIdent `pl
  let m := Lean.mkIdent `m; let ctx := Lean.mkIdent `ctx; let dq := Lean.mkIdent `dq
  let aSN := Lean.mkIdent `aSN; let deps := Lean.mkIdent `deps; let ab := Lean.mkIdent `ab
  let post := Lean.mkIdent `post; let tailPost := Lean.mkIdent `tailPost
  let selfPtr := Lean.mkIdent `selfPtr; let outVecPtr := Lean.mkIdent `outVecPtr
  let bufPtr := Lean.mkIdent `bufPtr; let cap := Lean.mkIdent `cap
  let curBs := Lean.mkIdent `curBs; let cur1 := Lean.mkIdent `cur1
  let hcur1_len := Lean.mkIdent `hcur1_len; let v := Lean.mkIdent `v
  let Frame := Lean.mkIdent `Frame; let hcp := Lean.mkIdent `hcp
  let henc_msg := Lean.mkIdent `henc_msg; let hraw := Lean.mkIdent `hraw
  let hch_len_eq := Lean.mkIdent `hch_len_eq; let hk := Lean.mkIdent `hk
  `(tactic| (
    set cur2 := $cur1 ++ encodeOptMessage $ucEnc 1#32 ($v).uc
    have hDecBlk :
        PqEncWP (onExit := $onExit) (pl := $pl) $ctx $aSN $ab $post $bDec
          [.i64 $selfPtr, .i64 $outVecPtr]
          ($ucOptOwn ($m).Block ($selfPtr + $baseOff) $dq ($v).uc ∗
            OptPolyEncoderPBOwn ($m).Block ($selfPtr + $encOff) $dq $sendFld ∗
            OptPolyDecoderPBOwn ($m).Block ($selfPtr + $decOff) $dq $recvFld ∗
            SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap
              (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $sendFld) ∗
            $Frame) $tailPost := by
      have hpack_ch : ($ucOptOwn ($m).Block ($selfPtr + $baseOff) $dq ($v).uc ∗
          OptPolyEncoderPBOwn ($m).Block ($selfPtr + $encOff) $dq $sendFld ∗
          OptPolyDecoderPBOwn ($m).Block ($selfPtr + $decOff) $dq $recvFld) ⊢
          $chOwn ($m).Block ($selfPtr + $baseOff) $dq $v := by
        dsimp only [$chOwn:term]; rw [$haSe:term, $haRe:term]
        exact pure_sepConj_intro_left $hcp Entails.rfl
      refine wp_peek_optPolyDec ($selfPtr + $decOff) $dq $recvFld
        (by sep_frame; exact Entails.rfl) fun _ _ heqDec _ hdecRep => ?_
      pq_enter; pq_steps
      cases hdec : $recvFld with
      | none =>
        rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
        rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        pq_sep_rw [hdecRep]
        have heq_bs : cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $sendFld =
            $curBs ++ encodeMessage $chEnc $chTag $v := by
          rw [$henc_msg:term]; dsimp only [cur2, $cur1:term]
          have ht : $chEnc $v =
              encodeOptMessage $ucEnc 1#32 ($v).uc ++
                encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $sendFld := by
            rw [$hraw:term, hdec]; simp only [encodeOptMessage, List.append_nil]
          rw [← $hch_len_eq, ht]; simp only [List.append_assoc]
        rw [heq_bs]; pq_sep_rw [hpack_ch]; exact pq_conseq (by sep_perm) $hk
      | some d =>
        rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
        rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        rw [hdec] at hdecRep; pq_sep_rw [hdecRep]; dsimp only [OptPolyDecoderPBOwn]
        pq_enter
        refine pq_conseq (P' := PolynomialDecoderPBOwn ($m).Block ($selfPtr + $decOff) $dq d ∗
            SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap
              (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $sendFld) ∗
            ($ucOptOwn ($m).Block ($selfPtr + $baseOff) $dq ($v).uc ∗
              OptPolyEncoderPBOwn ($m).Block ($selfPtr + $encOff) $dq $sendFld ∗ $Frame))
          (by sep_perm) (b128_polyDec_ok $deps ?_ ?_)
        · have hle : ($cur1).length + ($chEnc $v).length ≤ $cap := by
            rw [$hcur1_len:term, ← $hch_len_eq]; omega
          rw [$hraw:term, hdec] at hle
          simp only [cur2, encodeOptMessage, List.length_append] at hle ⊢; omega
        have heq_bs : (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $sendFld) ++
            encodeMessage PolynomialDecoder.encodeRaw 3#32 d =
            $curBs ++ encodeMessage $chEnc $chTag $v := by
          rw [$henc_msg:term]; dsimp only [cur2, $cur1:term]
          have ht : $chEnc $v =
              encodeOptMessage $ucEnc 1#32 ($v).uc ++
                encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $sendFld ++
                encodeMessage PolynomialDecoder.encodeRaw 3#32 d := by
            rw [$hraw:term, hdec]; rfl
          rw [← $hch_len_eq, ht]; simp only [List.append_assoc]
        rw [heq_bs]
        have hpack_d : ($ucOptOwn ($m).Block ($selfPtr + $baseOff) $dq ($v).uc ∗
            OptPolyEncoderPBOwn ($m).Block ($selfPtr + $encOff) $dq $sendFld ∗
            PolynomialDecoderPBOwn ($m).Block ($selfPtr + $decOff) $dq d) ⊢
            $chOwn ($m).Block ($selfPtr + $baseOff) $dq $v := by
          rw [hdec] at hpack_ch; exact hpack_ch
        pq_sep_rw [hpack_d]; exact pq_conseq (by sep_perm) $hk
    refine wp_peek_optPolyEnc ($selfPtr + $encOff) $dq $sendFld
      (by sep_frame; exact Entails.rfl) fun _ _ heqEnc _ hencRep => ?_
    pq_enter; pq_steps
    cases henc : $sendFld with
    | none =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [henc] at hencRep; pq_sep_rw [hencRep]
      rw [henc] at hDecBlk; simp only [encodeOptMessage, List.append_nil] at hDecBlk
      exact pq_conseq (by sep_perm) hDecBlk
    | some e =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [henc] at hencRep; pq_sep_rw [hencRep]; dsimp only [OptPolyEncoderPBOwn]
      pq_enter
      pq_call_fix (($deps).fnSpec_polyEnc ($selfPtr + $encOff) ($ab 0 + 12#64) $bufPtr e $cap cur2)
      · pq_steps
        rw [henc] at hDecBlk; dsimp only [encodeOptMessage, OptPolyEncoderPBOwn] at hDecBlk
        exact pq_conseq (by sep_perm) hDecBlk
      · exact ⟨rfl, rfl, by
          have : ($cur1).length + ($chEnc $v).length ≤ $cap := by
            rw [$hcur1_len:term, ← $hch_len_eq]; omega
          rw [$hraw:term, henc] at this
          simp only [cur2, encodeOptMessage, List.length_append] at this ⊢; omega⟩))

/-- Shared `v.uc` inlined header (`0x0a` + `encLen` + `varint` -> `curU` + `huc_fit`). -/
local macro "v1_inl_uc_open"
    ucTy:ident "," ucOptOwn:ident "," ucOff:term "," ucEncFn:ident "," body:tactic : tactic => do
  let ucEnc := Lean.mkIdent (Lean.Name.str ucTy.getId "encodeRaw")
  let ucLenFn := Lean.mkIdent (Lean.Name.str ucTy.getId "encodedLen")
  let deps := Lean.mkIdent `deps; let ab := Lean.mkIdent `ab
  let selfPtr := Lean.mkIdent `selfPtr; let bufPtr := Lean.mkIdent `bufPtr
  let cap := Lean.mkIdent `cap; let hvf := Lean.mkIdent `hvf
  let ucLen := Lean.mkIdent `ucLen; let cur1 := Lean.mkIdent `cur1
  let huc := Lean.mkIdent `huc; let u := Lean.mkIdent `u
  let curU := Lean.mkIdent `curU; let hu_len_eq := Lean.mkIdent `hu_len_eq
  let huc_fit := Lean.mkIdent `huc_fit
  `(tactic| (
    have hul_eq : $ucLen = 1 + varintLen (BitVec.ofNat 64 ($ucLenFn $u)) +
        $ucLenFn $u := by
      simp only [$ucLen:term, $huc:term, encodeOptMessage]
      exact encodeMessage_length $ucEnc 1#32 $u ⟨by decide, by decide⟩
    dsimp only [$ucOptOwn:term]
    open_vec_push $bufPtr $cap $hvf $cur1
    pq_enter; pq_steps
    close_vec_byte $cur1, 0x0a#8, $hvf
    pq_call_enc (($deps).$ucEncFn ($selfPtr + $ucOff) $u)
    · pq_steps
      pq_call_var $deps, (BitVec.ofNat 64 ($ucLenFn $u)),
        ($ab 0 + 12#64), $bufPtr, $cap, ($cur1 ++ [0x0a#8])
      · let $curU := ($cur1 ++ [0x0a#8]) ++
          encodeVarint (BitVec.ofNat 64 ($ucLenFn $u))
        have hcurU_len : ($curU).length = ($cur1).length + 1 +
            varintLen (BitVec.ofNat 64 ($ucLenFn $u)) := by
          simp only [$curU:term, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have $hu_len_eq : ($ucEnc $u).length = $ucLenFn $u := rfl
        have $huc_fit : ($cur1 ++ encodeMessage $ucEnc 1#32 $u).length ≤ $cap := by
          (rw [List.length_append,
            show (encodeMessage $ucEnc 1#32 $u).length = $ucLen by
              simp [$ucLen:term, $huc:term, encodeOptMessage]]; omega)
        $body
      · exact ⟨rfl, rfl, by
          simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    · exact ⟨rfl, by omega⟩))

/-! ## 3. Non-1-Poly Arms (`keysUnsampled`, `headerSent`, `ct1Sampled`) -/

private theorem arm_keysUnsampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.KeysUnsampled) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 89
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) ++
        V1State.Chunked.KeysUnsampled.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v ⟨by decide, by decide⟩
  dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn] at hk ⊢
  cases huc : v.uc with
  | none =>
    rw [huc] at hk
    have hraw : V1State.Chunked.KeysUnsampled.encodeRaw v = [] := by
      unfold V1State.Chunked.KeysUnsampled.encodeRaw; rw [huc]; rfl
    have henc0 : encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v = [0x0a#8, 0x00#8] := by
      rw [henc_msg, hraw]; decide
    rw [henc0] at hfit hk
    have hfit2 : curBs.length + 2 ≤ cap := by simpa using hfit
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => ?_
    open_vec_push bufPtr cap hvf curBs
    pq_enter; pq_steps
    rw [show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x0a#8, hvf
    pq_sep_rw [spqrByteVecCapOwn_drop_pure cap (curBs ++ [0x0a#8]) (by omega)]
    pq_sep_rw [uninit_split_at bufPtr (curBs ++ [0x0a#8]).length 1 cap
      (by simp only [List.length_append, List.length_singleton]; omega) hvf.2.2.2]
    pq_enter; pq_steps
    have h1eq : BitVec.ofNat 64 curBs.length + 1#64 = BitVec.ofNat 64 (curBs ++ [0x0a#8]).length := by
      simp only [List.length_append, List.length_singleton]; exact ofNat_add_eq curBs.length 1
    rw [h1eq, sub_eq_false_of_lt (by simp only [List.length_append, List.length_singleton]; omega) hvf.2.1]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    pq_enter; pq_steps
    close_vec_byte (curBs ++ [0x0a#8]), 0x00#8, hvf
    pq_sep_rw [show (ptsToU64 (selfPtr + 0x88#64) dq nicheMinus2Word ∗
        ptsTo ((selfPtr + 0x88#64) + 8#64) dq tail) ⊢
        ∃ₛ x, ⌜(selfPtr + 0x88#64).toNat + 56 ≤ 2 ^ 64 ∧ x.length = 48⌝ ∗
          ptsToU64 (selfPtr + 0x88#64) dq nicheMinus2Word ∗
          ptsTo ((selfPtr + 0x88#64) + 8#64) dq x from pack_ex_pure tail hp Entails.rfl]
    exact pq_conseq (by simp only [List.append_assoc]; sep_perm) hk
  | some u =>
    rw [huc] at hk; dsimp only at hk
    have hraw : V1State.Chunked.KeysUnsampled.encodeRaw v =
        encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u := by
      unfold V1State.Chunked.KeysUnsampled.encodeRaw; rw [huc]; rfl
    have hulen := encodeMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u ⟨by decide, by decide⟩
    have hu_len_eq : (V1State.Unchunked.KeysUnsampled.encodeRaw u).length =
        V1State.Unchunked.KeysUnsampled.encodedLen u := rfl
    have hraw_len : (V1State.Chunked.KeysUnsampled.encodeRaw v).length =
        1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
          V1State.Unchunked.KeysUnsampled.encodedLen u := by rw [hraw, hulen, hu_len_eq]
    have hcap63 := hvf.2.1
    dsimp only [UnchunkedKeysUnsampledPBOwn]
    refine wp_pull_pure fun hup => ?_
    refine wp_peek_optAuth (selfPtr + 0x88#64) dq u.auth (by sep_frame; exact Entails.rfl)
      fun w0 arest heq1 _ hne2 harep => ?_
    open_vec_push bufPtr cap hvf curBs
    pq_enter; pq_steps
    rw [hne2]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x0a#8, hvf
    have hrepackU : (ptsToU64 (selfPtr + 0x88#64) dq w0 ∗ arest ∗
        ptsToU64 ((selfPtr + 0x88#64) + 0x30#64) dq u.epoch) ⊢
        UnchunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq u := by
      dsimp only [UnchunkedKeysUnsampledPBOwn]
      exact pure_sepConj_intro_left hup
        (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x88#64) dq w0 ∗ arest) ∗ _)
          (sepConj_mono_left _ harep))
    pq_sep_rw [hrepackU]; pq_enter
    pq_call_enc (deps.fnSpec_encLen_15 (selfPtr + 0x88#64) u)
    · pq_steps
      rw [hw_varint_vdec, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [msg_wrap_eq, ← hraw_len]; pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length),
        (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x0a#8])
      · set cur1 := (curBs ++ [0x0a#8]) ++
          encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 +
            varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        pq_sep_rw [spqrByteVecCapOwn_drop_pure cap cur1 (by omega)]
        pq_sep_rw [uninit_split_at bufPtr cur1.length 1 cap (by omega) hvf.2.2.2]
        pq_steps; rw [sub_eq_false_of_lt (by omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        pq_enter; pq_steps; close_vec_byte cur1, 0x0a#8, hvf
        pq_call_enc (deps.fnSpec_encLen_15 (selfPtr + 0x88#64) u)
        · pq_steps
          pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)),
            (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
          · set cur2 := (cur1 ++ [0x0a#8]) ++
              encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u))
            have hcur2_len : cur2.length = cur1.length + 1 +
                varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) := by
              simp only [cur2, List.length_append, List.length_singleton, encodeVarint_length_eq]
            have hu_enc : V1State.Unchunked.KeysUnsampled.encodeRaw u =
                encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := rfl
            have hfull_eq : curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v =
                cur2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := by
              rw [henc_msg]; dsimp only [cur2, cur1]
              have htail : V1State.Chunked.KeysUnsampled.encodeRaw v =
                  [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) ++
                    (encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) := by
                rw [hraw]; unfold encodeMessage; dsimp only
                rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
              simp only [List.append_assoc]; congr 1; congr 1; rw [htail]; simp only [List.append_assoc]
            dsimp only [UnchunkedKeysUnsampledPBOwn]; pq_pure_left hup2
            have ha_ep : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha_ep]
            have h152 : ∀ (cur3 : List (BitVec 8)),
                cur3 = cur2 ++ encodeUint64Field 1#32 u.epoch →
                PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 152
                  [.i64 w0, .i64 outVecPtr, .i64 selfPtr]
                  (OptProtoAuthenticatorOwn m.Block (selfPtr + 0x88#64) dq u.auth ∗
                    ptsToU64 (selfPtr + 0xb8#64) dq u.epoch ∗
                    SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap cur3 ∗ Frame) tailPost := by
              intro cur3 hcur3
              have hrep_fin : (OptProtoAuthenticatorOwn m.Block (selfPtr + 0x88#64) dq u.auth ∗
                  ptsToU64 (selfPtr + 0xb8#64) dq u.epoch) ⊢
                  UnchunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq u := by
                dsimp only [UnchunkedKeysUnsampledPBOwn]; rw [ha_ep]
                exact pure_sepConj_intro_left hup2 Entails.rfl
              pq_enter
              cases hauth : u.auth with
              | none =>
                rw [hauth] at heq1 hfull_eq; dsimp only [Option.isNone] at heq1
                rw [heq1]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                dsimp only [encodeOptMessage] at hfull_eq; rw [List.append_nil] at hfull_eq
                rw [hcur3, ← hfull_eq]; rw [hauth] at hrep_fin; pq_sep_rw [hrep_fin]
                exact pq_conseq (by sep_perm) hk
              | some a =>
                rw [hauth] at heq1 hfull_eq; dsimp only [Option.isNone] at heq1
                rw [heq1]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                dsimp only [OptProtoAuthenticatorOwn]; pq_enter
                pq_call_fix (deps.fnSpec_auth (selfPtr + 0x88#64) (ab 0 + 12#64) bufPtr a cap cur3)
                · pq_steps
                  rw [show cur3 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a =
                      curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v by
                    rw [hcur3, hfull_eq]; rfl]
                  rw [hauth] at hrep_fin; dsimp only [OptProtoAuthenticatorOwn] at hrep_fin
                  pq_sep_rw [hrep_fin]; exact pq_conseq (by sep_perm) hk
                · exact ⟨rfl, rfl, by
                    have : (curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v).length ≤ cap := by
                      rw [List.length_append]; omega
                    rw [hfull_eq, ← hcur3] at this
                    simp only [encodeOptMessage, List.length_append] at this; omega⟩
            have hfitEp : cur2.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
              have : (curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v).length ≤ cap := by
                rw [List.length_append]; omega
              rw [hfull_eq] at this; simp only [List.length_append] at this; omega
            step_u64_field deps ab bufPtr cap hvf 1#32, 0x08#8, u.epoch, cur2, skip, hfitEp, h152
          · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
        · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    · exact ⟨rfl, by omega⟩

private theorem arm_headerSent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.HeaderSent) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 101
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v =
      [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodeRaw v).length) ++
        V1State.Chunked.HeaderSent.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 3#32 .lengthDelimited = [0x1a#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.HeaderSent.encodeRaw 3#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.HeaderSent.encodeRaw v =
      encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 := rfl
  have hch_len_eq : (V1State.Chunked.HeaderSent.encodeRaw v).length =
      V1State.Chunked.HeaderSent.encodedLen v := rfl
  have hcap63 := hvf.2.1
  open_vec_push bufPtr cap hvf curBs; pq_enter; pq_steps
  close_vec_byte curBs, 0x1a#8, hvf
  pq_call_enc (deps.fnSpec_encLen_24 (selfPtr + 0x88#64) v)
  · pq_steps
    pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)),
      (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x1a#8])
    · set cur1 := (curBs ++ [0x1a#8]) ++
        encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v))
      have hcur1_len : cur1.length = curBs.length + 1 +
          varintLen (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)) := by
        simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
      dsimp only [ChunkedHeaderSentPBOwn]; pq_pure_left hcp
      have ha_se : (selfPtr + 0x88#64) + 0x50#64 = selfPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
      have ha_rc : (selfPtr + 0x88#64) + 0x88#64 = selfPtr + 0x110#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_se, ha_rc]
      have hb113 :
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 113
            [.i64 selfPtr, .i64 outVecPtr]
            (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                (cur1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc) ∗ Frame)
            tailPost := by
        v1_poly_pair_body 115, V1State.Chunked.HeaderSent, ChunkedHeaderSentPBOwn, 3#32,
          0x88#64, 0xd8#64, 0x110#64, V1State.Unchunked.EkSent.encodeRaw, OptUnchunkedEkSentPBOwn,
          v.sendingEk, v.receivingCt1, ha_se, ha_rc
      cases huc : v.uc with
      | none =>
        dsimp only [OptUnchunkedEkSentPBOwn]; pq_exists tailU; pq_pure_left hpU; pq_steps
        rw [show ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true by decide]
        refine ⟨fun _ => ?_, Bool.noConfusion⟩
        pq_sep_rw [show (ptsToU64 (selfPtr + 0x88#64) dq vecNoneNicheWord ∗
            ptsTo ((selfPtr + 0x88#64) + 8#64) dq tailU) ⊢
            OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq none by
          dsimp only [OptUnchunkedEkSentPBOwn]; exact pack_ex_pure tailU hpU Entails.rfl]
        rw [huc] at hb113; simp only [encodeOptMessage, List.append_nil] at hb113
        exact pq_conseq (by sep_perm) hb113
      | some u =>
        dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; pq_pure_left hpU
        have huc_fit : cur1.length + (encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
          have : cur1.length + (V1State.Chunked.HeaderSent.encodeRaw v).length ≤ cap := by
            rw [hcur1_len, ← hch_len_eq]; omega
          rw [hraw, huc] at this; simp only [encodeOptMessage, List.length_append] at this; omega
        have hu_mlen := encodeMessage_length V1State.Unchunked.EkSent.encodeRaw 1#32 u ⟨by decide, by decide⟩
        have hu_len_eq : (V1State.Unchunked.EkSent.encodeRaw u).length = V1State.Unchunked.EkSent.encodedLen u := rfl
        have hu_enc : V1State.Unchunked.EkSent.encodeRaw u =
            encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
              encodeBytesField 3#32 u.dk := rfl
        dsimp only [SpqrByteVecOwn]; pq_exists dCap; pq_exists dkBuf; pq_pure_left hdkP; pq_steps
        rw [eq_cap_add1 hdkP.2.2.1]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        pq_sep_rw [pack_byteVec (block := m.Block) (dq := dq) hdkP]
        pq_sep_rw [show (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗
            OptProtoAuthenticatorOwn m.Block ((selfPtr + 0x88#64) + 0x18#64) dq u.auth ∗
            ptsToU64 ((selfPtr + 0x88#64) + 0x48#64) dq u.epoch) ⊢
            UnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq u from pure_sepConj_intro_left hpU Entails.rfl]
        open_vec_push bufPtr cap hvf cur1; pq_enter; pq_steps; close_vec_byte cur1, 0x0a#8, hvf
        pq_call_enc (deps.fnSpec_encLen_25 (selfPtr + 0x88#64) u)
        · pq_steps
          pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)),
            (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
          · set curU := (cur1 ++ [0x0a#8]) ++
              encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u))
            have hcurU_len : curU.length = cur1.length + 1 +
                varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)) := by
              simp only [curU, List.length_append, List.length_singleton, encodeVarint_length_eq]
            have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u =
                curU ++ encodeUint64Field 1#32 u.epoch ++
                  encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                  encodeBytesField 3#32 u.dk := by
              unfold encodeMessage; dsimp only
              rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
              simp only [curU, List.append_assoc]
            dsimp only [UnchunkedEkSentPBOwn]; pq_pure_left hpU2
            have ha_au : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
            have ha_ep : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha_au, ha_ep]
            have hrepackU_fin : (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗
                OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                ptsToU64 (selfPtr + 0xd0#64) dq u.epoch) ⊢
                OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
              dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; rw [ha_au, ha_ep]
              exact pure_sepConj_intro_left hpU2 Entails.rfl
            have hb109 : ∀ (curB : List (BitVec 8)),
                curB = curU ++ encodeUint64Field 1#32 u.epoch ++
                  encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
                PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 109
                  [.i64 selfPtr, .i64 outVecPtr]
                  (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗
                    OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                    ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
                    OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
                    OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
                    SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curB ∗ Frame) tailPost := by
              intro curB hcurB
              have hfitB : curB.length + (encodeBytesField 3#32 u.dk).length ≤ cap := by
                have : (cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
                  rw [List.length_append]; omega
                rw [huc_msg_eq, ← hcurB, List.length_append] at this; exact this
              step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
                (selfPtr + 0x88#64), (selfPtr + 0x90#64), (selfPtr + 0x98#64),
                u.dk, 3#32, 0x1a#8, curB, hfitB,
                (pq_sep_rw [hrepackU_fin]; rw [huc] at hb113; dsimp only [encodeOptMessage] at hb113
                 rw [huc_msg_eq, ← hcurB, hnil, encodeBytesField_zero, List.append_nil] at hb113
                 exact pq_conseq (by sep_perm) hb113),
                (pq_sep_rw [hrepackU_fin]; rw [huc] at hb113; dsimp only [encodeOptMessage] at hb113
                 rw [huc_msg_eq, ← hcurB] at hb113; exact pq_conseq (by sep_perm) hb113)
            have hb107 : ∀ (curA : List (BitVec 8)),
                curA = curU ++ encodeUint64Field 1#32 u.epoch →
                PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 107
                  [.i64 selfPtr, .i64 outVecPtr]
                  (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗
                    OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                    ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
                    OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
                    OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
                    SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
              intro curA hcurA
              have hfitA : curA.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
                have : (cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
                  rw [List.length_append]; omega
                rw [huc_msg_eq, ← hcurA] at this; simp only [List.length_append] at this; omega
              step_opt_auth deps dq ab bufPtr cap hauth a (selfPtr + 0xa0#64), u.auth, curA, hfitA,
                (exact pq_conseq (by sep_perm) (hb109 curA (by rw [hcurA, hauth]; simp [encodeOptMessage]))),
                (have hnext := hb109 (curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) (by rw [hcurA, hauth]; rfl)
                 rw [hauth] at hnext; dsimp only [OptProtoAuthenticatorOwn] at hnext
                 exact pq_conseq (by sep_perm) hnext)
            have hfitEp : curU.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
              have : (cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
                rw [List.length_append]; omega
              rw [huc_msg_eq] at this; simp only [List.length_append] at this; omega
            step_u64_field deps ab bufPtr cap hvf 1#32, 0x08#8, u.epoch, curU, skip, hfitEp, hb107
          · exact ⟨rfl, rfl, by
              simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, ← hu_len_eq]; omega⟩
        · exact ⟨rfl, by omega⟩
    · exact ⟨rfl, rfl, by
        simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, ← hch_len_eq]; omega⟩
  · exact ⟨rfl, by rw [← hch_len_eq]; omega⟩

private theorem arm_ct1Sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr w0 : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.Ct1Sampled) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (heqUc : ConditionHolds .EQ (addPState w0 1#64) = v.uc.isNone)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 121
      [.i64 (selfPtr + 0x80#64), .i64 w0, .i64 selfPtr, .i64 outVecPtr]
      (ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v =
      [0x42#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodeRaw v).length) ++
        V1State.Chunked.Ct1Sampled.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 8#32 .lengthDelimited = [0x42#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.Ct1Sampled.encodeRaw v =
      encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk := rfl
  have hch_len_eq : (V1State.Chunked.Ct1Sampled.encodeRaw v).length =
      V1State.Chunked.Ct1Sampled.encodedLen v := rfl
  open_vec_push bufPtr cap hvf curBs; pq_enter; pq_steps
  close_vec_byte curBs, 0x42#8, hvf
  pq_call_enc (deps.fnSpec_encLen_20 (selfPtr + 0x80#64) v)
  · pq_steps
    pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)),
      (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x42#8])
    · set cur1 := (curBs ++ [0x42#8]) ++
        encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v))
      have hcur1_len : cur1.length = curBs.length + 1 +
          varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)) := by
        simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
      dsimp only [ChunkedCt1SampledPBOwn]; pq_pure_left hcp
      have ha_se : (selfPtr + 0x80#64) + 0x80#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
      have ha_re : (selfPtr + 0x80#64) + 0xb8#64 = selfPtr + 0x138#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_se, ha_re]
      have hb124 :
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 124
            [.i64 selfPtr, .i64 outVecPtr]
            (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0x138#64) dq v.receivingEk ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ∗ Frame)
            tailPost := by
        v1_poly_pair_body 126, V1State.Chunked.Ct1Sampled, ChunkedCt1SampledPBOwn, 8#32,
          0x80#64, 0x100#64, 0x138#64, V1State.Unchunked.Ct1Sent.encodeRaw, OptUnchunkedCt1SentPBOwn,
          v.sendingCt1, v.receivingEk, ha_se, ha_re
      pq_steps
      cases huc : v.uc with
      | none =>
        rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
        rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [huc] at hb124; simp only [encodeOptMessage, List.append_nil] at hb124
        exact pq_conseq (by sep_perm) hb124
      | some u =>
        rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
        rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        dsimp only [OptUnchunkedCt1SentPBOwn]; pq_enter
        pq_call_fix (deps.fnSpec_ucCt1Sent (selfPtr + 0x80#64) (ab 0 + 12#64) bufPtr u cap cur1)
        · pq_steps
          rw [huc] at hb124; dsimp only [encodeOptMessage, OptUnchunkedCt1SentPBOwn] at hb124
          exact pq_conseq (by sep_perm) hb124
        · exact ⟨rfl, rfl, by
            have : cur1.length + (V1State.Chunked.Ct1Sampled.encodeRaw v).length ≤ cap := by
              rw [hcur1_len, ← hch_len_eq]; omega
            rw [hraw, huc] at this; simp only [encodeOptMessage, List.length_append] at this; omega⟩
    · exact ⟨rfl, rfl, by
        simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, ← hch_len_eq]; omega⟩
  · exact ⟨rfl, by rw [← hch_len_eq]; omega⟩

/-! ## 4. Unified 1-Poly Arms (`3` Direct-UC + `5` Inlined-UC) -/

/-- Unified generator for all 8 single-poly `V1State` arms (`3` direct-call + `5` inlined-UC). -/
local macro "def_v1_one_poly_arm"
    armNm:ident "," bEntry:num "," chTy:ident "," chOwn:ident "," chTag:term "," chTagB:term ","
    ucTy:ident "," ucOptOwn:ident "," ucOff:term "," ucPeek:ident "," ucEncFn:ident ","
    isNiche2:num "," relOff:term "," relTgt:term ","
    polyTy:ident "," polyOwn:ident "," polyOptOwn:ident "," polyFld:ident "," polyOff:term ","
    polyTag:term "," polyPeek:ident "," polyEncFn:ident ","
    bMid:num "," midArgs:term "," bSum:num "," sumArgs:term "," bTail:num "," tailArgs:term ","
    isNePoly:num "," polyTailTac:tactic "," ucSomeTac:tactic : command => do
  let chEnc := Lean.mkIdent (Lean.Name.str chTy.getId "encodeRaw")
  let ucEnc := Lean.mkIdent (Lean.Name.str ucTy.getId "encodeRaw")
  let ucLenFn := Lean.mkIdent (Lean.Name.str ucTy.getId "encodedLen")
  let polyEnc := Lean.mkIdent (Lean.Name.str polyTy.getId "encodeRaw")
  let polyLenFn := Lean.mkIdent (Lean.Name.str polyTy.getId "encodedLen")
  let onExit := Lean.mkIdent `onExit; let pl := Lean.mkIdent `pl
  let m := Lean.mkIdent `m; let ctx := Lean.mkIdent `ctx; let dq := Lean.mkIdent `dq
  let aSN := Lean.mkIdent `aSN; let deps := Lean.mkIdent `deps; let ab := Lean.mkIdent `ab
  let post := Lean.mkIdent `post; let tailPost := Lean.mkIdent `tailPost
  let selfPtr := Lean.mkIdent `selfPtr; let outVecPtr := Lean.mkIdent `outVecPtr
  let bufPtr := Lean.mkIdent `bufPtr; let cap := Lean.mkIdent `cap
  let curBs := Lean.mkIdent `curBs; let v := Lean.mkIdent `v; let Frame := Lean.mkIdent `Frame
  let hvf := Lean.mkIdent `hvf; let hcap63 := Lean.mkIdent `hcap63
  let ucLen := Lean.mkIdent `ucLen; let polyLen := Lean.mkIdent `polyLen
  let wUc := Lean.mkIdent `wUc; let wP := Lean.mkIdent `wP
  let heq1Auth := Lean.mkIdent `heq1Auth; let cur1 := Lean.mkIdent `cur1
  let huc := Lean.mkIdent `huc; let u := Lean.mkIdent `u; let hbTail := Lean.mkIdent `hbTail
  let hne2Uc := Lean.mkIdent `hne2Uc; let heq2Uc := Lean.mkIdent `heq2Uc
  let heqUc := Lean.mkIdent `heqUc; let hucRep := Lean.mkIdent `hucRep
  let heqP := Lean.mkIdent `heqP; let hneP := Lean.mkIdent `hneP
  let hPBr := if isNePoly.getNat == 1 then hneP else heqP
  let hUcBr := if isNiche2.getNat == 1 then heq2Uc else heqUc
  let ucIntro ← if isNiche2.getNat == 1 then
      `(tactic| intro $wUc _ $hne2Uc $heq2Uc $heq1Auth $hucRep)
    else
      `(tactic| intro $wUc _ $heqUc $hucRep)
  let noneRefP ← if isNePoly.getNat == 1 then
      `(tactic| refine ⟨Bool.noConfusion, fun _ => ?_⟩)
    else
      `(tactic| refine ⟨fun _ => ?_, Bool.noConfusion⟩)
  let noneEnterP ← if isNePoly.getNat == 1 then
      `(tactic| pq_enter)
    else
      `(tactic| skip)
  let someRefP ← if isNePoly.getNat == 1 then
      `(tactic| refine ⟨fun _ => ?_, Bool.noConfusion⟩)
    else
      `(tactic| refine ⟨Bool.noConfusion, fun _ => ?_⟩)
  let noneBrU ← if isNiche2.getNat == 1 then
      `(tactic| (rw [huc_] at $hne2Uc:ident; dsimp only [Option.isSome] at $hne2Uc:ident; rw [$hne2Uc:term]
                 refine ⟨Bool.noConfusion, fun _ => ?_⟩))
    else
      `(tactic| (rw [huc_] at $heqUc:ident; dsimp only [Option.isNone] at $heqUc:ident; rw [$heqUc:term]
                 refine ⟨fun _ => ?_, Bool.noConfusion⟩))
  let someBrU ← if isNiche2.getNat == 1 then
      `(tactic| (rw [huc_] at $hne2Uc:ident; dsimp only [Option.isSome] at $hne2Uc:ident; rw [$hne2Uc:term]
                 refine ⟨fun _ => ?_, Bool.noConfusion⟩))
    else
      `(tactic| (rw [huc_] at $heqUc:ident; dsimp only [Option.isNone] at $heqUc:ident; rw [$heqUc:term]
                 refine ⟨Bool.noConfusion, fun _ => ?_⟩))
  let wrapTacU ← if isNiche2.getNat == 1 then
      `(tactic| (rw [hw_varint_vdec, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩))
    else
      `(tactic| (rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩))
  `(private theorem $armNm {$onExit : ProcessOutcome → Prop} {$pl : LinkPlacement}
        {$m : MallocngIface $onExit $pl} {$ctx : SepProp} [SepPersistent $ctx]
        {$dq : Dfrac} {pa sa $aSN : Nat} ($deps : PqEncDeps $m $ctx $dq pa sa $aSN)
        {$ab : Nat → BitVec 64} {$post $tailPost : List Val → SepProp}
        {$selfPtr $outVecPtr $bufPtr : BitVec 64} {$cap : Nat} {$curBs : List (BitVec 8)}
        ($v : $chTy) {$Frame : SepProp}
        ($hvf : VecCapFacts ($ab 0 + 12#64) $bufPtr $cap)
        (hfit : ($curBs).length + (encodeMessage $chEnc $chTag $v).length ≤ $cap)
        (hk : PqEncWP (onExit := $onExit) (pl := $pl) $ctx $aSN $ab $post 87 [.i64 $outVecPtr]
          ($chOwn ($m).Block ($selfPtr + 0x88#64) $dq $v ∗
            SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap
              ($curBs ++ encodeMessage $chEnc $chTag $v) ∗ $Frame)
          $tailPost) :
        PqEncWP (onExit := $onExit) (pl := $pl) $ctx $aSN $ab $post $bEntry
          [.i64 $selfPtr, .i64 $outVecPtr]
          ($chOwn ($m).Block ($selfPtr + 0x88#64) $dq $v ∗
            SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap $curBs ∗ $Frame) $tailPost := by
      have henc_msg : encodeMessage $chEnc $chTag $v =
          [$chTagB] ++ encodeVarint (BitVec.ofNat 64 ($chEnc $v).length) ++
            $chEnc $v := by
        unfold encodeMessage; rw [show encodeKey $chTag .lengthDelimited = [$chTagB] by decide]
      have hmlen := encodeMessage_length $chEnc $chTag $v ⟨by decide, by decide⟩
      have hraw : $chEnc $v =
          encodeOptMessage $ucEnc 1#32 ($v).uc ++
            encodeOptMessage $polyEnc $polyTag ($v).$polyFld := rfl
      let $ucLen := (encodeOptMessage $ucEnc 1#32 ($v).uc).length
      let $polyLen := (encodeOptMessage $polyEnc $polyTag ($v).$polyFld).length
      have hraw_len : ($chEnc $v).length = $ucLen + $polyLen := by
        rw [hraw, List.length_append]
      have $hcap63 := ($hvf).2.1
      dsimp only [$chOwn:term]; pq_pure_left hcp
      have ha_rel : ($selfPtr + 0x88#64) + $relOff = $selfPtr + $relTgt := by
        rw [BitVec.add_assoc]; rfl
      rw [ha_rel]
      refine $ucPeek ($selfPtr + $ucOff) $dq ($v).uc (by sep_frame; exact Entails.rfl) ?_
      $ucIntro
      open_vec_push $bufPtr $cap $hvf $curBs; pq_enter; pq_steps
      have hbMid :
          PqEncWP (onExit := $onExit) (pl := $pl) $ctx $aSN $ab $post $bMid $midArgs
            ($ucOptOwn ($m).Block ($selfPtr + $ucOff) $dq ($v).uc ∗
              $polyOptOwn ($m).Block ($selfPtr + $polyOff) $dq ($v).$polyFld ∗
              SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap ($curBs ++ [$chTagB]) ∗ $Frame)
            $tailPost := by
        refine $polyPeek ($selfPtr + $polyOff) $dq ($v).$polyFld (by sep_frame; exact Entails.rfl)
          fun $wP _ $heqP $hneP hpRep => ?_
        have hbSum :
            PqEncWP (onExit := $onExit) (pl := $pl) $ctx $aSN $ab $post $bSum $sumArgs
              ($ucOptOwn ($m).Block ($selfPtr + $ucOff) $dq ($v).uc ∗
                $polyOptOwn ($m).Block ($selfPtr + $polyOff) $dq ($v).$polyFld ∗
                SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap ($curBs ++ [$chTagB]) ∗ $Frame)
              $tailPost := by
          pq_enter; rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          rw [ofNat_add_comm_eq, ← hraw_len]; pq_enter
          pq_call_var $deps, (BitVec.ofNat 64 ($chEnc $v).length),
            ($ab 0 + 12#64), $bufPtr, $cap, ($curBs ++ [$chTagB])
          · let $cur1 := ($curBs ++ [$chTagB]) ++
              encodeVarint (BitVec.ofNat 64 ($chEnc $v).length)
            have hcur1_len : ($cur1).length = ($curBs).length + 1 +
                varintLen (BitVec.ofNat 64 ($chEnc $v).length) := by
              simp only [$cur1:term, List.length_append, List.length_singleton, encodeVarint_length_eq]
            have $hbTail :
                PqEncWP (onExit := $onExit) (pl := $pl) $ctx $aSN $ab $post $bTail $tailArgs
                  ($ucOptOwn ($m).Block ($selfPtr + $ucOff) $dq ($v).uc ∗
                    $polyOptOwn ($m).Block ($selfPtr + $polyOff) $dq ($v).$polyFld ∗
                    SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap
                      ($cur1 ++ encodeOptMessage $ucEnc 1#32 ($v).uc) ∗ $Frame)
                  $tailPost := by
              pq_enter
              have hpack_ch : ($ucOptOwn ($m).Block ($selfPtr + $ucOff) $dq ($v).uc ∗
                  $polyOptOwn ($m).Block ($selfPtr + $polyOff) $dq ($v).$polyFld) ⊢
                  $chOwn ($m).Block ($selfPtr + 0x88#64) $dq $v := by
                dsimp only [$chOwn:term]; rw [ha_rel]
                refine pure_sepConj_intro_left hcp ?_; sep_perm
              cases hp : ($v).$polyFld with
              | none =>
                rw [hp] at $hPBr:ident
                (try dsimp only [Option.isNone] at $hPBr:ident)
                (try dsimp only [Option.isSome] at $hPBr:ident)
                rw [$hPBr:term]; $noneRefP
                $noneEnterP
                have heq_bs : $cur1 ++ encodeOptMessage $ucEnc 1#32 ($v).uc =
                    $curBs ++ encodeMessage $chEnc $chTag $v := by
                  rw [henc_msg]; dsimp only [$cur1:term]
                  have ht : $chEnc $v = encodeOptMessage $ucEnc 1#32 ($v).uc := by
                    rw [hraw, hp]; simp only [encodeOptMessage, List.append_nil]
                  rw [ht]; simp only [List.append_assoc]
                rw [heq_bs]; rw [hp] at hpack_ch; pq_sep_rw [hpack_ch]
                exact pq_conseq (by sep_perm) hk
              | some p =>
                rw [hp] at $hPBr:ident
                (try dsimp only [Option.isNone] at $hPBr:ident)
                (try dsimp only [Option.isSome] at $hPBr:ident)
                rw [$hPBr:term]; $someRefP
                dsimp only [$polyOptOwn:term]; pq_enter
                refine pq_conseq (P' := $polyOwn ($m).Block ($selfPtr + $polyOff) $dq p ∗
                    SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap
                      ($cur1 ++ encodeOptMessage $ucEnc 1#32 ($v).uc) ∗
                    ($ucOptOwn ($m).Block ($selfPtr + $ucOff) $dq ($v).uc ∗ $Frame))
                  (by sep_perm) ?_
                $polyTailTac
                · have hpL : (encodeMessage $polyEnc $polyTag p).length = $polyLen := by
                    simp only [$polyLen:term, hp, encodeOptMessage]
                  have huL : (encodeOptMessage $ucEnc 1#32 ($v).uc).length = $ucLen := rfl
                  rw [List.length_append, huL, hpL]; omega
                have heq_bs : ($cur1 ++ encodeOptMessage $ucEnc 1#32 ($v).uc) ++
                    encodeMessage $polyEnc $polyTag p =
                    $curBs ++ encodeMessage $chEnc $chTag $v := by
                  rw [henc_msg]; dsimp only [$cur1:term]
                  have ht : $chEnc $v =
                      encodeOptMessage $ucEnc 1#32 ($v).uc ++
                        encodeMessage $polyEnc $polyTag p := by
                    rw [hraw, hp]; rfl
                  rw [ht]; simp only [List.append_assoc]
                rw [heq_bs]
                have hpack_p : ($ucOptOwn ($m).Block ($selfPtr + $ucOff) $dq ($v).uc ∗
                    $polyOwn ($m).Block ($selfPtr + $polyOff) $dq p) ⊢
                    $chOwn ($m).Block ($selfPtr + 0x88#64) $dq $v := by
                  rw [hp] at hpack_ch; exact hpack_ch
                pq_sep_rw [hpack_p]; exact pq_conseq (by sep_perm) hk
            pq_steps
            cases huc_ : ($v).uc with
            | none =>
              rw [huc_] at $hUcBr:ident; dsimp only [Option.isNone] at $hUcBr:ident
              rw [$hUcBr:term]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
              rw [huc_] at $hbTail:ident; simp only [encodeOptMessage, List.append_nil] at $hbTail:ident
              exact pq_conseq (by sep_perm) $hbTail
            | some $u =>
              rw [huc_] at $hUcBr:ident; dsimp only [Option.isNone] at $hUcBr:ident
              rw [$hUcBr:term]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
              have $huc := huc_
              $ucSomeTac
          · exact ⟨rfl, rfl, by
              simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
        pq_enter; pq_steps
        cases hp : ($v).$polyFld with
        | none =>
          rw [hp] at $heqP:ident; dsimp only [Option.isNone] at $heqP:ident
          rw [$heqP:term]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          pq_sep_rw [hpRep]
          have hpl0 : $polyLen = 0 := by simp [$polyLen:term, hp, encodeOptMessage]
          rw [hpl0] at hbSum; pq_enter; exact pq_conseq (by sep_perm) hbSum
        | some p =>
          rw [hp] at $heqP:ident; dsimp only [Option.isNone] at $heqP:ident
          rw [$heqP:term]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          rw [hp] at hpRep; pq_sep_rw [hpRep]; dsimp only [$polyOptOwn:term]
          have hpl_eq : $polyLen = 1 + varintLen (BitVec.ofNat 64 ($polyLenFn p)) +
              $polyLenFn p := by
            simp only [$polyLen:term, hp, encodeOptMessage]
            exact encodeMessage_length $polyEnc $polyTag p ⟨by decide, by decide⟩
          pq_enter
          pq_call_enc (($deps).$polyEncFn ($selfPtr + $polyOff) p)
          · pq_steps
            rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            rw [msg_wrap_eq, ← hpl_eq]
            rw [hp] at hbSum; dsimp only [$polyOptOwn:term] at hbSum
            exact pq_conseq (by sep_perm) hbSum
          · exact ⟨rfl, by omega⟩
      cases huc_ : ($v).uc with
      | none =>
        $noneBrU
        close_vec_byte $curBs, $chTagB, $hvf
        pq_sep_rw [$hucRep:term]
        have hul0 : $ucLen = 0 := by simp [$ucLen:term, huc_, encodeOptMessage]
        rw [hul0] at hbMid; pq_enter; exact pq_conseq (by sep_perm) hbMid
      | some $u =>
        $someBrU
        close_vec_byte $curBs, $chTagB, $hvf
        rw [huc_] at $hucRep:ident; pq_sep_rw [$hucRep:term]; dsimp only [$ucOptOwn:term]
        have hul_eq : $ucLen = 1 + varintLen (BitVec.ofNat 64 ($ucLenFn $u)) +
            $ucLenFn $u := by
          simp only [$ucLen:term, huc_, encodeOptMessage]
          exact encodeMessage_length $ucEnc 1#32 $u ⟨by decide, by decide⟩
        pq_enter
        pq_call_enc (($deps).$ucEncFn ($selfPtr + $ucOff) $u)
        · pq_steps; $wrapTacU
          rw [msg_wrap_eq, ← hul_eq]
          rw [huc_] at hbMid; dsimp only [$ucOptOwn:term] at hbMid
          exact pq_conseq (by sep_perm) hbMid
        · exact ⟨rfl, by omega⟩)

/-- Direct-call UC encoder body (`fnSpec_ucEkCt1` / `fnSpec_ucCt1Sent`). -/
local macro "uc_direct_call" ucTy:ident "," ucOptOwn:ident "," ucFn:ident : tactic => do
  let ucEnc := Lean.mkIdent (Lean.Name.str ucTy.getId "encodeRaw")
  let deps := Lean.mkIdent `deps; let ab := Lean.mkIdent `ab
  let selfPtr := Lean.mkIdent `selfPtr; let bufPtr := Lean.mkIdent `bufPtr
  let cap := Lean.mkIdent `cap; let cur1 := Lean.mkIdent `cur1
  let ucLen := Lean.mkIdent `ucLen; let huc := Lean.mkIdent `huc
  let u := Lean.mkIdent `u; let hbTail := Lean.mkIdent `hbTail
  `(tactic| (
    dsimp only [$ucOptOwn:term]; pq_enter
    pq_call_fix (($deps).$ucFn ($selfPtr + 0x88#64) ($ab 0 + 12#64) $bufPtr $u $cap $cur1)
    · pq_steps
      rw [$huc:term] at $hbTail:ident; dsimp only [encodeOptMessage, $ucOptOwn:term] at $hbTail:ident
      exact pq_conseq (by sep_perm) $hbTail
    · exact ⟨rfl, rfl, by
        have hu_le : (encodeMessage $ucEnc 1#32 $u).length = $ucLen := by
          simp only [$ucLen:term, $huc:term, encodeOptMessage]
        omega⟩))

/-- Inlined 0-bytes-field UC encoder body (`noHeaderReceived` / `ct2Sampled`). -/
local macro "uc_inl_0bytes"
    ucTy:ident "," ucOwn:ident "," ucOptOwn:ident "," ucOff:term "," epOff:term ","
    ucEncFn:ident "," bAuth:num "," polyOptOwn:ident "," polyFld:ident : tactic => do
  let ucEnc := Lean.mkIdent (Lean.Name.str ucTy.getId "encodeRaw")
  let onExit := Lean.mkIdent `onExit; let pl := Lean.mkIdent `pl
  let m := Lean.mkIdent `m; let ctx := Lean.mkIdent `ctx; let dq := Lean.mkIdent `dq
  let aSN := Lean.mkIdent `aSN; let deps := Lean.mkIdent `deps; let ab := Lean.mkIdent `ab
  let post := Lean.mkIdent `post; let tailPost := Lean.mkIdent `tailPost
  let selfPtr := Lean.mkIdent `selfPtr; let outVecPtr := Lean.mkIdent `outVecPtr
  let bufPtr := Lean.mkIdent `bufPtr; let cap := Lean.mkIdent `cap
  let v := Lean.mkIdent `v; let Frame := Lean.mkIdent `Frame; let hvf := Lean.mkIdent `hvf
  let wUc := Lean.mkIdent `wUc; let wP := Lean.mkIdent `wP
  let heq1Auth := Lean.mkIdent `heq1Auth; let cur1 := Lean.mkIdent `cur1
  let curU := Lean.mkIdent `curU; let hu_len_eq := Lean.mkIdent `hu_len_eq
  let huc_fit := Lean.mkIdent `huc_fit; let huc := Lean.mkIdent `huc
  let u := Lean.mkIdent `u; let hbTail := Lean.mkIdent `hbTail
  `(tactic| (
    have heqAuth := $heq1Auth $u $huc
    v1_inl_uc_open $ucTy, $ucOptOwn, $ucOff, $ucEncFn, (
      have hu_enc : $ucEnc $u =
          encodeUint64Field 1#32 ($u).epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 ($u).auth := rfl
      have huc_msg_eq : $cur1 ++ encodeMessage $ucEnc 1#32 $u =
          $curU ++ encodeUint64Field 1#32 ($u).epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 ($u).auth := by
        unfold encodeMessage; dsimp only
        rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, $hu_len_eq:term, hu_enc]
        simp only [$curU:term, List.append_assoc]
      dsimp only [$ucOwn:term]; pq_pure_left hpU
      have ha_ep : ($selfPtr + $ucOff) + 0x30#64 = $selfPtr + $epOff := by rw [BitVec.add_assoc]; rfl
      rw [ha_ep]
      have hbAuth : ∀ (curA : List (BitVec 8)),
          curA = $curU ++ encodeUint64Field 1#32 ($u).epoch →
          PqEncWP (onExit := $onExit) (pl := $pl) $ctx $aSN $ab $post $bAuth
            [.i64 $wUc, .i64 $wP, .i64 ($selfPtr + $ucOff), .i64 $outVecPtr, .i64 $selfPtr]
            ($polyOptOwn ($m).Block ($selfPtr + 0x88#64) $dq ($v).$polyFld ∗
              OptProtoAuthenticatorOwn ($m).Block ($selfPtr + $ucOff) $dq ($u).auth ∗
              ptsToU64 ($selfPtr + $epOff) $dq ($u).epoch ∗
              SpqrByteVecCapOwn ($ab 0 + 12#64) $bufPtr $cap curA ∗ $Frame) $tailPost := by
        intro curA hcurA
        have hpack_u : (OptProtoAuthenticatorOwn ($m).Block ($selfPtr + $ucOff) $dq ($u).auth ∗
            ptsToU64 ($selfPtr + $epOff) $dq ($u).epoch) ⊢
            $ucOptOwn ($m).Block ($selfPtr + $ucOff) $dq (some $u) := by
          dsimp only [$ucOptOwn:term, $ucOwn:term]; rw [ha_ep]
          exact pure_sepConj_intro_left hpU Entails.rfl
        pq_enter
        cases hauth : ($u).auth with
        | none =>
          rw [hauth] at heqAuth; dsimp only [Option.isNone] at heqAuth
          rw [heqAuth]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [hauth] at hpack_u; pq_sep_rw [hpack_u]
          rw [$huc:term] at $hbTail:ident; dsimp only [encodeOptMessage] at $hbTail:ident
          rw [huc_msg_eq, ← hcurA, hauth] at $hbTail:ident; simp only [encodeOptMessage, List.append_nil] at $hbTail:ident
          exact pq_conseq (by sep_perm) $hbTail
        | some a =>
          rw [hauth] at heqAuth; dsimp only [Option.isNone] at heqAuth
          rw [heqAuth]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          dsimp only [OptProtoAuthenticatorOwn]; pq_enter
          pq_call_fix (($deps).fnSpec_auth ($selfPtr + $ucOff) ($ab 0 + 12#64) $bufPtr a $cap curA)
          · pq_steps
            rw [hauth] at hpack_u; dsimp only [OptProtoAuthenticatorOwn] at hpack_u
            pq_sep_rw [hpack_u]
            rw [$huc:term] at $hbTail:ident; dsimp only [encodeOptMessage] at $hbTail:ident
            rw [huc_msg_eq, ← hcurA, hauth] at $hbTail:ident; dsimp only [encodeOptMessage] at $hbTail:ident
            exact pq_conseq (by sep_perm) $hbTail
          · exact ⟨rfl, rfl, by
              rw [huc_msg_eq, ← hcurA, hauth] at $huc_fit:ident
              simp only [encodeOptMessage, List.length_append] at $huc_fit:ident; omega⟩
      have hfitEp : ($curU).length + (encodeUint64Field 1#32 ($u).epoch).length ≤ $cap := by
        rw [huc_msg_eq] at $huc_fit:ident; simp only [List.length_append] at $huc_fit:ident; omega
      step_u64_field $deps $ab $bufPtr $cap $hvf 1#32, 0x08#8, ($u).epoch, $curU, skip, hfitEp, hbAuth)))

def_v1_one_poly_arm arm_ekSentCt1Received_ok, 93,
  V1State.Chunked.EkSentCt1Received, ChunkedEkSentCt1ReceivedPBOwn, 5#32, 0x2a#8,
  V1State.Unchunked.EkSentCt1Received, OptUnchunkedEkSentCt1ReceivedPBOwn, 0x88#64,
  wp_peek_optUcEkSentCt1Recv, fnSpec_encLen_26, 0, 0x68#64, 0xf0#64,
  PolynomialDecoder, PolynomialDecoderPBOwn, OptPolyDecoderPBOwn, receivingCt2, 0xf0#64,
  3#32, wp_peek_optPolyDec, fnSpec_encLen_23,
  163, [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr],
  209, [.i64 (BitVec.ofNat 64 polyLen), .i64 (BitVec.ofNat 64 ucLen),
        .i64 wUc, .i64 wP, .i64 selfPtr, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)],
  212, [.i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)],
  0, (refine b261_polyDec_ok deps (tag := 3#32) (by decide) (by decide) (by decide) ?_ ?_),
  (uc_direct_call V1State.Unchunked.EkSentCt1Received, OptUnchunkedEkSentCt1ReceivedPBOwn, fnSpec_ucEkCt1)

def_v1_one_poly_arm arm_ct1Acknowledged_ok, 97,
  V1State.Chunked.Ct1Acknowledged, ChunkedCt1AcknowledgedPBOwn, 10#32, 0x52#8,
  V1State.Unchunked.Ct1Sent, OptUnchunkedCt1SentPBOwn, 0x88#64,
  wp_peek_optUcCt1Sent, fnSpec_encLen_21, 0, 0x80#64, 0x108#64,
  PolynomialDecoder, PolynomialDecoderPBOwn, OptPolyDecoderPBOwn, receivingEk, 0x108#64,
  2#32, wp_peek_optPolyDec, fnSpec_encLen_23,
  167, [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr],
  215, [.i64 (BitVec.ofNat 64 polyLen), .i64 (BitVec.ofNat 64 ucLen),
        .i64 wUc, .i64 wP, .i64 selfPtr, .i64 outVecPtr],
  218, [.i64 wP, .i64 outVecPtr, .i64 selfPtr],
  0, (refine b220_polyDec_ok deps ?_ ?_),
  (uc_direct_call V1State.Unchunked.Ct1Sent, OptUnchunkedCt1SentPBOwn, fnSpec_ucCt1Sent)

def_v1_one_poly_arm arm_ct1Received_ok, 117,
  V1State.Chunked.Ct1Received, ChunkedCt1ReceivedPBOwn, 4#32, 0x22#8,
  V1State.Unchunked.EkSentCt1Received, OptUnchunkedEkSentCt1ReceivedPBOwn, 0x88#64,
  wp_peek_optUcEkSentCt1Recv, fnSpec_encLen_26, 0, 0x68#64, 0xf0#64,
  PolynomialEncoder, PolynomialEncoderPBOwn, OptPolyEncoderPBOwn, sendingEk, 0xf0#64,
  2#32, wp_peek_optPolyEnc, fnSpec_encLen_16,
  171, [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr],
  222, [.i64 (BitVec.ofNat 64 polyLen), .i64 (BitVec.ofNat 64 ucLen),
        .i64 wUc, .i64 wP, .i64 selfPtr, .i64 (selfPtr + 0xf0#64), .i64 outVecPtr],
  225, [.i64 wP, .i64 (selfPtr + 0xf0#64), .i64 outVecPtr],
  1, (refine b286_polyEnc_ok deps ?_ ?_),
  (uc_direct_call V1State.Unchunked.EkSentCt1Received, OptUnchunkedEkSentCt1ReceivedPBOwn, fnSpec_ucEkCt1)

def_v1_one_poly_arm arm_noHeaderReceived_ok, 133,
  V1State.Chunked.NoHeaderReceived, ChunkedNoHeaderReceivedPBOwn, 6#32, 0x32#8,
  V1State.Unchunked.NoHeaderReceived, OptUnchunkedNoHeaderReceivedPBOwn, 0xb0#64,
  wp_peek_optUcNoHdrRecv, fnSpec_encLen_27, 1, 0x28#64, 0xb0#64,
  PolynomialDecoder, PolynomialDecoderPBOwn, OptPolyDecoderPBOwn, receivingHdr, 0x88#64,
  2#32, wp_peek_optPolyDec, fnSpec_encLen_23,
  155, [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr, .i64 (selfPtr + 0xb0#64)],
  187, [.i64 (BitVec.ofNat 64 polyLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
        .i64 wP, .i64 outVecPtr, .i64 selfPtr, .i64 (selfPtr + 0xb0#64)],
  195, [.i64 wP, .i64 outVecPtr, .i64 selfPtr],
  0, (refine b220_polyDec_ok deps ?_ ?_),
  (uc_inl_0bytes V1State.Unchunked.NoHeaderReceived, UnchunkedNoHeaderReceivedPBOwn,
    OptUnchunkedNoHeaderReceivedPBOwn, 0xb0#64, 0xe0#64, fnSpec_encLen_27, 193,
    OptPolyDecoderPBOwn, receivingHdr)

def_v1_one_poly_arm arm_ct2Sampled_ok, 140,
  V1State.Chunked.Ct2Sampled, ChunkedCt2SampledPBOwn, 11#32, 0x5a#8,
  V1State.Unchunked.Ct2Sent, OptUnchunkedCt2SentPBOwn, 0xc0#64,
  wp_peek_optUcCt2Sent, fnSpec_encLen_13, 1, 0x38#64, 0xc0#64,
  PolynomialEncoder, PolynomialEncoderPBOwn, OptPolyEncoderPBOwn, sendingCt2, 0x88#64,
  2#32, wp_peek_optPolyEnc, fnSpec_encLen_16,
  159, [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr, .i64 (selfPtr + 0xc0#64)],
  198, [.i64 (BitVec.ofNat 64 polyLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
        .i64 wP, .i64 outVecPtr, .i64 selfPtr, .i64 (selfPtr + 0xc0#64)],
  206, [.i64 wP, .i64 outVecPtr, .i64 selfPtr],
  0, (refine b285_polyEnc_ok deps ?_ ?_),
  (uc_inl_0bytes V1State.Unchunked.Ct2Sent, UnchunkedCt2SentPBOwn,
    OptUnchunkedCt2SentPBOwn, 0xc0#64, 0xf0#64, fnSpec_encLen_13, 204,
    OptPolyEncoderPBOwn, sendingCt2)

def_v1_one_poly_arm arm_headerReceived_ok, 136,
  V1State.Chunked.HeaderReceived, ChunkedHeaderReceivedPBOwn, 7#32, 0x3a#8,
  V1State.Unchunked.HeaderReceived, OptUnchunkedHeaderReceivedPBOwn, 0x88#64,
  wp_peek_optUcHdrRecv, fnSpec_encLen_17, 0, 0x50#64, 0xd8#64,
  PolynomialDecoder, PolynomialDecoderPBOwn, OptPolyDecoderPBOwn, receivingEk, 0xd8#64,
  2#32, wp_peek_optPolyDec, fnSpec_encLen_23,
  179, [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr],
  247, [.i64 (BitVec.ofNat 64 polyLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
        .i64 wP, .i64 outVecPtr, .i64 selfPtr, .i64 (selfPtr + 0xd8#64)],
  259, [.i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xd8#64)],
  0, (refine b261_polyDec_ok deps (tag := 2#32) (by decide) (by decide) (by decide) ?_ ?_),
  (v1_inl_uc_open V1State.Unchunked.HeaderReceived, OptUnchunkedHeaderReceivedPBOwn,
    0x88#64, fnSpec_encLen_17, (
      have hu_enc : V1State.Unchunked.HeaderReceived.encodeRaw u =
          encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.hdr := rfl
      have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u =
          curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.hdr := by
        unfold encodeMessage; dsimp only
        rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
        simp only [curU, List.append_assoc]
      dsimp only [UnchunkedHeaderReceivedPBOwn]; pq_pure_left hpU
      have ha_au : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
      have ha_ep : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_au, ha_ep]
      let uMem : SepProp := SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.hdr ∗
        OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xd0#64) dq u.epoch
      have hpack_u : uMem ⊢ OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
        dsimp only [uMem, OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]
        rw [ha_au, ha_ep]; exact pure_sepConj_intro_left hpU Entails.rfl
      have hb255 : ∀ (curB : List (BitVec 8)),
          curB = curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 255
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xd8#64)]
            (uMem ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curB ∗ Frame) tailPost := by
        intro curB hcurB; dsimp only [uMem] at hpack_u ⊢
        have hfitB : curB.length + (encodeBytesField 3#32 u.hdr).length ≤ cap := by
          rw [huc_msg_eq, ← hcurB, List.length_append] at huc_fit; exact huc_fit
        step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
          (selfPtr + 0x88#64), (selfPtr + 0x90#64), (selfPtr + 0x98#64),
          u.hdr, 3#32, 0x1a#8, curB, hfitB,
          (pq_sep_rw [hpack_u]; rw [huc] at hbTail; dsimp only [encodeOptMessage] at hbTail
           rw [huc_msg_eq, ← hcurB, hnil, encodeBytesField_zero, List.append_nil] at hbTail
           exact pq_conseq (by sep_perm) hbTail),
          (pq_sep_rw [hpack_u]; rw [huc] at hbTail; dsimp only [encodeOptMessage] at hbTail
           rw [huc_msg_eq, ← hcurB] at hbTail; exact pq_conseq (by sep_perm) hbTail)
      have hb253 : ∀ (curA : List (BitVec 8)),
          curA = curU ++ encodeUint64Field 1#32 u.epoch →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 253
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xd8#64)]
            (uMem ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
        intro curA hcurA; dsimp only [uMem]
        have hfitA : curA.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
          rw [huc_msg_eq, ← hcurA] at huc_fit; simp only [List.length_append] at huc_fit; omega
        step_opt_auth deps dq ab bufPtr cap hauth a (selfPtr + 0xa0#64), u.auth, curA, hfitA,
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb255 curA (by rw [hcurA, hauth]; simp [encodeOptMessage]))),
          (have hnext := hb255 (curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) (by rw [hcurA, hauth]; rfl)
           dsimp only [uMem] at hnext; rw [hauth] at hnext; dsimp only [OptProtoAuthenticatorOwn] at hnext
           exact pq_conseq (by sep_perm) hnext)
      have hfitEp : curU.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
        rw [huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega
      dsimp only [uMem] at hb253
      step_u64_field deps ab bufPtr cap hvf 1#32, 0x08#8, u.epoch, curU, skip, hfitEp, hb253))

def_v1_one_poly_arm arm_keysSampled_ok, 129,
  V1State.Chunked.KeysSampled, ChunkedKeysSampledPBOwn, 2#32, 0x12#8,
  V1State.Unchunked.HeaderSent, OptUnchunkedHeaderSentPBOwn, 0x88#64,
  wp_peek_optUcHdrSent, fnSpec_encLen_22, 0, 0x68#64, 0xf0#64,
  PolynomialEncoder, PolynomialEncoderPBOwn, OptPolyEncoderPBOwn, sendingHdr, 0xf0#64,
  2#32, wp_peek_optPolyEnc, fnSpec_encLen_16,
  175, [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr],
  228, [.i64 (BitVec.ofNat 64 polyLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
        .i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64), .i64 selfPtr],
  244, [.i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)],
  0, (refine b286_polyEnc_ok deps ?_ ?_),
  (v1_inl_uc_open V1State.Unchunked.HeaderSent, OptUnchunkedHeaderSentPBOwn,
    0x88#64, fnSpec_encLen_22, (
      have hu_enc : V1State.Unchunked.HeaderSent.encodeRaw u =
          encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.ek ++ encodeBytesField 4#32 u.dk := rfl
      have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 u =
          curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.ek ++ encodeBytesField 4#32 u.dk := by
        unfold encodeMessage; dsimp only
        rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
        simp only [curU, List.append_assoc]
      dsimp only [UnchunkedHeaderSentPBOwn]; pq_pure_left hpU
      have ha_dk : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
      have ha_au : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
      have ha_ep : (selfPtr + 0x88#64) + 0x60#64 = selfPtr + 0xe8#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_dk, ha_au, ha_ep]
      let uMem : SepProp := SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.ek ∗
        SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.dk ∗
        OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb8#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xe8#64) dq u.epoch
      have hpack_u : uMem ⊢ OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
        dsimp only [uMem, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]
        rw [ha_dk, ha_au, ha_ep]; exact pure_sepConj_intro_left hpU Entails.rfl
      have hb240 : ∀ (curC : List (BitVec 8)),
          curC = curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.ek →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 240
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curC ∗ Frame) tailPost := by
        intro curC hcurC; dsimp only [uMem] at hpack_u ⊢
        have hfitC : curC.length + (encodeBytesField 4#32 u.dk).length ≤ cap := by
          rw [huc_msg_eq, ← hcurC, List.length_append] at huc_fit; exact huc_fit
        step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
          (selfPtr + 0xa0#64), (selfPtr + 0xa8#64), (selfPtr + 0xb0#64),
          u.dk, 4#32, 0x22#8, curC, hfitC,
          (pq_sep_rw [hpack_u]; rw [huc] at hbTail; dsimp only [encodeOptMessage] at hbTail
           rw [huc_msg_eq, ← hcurC, hnil, encodeBytesField_zero, List.append_nil] at hbTail
           exact pq_conseq (by sep_perm) hbTail),
          (pq_sep_rw [hpack_u]; rw [huc] at hbTail; dsimp only [encodeOptMessage] at hbTail
           rw [huc_msg_eq, ← hcurC] at hbTail; exact pq_conseq (by sep_perm) hbTail)
      have hb236 : ∀ (curB : List (BitVec 8)),
          curB = curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 236
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curB ∗ Frame) tailPost := by
        intro curB hcurB; dsimp only [uMem]
        have hfitB : curB.length + (encodeBytesField 3#32 u.ek).length ≤ cap := by
          rw [huc_msg_eq, ← hcurB] at huc_fit; simp only [List.length_append] at huc_fit; omega
        step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
          (selfPtr + 0x88#64), (selfPtr + 0x90#64), (selfPtr + 0x98#64),
          u.ek, 3#32, 0x1a#8, curB, hfitB,
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb240 curB (by rw [hcurB, hnil, encodeBytesField_zero, List.append_nil]))),
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb240 (curB ++ encodeBytesField 3#32 u.ek) (by rw [hcurB])))
      have hb234 : ∀ (curA : List (BitVec 8)),
          curA = curU ++ encodeUint64Field 1#32 u.epoch →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 234
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
        intro curA hcurA; dsimp only [uMem]
        have hfitA : curA.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
          rw [huc_msg_eq, ← hcurA] at huc_fit; simp only [List.length_append] at huc_fit; omega
        step_opt_auth deps dq ab bufPtr cap hauth a (selfPtr + 0xb8#64), u.auth, curA, hfitA,
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb236 curA (by rw [hcurA, hauth]; simp [encodeOptMessage]))),
          (have hnext := hb236 (curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) (by rw [hcurA, hauth]; rfl)
           dsimp only [uMem] at hnext; rw [hauth] at hnext; dsimp only [OptProtoAuthenticatorOwn] at hnext
           exact pq_conseq (by sep_perm) hnext)
      have hfitEp : curU.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
        rw [huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega
      dsimp only [uMem] at hb234
      step_u64_field deps ab bufPtr cap hvf 1#32, 0x08#8, u.epoch, curU, skip, hfitEp, hb234))

def_v1_one_poly_arm arm_ekReceivedCt1Sampled_ok, 143,
  V1State.Chunked.EkReceivedCt1Sampled, ChunkedEkReceivedCt1SampledPBOwn, 9#32, 0x4a#8,
  V1State.Unchunked.Ct1SentEkReceived, OptUnchunkedCt1SentEkReceivedPBOwn, 0x88#64,
  wp_peek_optUcCt1SentEkRecv, fnSpec_encLen_12, 0, 0x80#64, 0x108#64,
  PolynomialEncoder, PolynomialEncoderPBOwn, OptPolyEncoderPBOwn, sendingCt1, 0x108#64,
  2#32, wp_peek_optPolyEnc, fnSpec_encLen_16,
  183, [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr],
  263, [.i64 (BitVec.ofNat 64 polyLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
        .i64 wP, .i64 outVecPtr, .i64 selfPtr],
  283, [.i64 wP, .i64 outVecPtr, .i64 selfPtr],
  0, (refine b285_polyEnc_ok deps ?_ ?_),
  (v1_inl_uc_open V1State.Unchunked.Ct1SentEkReceived, OptUnchunkedCt1SentEkReceivedPBOwn,
    0x88#64, fnSpec_encLen_12, (
      have hu_enc : V1State.Unchunked.Ct1SentEkReceived.encodeRaw u =
          encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1 := rfl
      have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u =
          curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1 := by
        unfold encodeMessage; dsimp only
        rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
        simp only [curU, List.append_assoc]
      dsimp only [UnchunkedCt1SentEkReceivedPBOwn]; pq_pure_left hpU
      have ha_ek : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
      have ha_ct1 : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
      have ha_au : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
      have ha_ep : (selfPtr + 0x88#64) + 0x78#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_ek, ha_ct1, ha_au, ha_ep]
      let uMem : SepProp := SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.es ∗
        SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.ek ∗
        SpqrByteVecOwn m.Block (selfPtr + 0xb8#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn m.Block (selfPtr + 0xd0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0x100#64) dq u.epoch
      have hpack_u : uMem ⊢ OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
        dsimp only [uMem, OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]
        rw [ha_ek, ha_ct1, ha_au, ha_ep]; exact pure_sepConj_intro_left hpU Entails.rfl
      have hb279 : ∀ (curD : List (BitVec 8)),
          curD = curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 279
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curD ∗ Frame) tailPost := by
        intro curD hcurD; dsimp only [uMem] at hpack_u ⊢
        have hfitD : curD.length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
          rw [huc_msg_eq, ← hcurD, List.length_append] at huc_fit; exact huc_fit
        step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
          (selfPtr + 0xb8#64), (selfPtr + 0xc0#64), (selfPtr + 0xc8#64),
          u.ct1, 5#32, 0x2a#8, curD, hfitD,
          (pq_sep_rw [hpack_u]; rw [huc] at hbTail; dsimp only [encodeOptMessage] at hbTail
           rw [huc_msg_eq, ← hcurD, hnil, encodeBytesField_zero, List.append_nil] at hbTail
           exact pq_conseq (by sep_perm) hbTail),
          (pq_sep_rw [hpack_u]; rw [huc] at hbTail; dsimp only [encodeOptMessage] at hbTail
           rw [huc_msg_eq, ← hcurD] at hbTail; exact pq_conseq (by sep_perm) hbTail)
      have hb275 : ∀ (curC : List (BitVec 8)),
          curC = curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.es →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 275
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curC ∗ Frame) tailPost := by
        intro curC hcurC; dsimp only [uMem]
        have hfitC : curC.length + (encodeBytesField 4#32 u.ek).length ≤ cap := by
          rw [huc_msg_eq, ← hcurC] at huc_fit; simp only [List.length_append] at huc_fit; omega
        step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
          (selfPtr + 0xa0#64), (selfPtr + 0xa8#64), (selfPtr + 0xb0#64),
          u.ek, 4#32, 0x22#8, curC, hfitC,
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb279 curC (by rw [hcurC, hnil, encodeBytesField_zero, List.append_nil]))),
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb279 (curC ++ encodeBytesField 4#32 u.ek) (by rw [hcurC])))
      have hb271 : ∀ (curB : List (BitVec 8)),
          curB = curU ++ encodeUint64Field 1#32 u.epoch ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 271
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curB ∗ Frame) tailPost := by
        intro curB hcurB; dsimp only [uMem]
        have hfitB : curB.length + (encodeBytesField 3#32 u.es).length ≤ cap := by
          rw [huc_msg_eq, ← hcurB] at huc_fit; simp only [List.length_append] at huc_fit; omega
        step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
          (selfPtr + 0x88#64), (selfPtr + 0x90#64), (selfPtr + 0x98#64),
          u.es, 3#32, 0x1a#8, curB, hfitB,
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb275 curB (by rw [hcurB, hnil, encodeBytesField_zero, List.append_nil]))),
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb275 (curB ++ encodeBytesField 3#32 u.es) (by rw [hcurB])))
      have hb269 : ∀ (curA : List (BitVec 8)),
          curA = curU ++ encodeUint64Field 1#32 u.epoch →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 269
            [.i64 selfPtr, .i64 wP, .i64 outVecPtr]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
        intro curA hcurA; dsimp only [uMem]
        have hfitA : curA.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
          rw [huc_msg_eq, ← hcurA] at huc_fit; simp only [List.length_append] at huc_fit; omega
        step_opt_auth deps dq ab bufPtr cap hauth a (selfPtr + 0xd0#64), u.auth, curA, hfitA,
          (exact pq_conseq (by dsimp only [uMem]; sep_perm)
            (hb271 curA (by rw [hcurA, hauth]; simp [encodeOptMessage]))),
          (have hnext := hb271 (curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) (by rw [hcurA, hauth]; rfl)
           dsimp only [uMem] at hnext; rw [hauth] at hnext; dsimp only [OptProtoAuthenticatorOwn] at hnext
           exact pq_conseq (by sep_perm) hnext)
      have hfitEp : curU.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
        rw [huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega
      dsimp only [uMem] at hb269
      step_u64_field deps ab bufPtr cap hvf 1#32, 0x08#8, u.epoch, curU, skip, hfitEp, hb269))

/-! ## 5. `B88` Jump-Table Switch Dispatcher (All 11 `V1State::InnerState` Arms) -/

private def jtTarget (idx : Nat) : BitVec 64 :=
  match idx with
  | 0 => 0x0#64 | 1 => 0xd5#64 | 2 => 0x46#64 | 3 => 0x9c#64 | 4 => 0x14#64
  | 5 => 0xee#64 | 6 => 0xfd#64 | 7 => 0xb5#64 | 8 => 0x125#64 | 9 => 0x2d#64 | _ => 0x116#64

private theorem jt_entry_val (idx : Nat) (hlt : idx < 11) :
    ((Arm64.word16OfBytesLE pqRatchetEncodeToVecJtAtom.bytes (2 * idx)).zeroExtend 32).zeroExtend 64 =
      jtTarget idx := by
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
      idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
  clear hlt
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem jt_bytes_len : pqRatchetEncodeToVecJtAtom.bytes.length = 22 := by decide

local macro "v1_tagged_arm" idx:num "," tgt:num "," armFn:ident : tactic => do
  let hstep := Lean.mkIdent `hstep; let hw0 := Lean.mkIdent `hw0
  let hk := Lean.mkIdent `hk; let hfit := Lean.mkIdent `hfit
  let ha88 := Lean.mkIdent `ha88; let deps := Lean.mkIdent `deps
  let v := Lean.mkIdent `v; let hvf := Lean.mkIdent `hvf
  let selfPtr := Lean.mkIdent `selfPtr; let outVecPtr := Lean.mkIdent `outVecPtr
  let dq := Lean.mkIdent `dq
  `(tactic| (
    refine $hstep $idx (by decide) $tgt [15, 13] [.i64 $selfPtr, .i64 $outVecPtr]
      (by rw [($hw0).2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at $hk:ident $hfit:ident ⊢
    pq_exists tail; pq_pure_left hvp; rw [($ha88)]
    refine pq_conseq (by sep_perm) ($armFn $deps $v $hvf $hfit ?_)
    refine pq_conseq (by
      rw [← ($ha88)]
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 ($selfPtr + 0x80#64) $dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) $hk))

theorem b88_v1_switch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr w0 : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (s : V1State.InnerState) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hw0 : V1Word0Spec ⟨some s⟩ w0)
    (hfit : curBs.length + (V1State.InnerState.encode s).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ V1State.InnerState.encode s) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 88
      [.i64 w0, .i64 selfPtr, .i64 (selfPtr + 0x80#64), .i64 outVecPtr]
      (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
        Frame) tailPost := by
  have hstep : ∀ (idx : Nat) (_hlt : idx < 11) (tgt : VDec.IR.BlockId) (targs : List Nat) (armVals : List Val),
      (if ConditionHolds .CC (subPState (w0 ^^^ 0x8000000000000000#64) 0xb#64) = true
       then w0 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 0x7#32) = BitVec.ofNat 64 idx →
      ([(0x0#64, 89, [15, 13]), (0xd5#64, 129, [15, 13]), (0x46#64, 101, [15, 13]),
        (0x9c#64, 117, [15, 13]), (0x14#64, 93, [15, 13]), (0xee#64, 133, [15, 13]),
        (0xfd#64, 136, [15, 13]), (0xb5#64, 121, [14, 16, 15, 13]), (0x125#64, 143, [15, 13]),
        (0x2d#64, 97, [15, 13]), (0x116#64, 140, [15, 13])].find? (fun c => decide (jtTarget idx = c.1)) =
        some (jtTarget idx, tgt, targs)) →
      (VDec.IR.envGetList
        [Val.i64 (jtTarget idx),
         Val.i32 (BitVec.zeroExtend 32 (Arm64.word16OfBytesLE pqRatchetEncodeToVecJtAtom.bytes (2 * idx))),
         Val.i64 (pl.atomAddr pqRatchetEncodeToVecJtAtom.id + BitVec.ofNat 64 idx <<< 1),
         Val.i64 (BitVec.ofNat 64 idx <<< 1), Val.i64 (pl.atomAddr pqRatchetEncodeToVecJtAtom.id),
         Val.i64 (BitVec.ofNat 64 idx), Val.i64 (BitVec.zeroExtend 64 0x7#32),
         Val.flags (subPState (w0 ^^^ 0x8000000000000000#64) 0xb#64),
         Val.i64 ((w0 ^^^ 0x8000000000000000#64) - 0xb#64), Val.i64 0xb#64, Val.i32 0x7#32,
         Val.i64 (w0 ^^^ 0x8000000000000000#64), Val.i64 0x8000000000000000#64,
         Val.i64 outVecPtr, Val.i64 (selfPtr + 0x80#64), Val.i64 selfPtr, Val.i64 w0] targs = armVals) →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post tgt armVals
        (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame)
        tailPost →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 88
        [.i64 w0, .i64 selfPtr, .i64 (selfPtr + 0x80#64), .i64 outVecPtr]
        (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗
          ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
          Frame) tailPost := by
    intro idx hlt tgt targs armVals hidx hfind hvals harm
    pq_enter; rw [hidx, symAddr_jt pl aSN]
    have hshl : (BitVec.ofNat 64 idx) <<< (1 : Nat) = BitVec.ofNat 64 (2 * idx) := by
      have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
          idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
      clear hlt hidx hfind hvals harm
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine v2_wpOps_load16_u32_slice (base := pl.atomAddr pqRatchetEncodeToVecJtAtom.id)
      (dq := .discarded) (fullBs := pqRatchetEncodeToVecJtAtom.bytes) (idx := idx)
      (R := V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame)
      (hperm := by sep_perm)
      (haddr := by
        dsimp only [VDec.IR.envGet, Val.as64, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Option.getD]
        rw [hshl])
      (hbnd := by rw [jt_bytes_len]; omega) ?_
    pq_steps; refine v2_wpOps_nil_switch ?_
    dsimp only [VDec.IR.envGet, Val.as64, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Option.getD]
    rw [jt_entry_val idx hlt]; refine pq_wpSwitch_of_find hfind ?_; rw [hvals]
    exact pq_conseq
      (by sep_perm : _ ⊢ (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
      (pq_conseq (sepConj_elim_left _ _) harm)
  have ha88 : (selfPtr + 0x80#64) + 8#64 = selfPtr + 0x88#64 := by rw [BitVec.add_assoc]; rfl
  cases s with
  | ct1Sampled v =>
    refine hstep 7 (by decide) 121 [14, 16, 15, 13]
      [.i64 (selfPtr + 0x80#64), .i64 w0, .i64 selfPtr, .i64 outVecPtr]
      (by rw [hw0.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    exact arm_ct1Sampled_ok deps v hvf hw0.2.2.2 hfit hk
  | keysUnsampled v        => v1_tagged_arm 0, 89, arm_keysUnsampled_ok
  | keysSampled v          => v1_tagged_arm 1, 129, arm_keysSampled_ok
  | headerSent v           => v1_tagged_arm 2, 101, arm_headerSent_ok
  | ct1Received v          => v1_tagged_arm 3, 117, arm_ct1Received_ok
  | ekSentCt1Received v    => v1_tagged_arm 4, 93, arm_ekSentCt1Received_ok
  | noHeaderReceived v     => v1_tagged_arm 5, 133, arm_noHeaderReceived_ok
  | headerReceived v       => v1_tagged_arm 6, 136, arm_headerReceived_ok
  | ekReceivedCt1Sampled v => v1_tagged_arm 8, 143, arm_ekReceivedCt1Sampled_ok
  | ct1Acknowledged v      => v1_tagged_arm 9, 97, arm_ct1Acknowledged_ok
  | ct2Sampled v           => v1_tagged_arm 10, 140, arm_ct2Sampled_ok

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1C
