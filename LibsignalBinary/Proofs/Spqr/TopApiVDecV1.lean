/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Helpers
import LibsignalBinary.Proofs.Spqr.StatesFromPbWf
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import GeneratedLean.VDec.SpqrTopRecvDecomp

/-!
# SPQR v1.6.0 `spqr::recv` VDec V1 Post-Negotiation Proof (`TopApiVDecV1`)

Proves `TopApiReaches` for the V1 post-negotiation blocks (`B63..B72`, `B76`, `B83`, `B90..B91`,
`B96..B101`) of `GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecvIR` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiVDecV1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.Pure (
  leBytes64_length leBytes128_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Epoch MsgPreamble ChainPB VersionNegotiationPB PqRatchetState PqRatchetStatePB
  V1State States Message V1Recv EpochSecret Chain Error SpqrApiResult
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith chainFrom recv pbToPqRatchetState
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn ChainOwn ChainPBOwn OptChainPBOwn
  OptVersionNegotiationPBOwn MessageOwn ChainResultOwn ByteVecResultOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbWf (states_from_pb_wf)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  MessageOwnCt1AckByte MessageDeserializeOutOwnCt1AckByte
  messageDeserializeCt1AckByteSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (StatesWf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn StatesResultOwn dropGlueSpec statesIntoPbSpec statesFromPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (StatesRecvResultOwn OptEpochSecretOwn RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  OptVnRefOwn ChainRecvKeyPostOwn
  chainFromSpec chainAddEpochSpec chainRecvKeySpec chainIntoPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvPhysNeed recvSlotsNeed recvV1CoreCost
  opt_req_le_max_of_phys_avail recv_encode_len_lt
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  OptVnWordOwn optVnWord_to_pb recvV1Post recvV1PhysNeed recvV1SlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (
  recvV1Post_msgDeser_err recvV1Post_fromPb_not_panic recvV1Post_fromPb_err
  recvV1Post_statesRecv_not_panic recvV1Post_statesRecv_err recvV1Post_epoch_ne_zero
  recvV1Post_chainFrom_err recvV1Post_addEpoch_ok recvV1Post_recvKey_not_panic
  recvV1Post_recvKey_err recvV1Post_ok recvKey_ok_of_ofChainResult_ok
  vecBuf_to_uninit OptEpochResidualOwn optEpochSecretOwn_unpack optEpochResidual_repack_some
  optEpochResidual_drop_hs optEpochResidual_prep_dealloc
  pack_recvResult_ok_full
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (
  messageOwnCt1AckByte_unpack_tag_tail39 messageOwn_to_uninit
  chainOwn_unpack_word0 statesOwn_unpack_word0
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Helpers (
  OptVnHalfResidualOwn optVnWordOwn_split_ref optVnWordOwn_rejoin_ref
  optVnWordOwn_drop_lt1 optVnWordOwn_prep_dealloc
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  TopApiVDecEnv TopApiReaches
  uninit_split uninit_merge uninit_split_off uninit_merge_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (
  PreResidualOwn forget_u64 pack_sret_err_16_8 pack_sret_err_8_8_8 spqrError_split_16_8
  cleanup_b38 cleanup_b84 cleanup_b85 cleanup_b92
)
open GeneratedLean.VDec.SpqrTopRecvDecomp (spqrTopRecvIR)
open VDec.IR (Val IRReaches)

/-! ## 1. Pure Byte-Splitting, Relocation, & BitVec Helpers -/

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

private theorem forget_q128 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  forget_ptsTo (leBytes128_length w)

private theorem ptsTo_split_prefix (p : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (hlen : xs.length + ys.length ≤ 2 ^ 64) :
    ptsTo p dq (xs ++ ys) = (ptsTo p dq xs ∗ ptsTo (p + BitVec.ofNat 64 xs.length) dq ys) :=
  ptsTo_append hlen

private theorem ptsTo_split_len (p : BitVec 64) (bs : List (BitVec 8)) (k m : Nat)
    (hlen : bs.length = k + m) (hbnd : k + m ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  have h1 : (bs.take k).length = k := by simp [hlen]
  have h2 : (bs.drop k).length = m := by simp [hlen]
  rw [ptsTo_append (by rw [h1, h2]; exact hbnd), h1]

private theorem ptsTo_as_q128 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo p .full bs = ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) := by
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_as_u64 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_24_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 24) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsToU64 (p + 0x10#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  rw [ptsTo_split_len p bs 16 8 h (by decide),
    ptsTo_as_q128 p (bs.take 16) (by simp [h]),
    ptsTo_as_u64 (p + BitVec.ofNat 64 16) (bs.drop 16) (by simp [h])]

private theorem ptsTo_24_join (p : BitVec 64) (w16 : BitVec 128) (w8 : BitVec 64) :
    (ptsTo p .full (leBytes128 w16) ∗ ptsToU64 (p + 0x10#64) .full w8) =
      ptsTo p .full (leBytes128 w16 ++ leBytes64 w8) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp [leBytes128_length, leBytes64_length]), leBytes128_length]

private theorem ptsTo_920_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 920) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsToU64 (p + 0x10#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
        ptsTo (p + 0x18#64) .full (bs.drop 24)) := by
  rw [ptsTo_split_len p bs 16 904 h (by decide),
    ptsTo_split_len (p + BitVec.ofNat 64 16) (bs.drop 16) 8 896 (by simp [h]) (by decide),
    ptsTo_as_q128 p (bs.take 16) (by simp [h]),
    ptsTo_as_u64 (p + BitVec.ofNat 64 16) ((bs.drop 16).take 8) (by simp [h])]
  simp only [List.drop_drop, BitVec.add_assoc]
  rfl

private theorem ptsTo_80_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsToU64 (p + 0x10#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
        ptsTo (p + 0x18#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 24).take 16) 0)) ∗
        ptsTo (p + 0x28#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 40).take 16) 0)) ∗
        ptsTo (p + 0x38#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 56).take 16) 0)) ∗
        ptsToU64 (p + 0x48#64) .full (word64OfBytesLE (bs.drop 72) 0)) := by
  rw [ptsTo_split_len p bs 16 64 h (by decide),
    ptsTo_split_len (p + 16#64) (bs.drop 16) 8 56 (by simp [h]) (by decide)]
  rw [show p + 16#64 + BitVec.ofNat 64 8 = p + 0x18#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_len (p + 0x18#64) ((bs.drop 16).drop 8) 16 40 (by simp [h]) (by decide)]
  rw [show p + 0x18#64 + BitVec.ofNat 64 16 = p + 0x28#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_len (p + 0x28#64) (((bs.drop 16).drop 8).drop 16) 16 24 (by simp [h]) (by decide)]
  rw [show p + 0x28#64 + BitVec.ofNat 64 16 = p + 0x38#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_len (p + 0x38#64) ((((bs.drop 16).drop 8).drop 16).drop 16) 16 8 (by simp [h]) (by decide)]
  rw [show p + 0x38#64 + BitVec.ofNat 64 16 = p + 0x48#64 by rw [BitVec.add_assoc]; rfl]
  simp only [List.drop_drop]
  rw [ptsTo_as_q128 p (bs.take 16) (by simp [h]),
    ptsTo_as_u64 (p + 0x10#64) ((bs.drop 16).take 8) (by simp [h]),
    ptsTo_as_q128 (p + 0x18#64) ((bs.drop 24).take 16) (by simp [h]),
    ptsTo_as_q128 (p + 0x28#64) ((bs.drop 40).take 16) (by simp [h]),
    ptsTo_as_q128 (p + 0x38#64) ((bs.drop 56).take 16) (by simp [h]),
    ptsTo_as_u64 (p + 0x48#64) (bs.drop 72) (by simp [h])]

private theorem ptsTo_224_split14 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 224) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
        ptsTo (p + 0x30#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (p + 0x40#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (p + 0x50#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (p + 0x60#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (p + 0x70#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (p + 0x80#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (p + 0x90#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (p + 0xa0#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (p + 0xb0#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (p + 0xc0#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (p + 0xd0#64) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have step : ∀ (q : BitVec 64) (l : List (BitVec 8)) (n : Nat), l.length = 16 + n → 16 + n ≤ 2 ^ 64 →
      ptsTo q .full l =
        (ptsTo q .full (leBytes128 (word128OfBytesLE (l.take 16) 0)) ∗
          ptsTo (q + 0x10#64) .full (l.drop 16)) := fun q l n hl hb => by
    rw [ptsTo_split_len q l 16 n hl hb, ptsTo_as_q128 q (l.take 16) (by simp [hl])]
  rw [step p bs 208 h (by decide)]
  rw [step (p + 0x10#64) (bs.drop 16) 192 (by simp [h]) (by decide), show p + 0x10#64 + 0x10#64 = p + 0x20#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x20#64) _ 176 (by simp [h]) (by decide), show p + 0x20#64 + 0x10#64 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x30#64) _ 160 (by simp [h]) (by decide), show p + 0x30#64 + 0x10#64 = p + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x40#64) _ 144 (by simp [h]) (by decide), show p + 0x40#64 + 0x10#64 = p + 0x50#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x50#64) _ 128 (by simp [h]) (by decide), show p + 0x50#64 + 0x10#64 = p + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x60#64) _ 112 (by simp [h]) (by decide), show p + 0x60#64 + 0x10#64 = p + 0x70#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x70#64) _ 96 (by simp [h]) (by decide), show p + 0x70#64 + 0x10#64 = p + 0x80#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x80#64) _ 80 (by simp [h]) (by decide), show p + 0x80#64 + 0x10#64 = p + 0x90#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x90#64) _ 64 (by simp [h]) (by decide), show p + 0x90#64 + 0x10#64 = p + 0xa0#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0xa0#64) _ 48 (by simp [h]) (by decide), show p + 0xa0#64 + 0x10#64 = p + 0xb0#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0xb0#64) _ 32 (by simp [h]) (by decide), show p + 0xb0#64 + 0x10#64 = p + 0xc0#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0xc0#64) _ 16 (by simp [h]) (by decide), show p + 0xc0#64 + 0x10#64 = p + 0xd0#64 by rw [BitVec.add_assoc]; rfl]
  simp only [List.drop_drop]
  rw [ptsTo_as_q128 (p + 0xd0#64) (bs.drop 208) (by simp [h])]

private theorem ptsTo_224_split14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (h : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have ha : ∀ k : Nat, (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := fun k => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 := ptsTo_224_split14 (base + BitVec.ofNat 64 off) bs h
  simpa only [ha] using h1

private theorem zext32_trunc32_of_bool01 {df : BitVec 64} (h : df = 0#64 ∨ df = 1#64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 df) = df := by
  rcases h with rfl | rfl <;> decide

private theorem add_one_beq_zero_iff (w : BitVec 64) :
    (w + 1#64 == 0#64) = true ↔ w = vecNoneNicheWord := by
  dsimp only [vecNoneNicheWord]; bv_solve

private theorem sub_one_beq_zero_iff (w : BitVec 64) :
    (w - 1#64 == 0#64) = true ↔ w = 1#64 := by
  bv_solve

private theorem condHolds_cs_add2 (w : BitVec 64) :
    ConditionHolds .CS (AtomSep.addPState (w - 1#64) 2#64) = decide (2 ^ 64 ≤ (w - 1#64).toNat + 2) := by
  unfold ConditionHolds AtomSep.addPState AtomSep.AddWithCarry
  generalize w - 1#64 = x
  by_cases h : 2 ^ 64 ≤ x.toNat + 2
  · rw [decide_eq_true h]
    have hmsb : (2#65 + BitVec.setWidth 65 x).msb = true := by
      have hx : x.toNat < 2 ^ 64 := x.isLt
      bv_solve
    simpa [Bool.toNat_false, Nat.add_zero] using hmsb
  · rw [decide_eq_false h]
    have hmsb : (2#65 + BitVec.setWidth 65 x).msb = false := by
      have hx : x.toNat < 2 ^ 64 := x.isLt
      bv_solve
    simpa [Bool.toNat_false, Nat.add_zero] using hmsb

private theorem dropFlag_valid (block : BitVec 64 → Nat → SepProp) (base df preVnWord : BitVec 64)
    (preVn : Option VersionNegotiationPB) (preV1 : V1State) :
    PreResidualOwn block base df preVnWord preVn preV1 ⊢
      ⌜df = 0#64 ∨ df = 1#64⌝ ∗ PreResidualOwn block base df preVnWord preVn preV1 := by
  by_cases h0 : df = 0#64
  · subst h0; exact pure_sepConj_intro_left (Or.inl rfl) Entails.rfl
  · unfold PreResidualOwn; simp only [h0, ↓reduceIte]
    refine pure_sepConj_elim_left fun h1 => ?_
    exact pure_sepConj_intro_left (Or.inr h1) (pure_sepConj_intro_left h1 Entails.rfl)

/-! ## 2. V1 Blocks (`B100..B101`, `B96..B99`, `B70..B71`, `B68..B69`, `B90..B91`, `B67`, `B66`, `B65`, `B64`, `B63`) -/

section V1Blocks

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {d : SpqrTopApiDeps F K onExit pl ctx m}

/-- `B100..B101`: drop `PqRatchetStatePBOwn` at `ab 0 + 0x790`, optionally dealloc `curVn` at
`ab 0 + 0x160`, and finish via `B38`. -/
private theorem v1_b100 (e : TopApiVDecEnv F K m d)
    {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State}
    {newStatePb : PqRatchetState} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 100 [.i64 curVnWord, .i64 dropFlag, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x600 ∗
        PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full newStatePb ∗
        ptsToUninit (e.ab 0 + 0x8f0#64) 0xa30 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_100) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_100, List.reverse]
  ir_steps
  ir_call (dropGlueSpec m.Heap (e.ab 0 + 0x790#64) 0x160
    (PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full newStatePb) pa sa d.dropPqSN)
  swap; exact ⟨rfl, e.ab0_off_bnd 0x790 0x160 (by decide)⟩
  ir_exists pa1; ir_pure_left hpa1
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x160 0xa30 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x600 0xb90 (by decide))
  ir_steps; ir_branch_bv hlt
  · ir_sep_apply (optVnWordOwn_drop_lt1 m.Block (e.ab 0 + 0x160#64) curVnWord curVn hlt)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide))
    exact IRReaches.conseq (by sep_frame) (cleanup_b38 e (pa := _) (sa := sa) (by omega) hsa)
  · apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_101) rfl
    dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_101, List.reverse]
    ir_open_inv (optVnWordOwn_prep_dealloc m.Block (e.ab 0 + 0x160#64) curVnWord curVn hlt)
      as [cap, bp, hvn, hpos, hlt63, hbp_nz]
    have ha168 : ptsToU64 ((e.ab 0 + 0x160#64) + 8#64) .full bp = ptsToU64 (e.ab 0 + 0x168#64) .full bp := by
      rw [BitVec.add_assoc]; rfl
    have ha170 : ptsToUninit ((e.ab 0 + 0x160#64) + 16#64) 32 = ptsToUninit (e.ab 0 + 0x170#64) 32 := by
      rw [BitVec.add_assoc]; rfl
    ir_sep_rw [ha168, ha170]
    subst hvn
    ir_steps
    ir_call (freeBlockBudgetSpec m.Heap m.Block bp cap pa1 sa d.deallocSN)
    ir_steps
    ir_sep_apply (forget_u64 (e.ab 0 + 0x160#64) (BitVec.ofNat 64 cap))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x168#64) bp)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x168 8 32 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 8 40 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide))
    exact IRReaches.conseq (by sep_frame) (cleanup_b38 e (pa := _) (sa := sa) (by omega) hsa)

set_option maxHeartbeats 800000 in
/-- `B96..B99`: serialize `States` + `Chain` -> `PqRatchetState::encode_to_vec`, write `Ok` result
to `sretPtr` (with optional empty-key buffer dealloc at `B99`), and hand off to `B100`. -/
private theorem v1_b96 (e : TopApiVDecEnv F K m d)
    {curVnWord dropFlag preVnWord keyCapW keyPtrW keyLenW : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State}
    {st1 : States spqrPolyApi (spqrAuthApi F)} {ch2 : Chain} {rawKey : List (BitVec 8)}
    {keyCap : Nat} {pa sa : Nat}
    (hkeyCap : keyCapW = BitVec.ofNat 64 keyCap)
    (hkeyLen : keyLenW = BitVec.ofNat 64 rawKey.length)
    (hkey_le : rawKey.length ≤ keyCap)
    (hkey_lt : keyCap < 2 ^ 63)
    (hkey_nz : keyPtrW ≠ 0#64)
    (hkey_bnd : keyPtrW.toNat + keyCap ≤ 2 ^ 64)
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok {
      state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState (pbToPqRatchetState {
        inner := some st1.into_pb
        versionNegotiation := none
        chain := some ch2.intoPb
      })
      key := if rawKey.isEmpty then none else some rawKey
    })
    (hpa_need : d.statesIntoPbPhys st1 + d.chainIntoPbPhys ch2 +
        d.encPhys (pbToPqRatchetState { inner := some st1.into_pb, versionNegotiation := none, chain := some ch2.intoPb }) ≤ pa)
    (hsa_need : d.statesIntoPbSlots st1 + d.chainIntoPbSlots ch2 +
        d.encSlots (pbToPqRatchetState { inner := some st1.into_pb, versionNegotiation := none, chain := some ch2.intoPb }) ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        pa - d.statesIntoPbPhys st1 - d.chainIntoPbPhys ch2 -
        d.encPhys (pbToPqRatchetState { inner := some st1.into_pb, versionNegotiation := none, chain := some ch2.intoPb }))
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        sa - d.statesIntoPbSlots st1 - d.chainIntoPbSlots ch2 -
        d.encSlots (pbToPqRatchetState { inner := some st1.into_pb, versionNegotiation := none, chain := some ch2.intoPb }))
    (hpa_max : pa ≤ e.physAvail) :
    TopApiReaches e 96 [.i64 e.sretPtr, .i64 keyLenW, .i64 keyCapW, .i64 keyPtrW,
        .i64 curVnWord, .i64 dropFlag, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x240 ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full st1 ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0xb28 ∗
        ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch2 ∗
        ptsToUninit (e.ab 0 + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        (if keyCap = 0 then emp
         else ptsTo keyPtrW .full rawKey ∗
           ptsToUninit (keyPtrW + BitVec.ofNat 64 rawKey.length) (keyCap - rawKey.length) ∗
           m.Block keyPtrW keyCap) ∗
        m.Heap pa sa) := by
  let newPb : PqRatchetState := pbToPqRatchetState {
    inner := some st1.into_pb
    versionNegotiation := none
    chain := some ch2.intoPb
  }
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_96) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_96, List.reverse]
  -- Split `0x770..0x1298` (`0xb28`) for `States::into_pb` (`0xb50`, `0xe0`) & `Chain::into_pb` (`0x7c0`, `0x50`)
  ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x3e0 0x748 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0xe0 0x668 (by decide))
  ir_steps
  ir_call (statesIntoPbSpec m.Heap m.Block (e.ab 0 + 0x3d0#64) (e.ab 0 + 0xb50#64) st1
    pa sa (d.statesIntoPbPhys st1) (d.statesIntoPbSlots st1) d.statesIntoPbSN)
  swap
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x3d0 0x3a0 (by decide), e.ab0_off_al8 0x3d0 (by decide) (by decide),
      e.ab0_off_bnd 0xb50 0xe0 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide), by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x50 0x390 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7c0 0x50 0x340 (by decide))
  ir_steps
  have hch_max : 112 * ch2.links.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
    opt_req_le_max_of_phys_avail (pa := e.physAvail)
      (le_trans (d.chainIntoPb_phys_ge ch2) (by omega)) e.hmax
  ir_call (chainIntoPbCallSpec m.Heap m.Block (e.ab 0 + 0x1298#64) (e.ab 0 + 0x7c0#64) ch2
    pa1 sa1 (d.chainIntoPbPhys ch2) (d.chainIntoPbSlots ch2) d.chainIntoPbSN)
  swap
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x1298 0x58 (by decide), e.ab0_off_al8 0x1298 (by decide) (by decide),
      e.ab0_off_bnd 0x7c0 0x50 (by decide), e.ab0_off_al8 0x7c0 (by decide) (by decide),
      hch_max, by omega, by omega⟩
  ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
  -- Relocate `V1StatePBOwn` (`0xe0 = 224` B) from `0xb50..0xc30` to `0x810..0x8f0`
  ir_open_inv (e.hrel.reloc_v1_pb st1.into_pb (e.ab 0 + 0xb50#64) (e.ab0_off_bnd 0xb50 0xe0 (by decide)))
    as [v1Bs, H_v1, hv1Len, hv1Repack]
  ir_sep_rw [ptsTo_224_split14_off (e.ab 0) 0xb50 v1Bs hv1Len]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x20 0x30 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x8 0x28 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x810 0xe0 0x260 (by decide))
  -- Split `0x810..0x8f0` into 14 16B slots for the stores
  have split14_off : ∀ (base : BitVec 64) (off : Nat),
      ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 ⊢
        ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x40)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x50)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x60)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x70)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x80)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x90)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0xa0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xb0)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0xc0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xd0)) 16 := fun base off => by
    have h1 := uninit_split_off base off 16 208 (by decide)
    have h2 := uninit_split_off base (off + 16) 16 192 (by decide)
    have h3 := uninit_split_off base (off + 32) 16 176 (by decide)
    have h4 := uninit_split_off base (off + 48) 16 160 (by decide)
    have h5 := uninit_split_off base (off + 64) 16 144 (by decide)
    have h6 := uninit_split_off base (off + 80) 16 128 (by decide)
    have h7 := uninit_split_off base (off + 96) 16 112 (by decide)
    have h8 := uninit_split_off base (off + 112) 16 96 (by decide)
    have h9 := uninit_split_off base (off + 128) 16 80 (by decide)
    have h10 := uninit_split_off base (off + 144) 16 64 (by decide)
    have h11 := uninit_split_off base (off + 160) 16 48 (by decide)
    have h12 := uninit_split_off base (off + 176) 16 32 (by decide)
    have h13 := uninit_split_off base (off + 192) 16 16 (by decide)
    refine Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
      (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _
      (Entails.trans h5 (sepConj_mono_right _ (Entails.trans h6 (sepConj_mono_right _
      (Entails.trans h7 (sepConj_mono_right _ (Entails.trans h8 (sepConj_mono_right _
      (Entails.trans h9 (sepConj_mono_right _ (Entails.trans h10 (sepConj_mono_right _
      (Entails.trans h11 (sepConj_mono_right _ (Entails.trans h12 (sepConj_mono_right _ h13)))))))))))))))))))))))
  ir_sep_apply (split14_off (e.ab 0) 0x810)
  ir_steps
  -- Reassemble `ptsTo (ab0 + 0x810) .full v1Bs` and forget `0xb50..0xc30`
  simp only [word128OfBytesLE_leBytes128]
  have hrejoin_v1 :
      (ptsTo (e.ab 0 + 0x810#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x820#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x830#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 32).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x840#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 48).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x850#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 64).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x860#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 80).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x870#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 96).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x880#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 112).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x890#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8a0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 144).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8b0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 160).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8c0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 176).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8d0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 192).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8e0#64) .full (leBytes128 (word128OfBytesLE (v1Bs.drop 208) 0))) ⊢
      ptsTo (e.ab 0 + 0x810#64) .full v1Bs := by
    rw [ptsTo_224_split14_off (e.ab 0) 0x810 v1Bs hv1Len]; exact Entails.rfl
  have hforget_src :
      (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb60#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 32).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb80#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 48).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb90#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 64).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xba0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 80).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbb0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 96).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbc0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 112).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbd0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbe0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 144).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbf0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 160).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xc00#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 176).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xc10#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 192).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xc20#64) .full (leBytes128 (word128OfBytesLE (v1Bs.drop 208) 0))) ⊢
      |==> ptsToUninit (e.ab 0 + 0xb50#64) 0xe0 := by
    rw [← ptsTo_224_split14_off (e.ab 0) 0xb50 v1Bs hv1Len]; exact forget_ptsTo hv1Len
  ir_sep_apply hrejoin_v1
  ir_sep_apply hforget_src
  ir_sep_apply (hv1Repack (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0 (by decide)))
  -- Pack `PqRatchetStatePBOwn` at `0x790`
  ir_materialize_uninit (e.ab 0 + 0x798#64), vnTail, hvnTail
  have hpack_pq :
      (ptsToU64 (e.ab 0 + 0x790#64) .full 0xffffffffffffffff#64 ∗
        ptsTo (e.ab 0 + 0x798#64) .full vnTail ∗
        ChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full ch2.intoPb ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x810#64) .full st1.into_pb) ⊢
      PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full newPb := by
    have hvnNone : (ptsToU64 (e.ab 0 + 0x790#64) .full 0xffffffffffffffff#64 ∗
        ptsTo (e.ab 0 + 0x798#64) .full vnTail) ⊢
        OptVersionNegotiationPBOwn m.Block (e.ab 0 + 0x790#64) .full none := by
      unfold OptVersionNegotiationPBOwn
      refine Entails.trans ?_ (sepExists_intro _ vnTail)
      refine pure_sepConj_intro_left ⟨e.ab0_off_bnd 0x790 0x30 (by decide), hvnTail⟩ ?_
      have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha798]; exact Entails.rfl
    have hchSome : ChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full ch2.intoPb ⊢
        OptChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full (some ch2.intoPb) := Entails.rfl
    have hv1Some : V1StatePBOwn m.Block (e.ab 0 + 0x810#64) .full st1.into_pb ⊢
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x810#64) .full (some (.v1 st1.into_pb)) := Entails.rfl
    unfold PqRatchetStatePBOwn
    dsimp only [newPb, pbToPqRatchetState]
    have ha7c0 : (e.ab 0 + 0x790#64) + 0x30#64 = e.ab 0 + 0x7c0#64 := by rw [BitVec.add_assoc]; rfl
    have ha810 : (e.ab 0 + 0x790#64) + 0x80#64 = e.ab 0 + 0x810#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha7c0, ha810]
    refine pure_sepConj_intro_left (e.ab0_off_bnd 0x790 0x160 (by decide)) ?_
    refine Entails.trans ?_ (sepConj_mono hvnNone (sepConj_mono hchSome hv1Some))
    sep_frame
  ir_sep_apply hpack_pq
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x18 0xc8 (by decide))
  have henc_lt : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length < 2 ^ 62 :=
    recv_encode_len_lt F K e.hstate_lt32 hrecv
  ir_call (pqRatchetEncodeToVecSpec m.Heap m.Block (e.ab 0 + 0xb50#64) (e.ab 0 + 0x790#64) .full newPb
    pa2 sa2 (d.encPhys newPb) (d.encSlots newPb) d.encSN)
  swap
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0xb50 24 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
      e.ab0_off_bnd 0x790 0x160 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide),
      henc_lt, by dsimp only [newPb]; omega, by dsimp only [newPb]; omega⟩
  ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
  dsimp only [newPb] at hpa3 hsa3
  -- Copy `SpqrByteVecOwn` (`24` B) from `0xb50..0xb68` to `sretPtr..sretPtr+0x18` (and dead spill `0x12f0..0x1308`)
  dsimp only [SpqrByteVecOwn]
  ir_exists encCap; ir_exists encPtr
  ir_pure_left ⟨_, henc_le, henc_lt63, henc_nz, henc_bnd⟩
  simp only [↓reduceIte]
  let encW16 : BitVec 128 := word128OfBytesLE (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encPtr) 0
  have henc_w16 : leBytes128 encW16 = leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encPtr := by
    dsimp only [encW16]
    rw [leBytes128_word128OfBytesLE (by simp [leBytes64_length]), List.drop_zero,
      List.take_of_length_le (by simp [leBytes64_length])]
  have henc_pair : ∀ (p : BitVec 64),
      (ptsToU64 p .full (BitVec.ofNat 64 encCap) ∗ ptsToU64 (p + 8#64) .full encPtr) =
      ptsTo p .full (leBytes128 encW16) := fun p => by
    unfold ptsToU64; rw [henc_w16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
  have ha_12f0 : e.ab 0 + BitVec.ofInt 64 4896 + 0xffffffffffffffd0#64 = e.ab 0 + 0x12f0#64 := by bv_solve
  have ha_1300 : e.ab 0 + BitVec.ofInt 64 4896 + 0xffffffffffffffe0#64 = e.ab 0 + 0x1300#64 := by bv_solve
  ir_sep_rw [henc_pair (e.ab 0 + 0xb50#64)]
  simp only [BitVec.add_assoc]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x1300 0x8 0x18 (by decide))
  ir_sep_apply (uninit_split e.sretPtr 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off e.sretPtr 0x10 0x8 0x18 (by decide))
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  -- Helper: clean up dead `0xb50`/`0xb60`/`0x12f0`/`0x1300` and pack `SpqrByteVecOwn` at `sretPtr`
  have hsret_vec :
      (ptsTo e.sretPtr .full (leBytes128 encW16) ∗
        ptsToU64 (e.sretPtr + 0x10#64) .full (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length) ∗
        (if encCap = 0 then emp
         else ptsTo encPtr .full (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) ∗
           ptsToUninit (encPtr + BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length)
             (encCap - (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length) ∗
           m.Block encPtr encCap)) ⊢
      SpqrByteVecOwn m.Block e.sretPtr .full (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) := by
    rw [← henc_pair e.sretPtr]
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ encCap)
    refine Entails.trans ?_ (sepExists_intro _ encPtr)
    have hsret_bnd := e.hsret_bnd
    refine pure_sepConj_intro_left ⟨by omega, henc_le, henc_lt63, henc_nz, henc_bnd⟩ ?_
    simp only [↓reduceIte]; sep_frame
  -- Branch on `keyLenW == 0` (`B98` = `none` key, `B97` = `some rawKey`)
  subst hkeyCap hkeyLen
  ir_branch_bv hkey0
  · -- `rawKey.length = 0` -> `B98`
    ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) encW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) encW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x1300#64) (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0xc8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0xe0 0x668 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x748 0x88 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x8f0 0x260 0x7d0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x3d0 0x3a0 0x20 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x240 0x3c0 (by decide))
    ir_sep_apply hsret_vec
    have hlen0 : rawKey.length = 0 := by
      have h1 : (BitVec.ofNat 64 rawKey.length).toNat = 0 := congrArg BitVec.toNat (beq_iff_eq.mp hkey0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
    have hnil : rawKey = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_98) rfl
    dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_98, List.reverse]
    ir_sep_apply (uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide))
    ir_steps
    ir_branch_bv hcap0
    · ir_materialize_uninit (e.sretPtr + 0x20#64), optTail, hoptTail
      have hopt_none :
          (ptsToU64 (e.sretPtr + 0x18#64) .full 0xffffffffffffffff#64 ∗
            ptsTo (e.sretPtr + 0x20#64) .full optTail) ⊢
          SpqrOptByteVecOwn m.Block (e.sretPtr + 0x18#64) .full none := by
        unfold SpqrOptByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ optTail)
        have hsret18 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
          have := e.hsret_bnd; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        refine pure_sepConj_intro_left ⟨hsret18, hoptTail⟩ ?_
        have ha20 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha20]; exact Entails.rfl
      ir_sep_apply hopt_none
      ir_sep_apply (pack_recvResult_ok_full m.Block e.sretPtr
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) none e.hsret_bnd)
      have hrecv' : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
          .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb, key := none } := by
        simpa [newPb] using hrecv
      rw [← hrecv']
      have hc0 : keyCap = 0 := by
        have h1 : (BitVec.ofNat 64 keyCap).toNat = 0 := congrArg BitVec.toNat (beq_iff_eq.mp hcap0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
      subst hc0; simp only [↓reduceIte]
      exact IRReaches.conseq (by sep_frame) (v1_b100 e (pa := pa3) (sa := sa3) (by omega) (by omega))
    · ir_materialize_uninit (e.sretPtr + 0x20#64), optTail, hoptTail
      have hopt_none :
          (ptsToU64 (e.sretPtr + 0x18#64) .full 0xffffffffffffffff#64 ∗
            ptsTo (e.sretPtr + 0x20#64) .full optTail) ⊢
          SpqrOptByteVecOwn m.Block (e.sretPtr + 0x18#64) .full none := by
        unfold SpqrOptByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ optTail)
        have hsret18 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
          have := e.hsret_bnd; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        refine pure_sepConj_intro_left ⟨hsret18, hoptTail⟩ ?_
        have ha20 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha20]; exact Entails.rfl
      ir_sep_apply hopt_none
      ir_sep_apply (pack_recvResult_ok_full m.Block e.sretPtr
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) none e.hsret_bnd)
      have hrecv' : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
          .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb, key := none } := by
        simpa [newPb] using hrecv
      rw [← hrecv']
      have hc_ne : keyCap ≠ 0 := fun h => by subst h; simp at hcap0
      simp only [hc_ne, ↓reduceIte, List.length_nil, Nat.sub_zero]
      apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_99) rfl
      dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_99, List.reverse]
      ir_sep_apply (show ptsTo keyPtrW .full ([] : List (BitVec 8)) ∗
          ptsToUninit (keyPtrW + BitVec.ofNat 64 0) keyCap ⊢ ptsToUninit keyPtrW keyCap by
        simp only [AtomSep.ptsTo_nil, BitVec.add_zero]; sep_frame)
      ir_steps
      ir_call (freeBlockBudgetSpec m.Heap m.Block keyPtrW keyCap pa3 sa3 d.deallocSN)
      ir_steps
      exact IRReaches.conseq (by sep_frame)
        (v1_b100 e (pa := pa3 + VerifiedLibraries.Mallocng.Pure.freePhysRefund keyCap) (sa := sa3)
          (by omega) (by omega))
  · -- `rawKey.length ≠ 0` -> `B97`
    ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) encW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) encW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x1300#64) (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0xc8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0xe0 0x668 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x748 0x88 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x8f0 0x260 0x7d0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x3d0 0x3a0 0x20 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x240 0x3c0 (by decide))
    ir_sep_apply hsret_vec
    have hlen_ne : rawKey.length ≠ 0 := fun h => by rw [h] at hkey0; simp at hkey0
    have hisEmpty : rawKey.isEmpty = false := by
      cases rawKey with
      | nil => exact absurd rfl hlen_ne
      | cons _ _ => rfl
    apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_97) rfl
    dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_97, List.reverse]
    ir_sep_apply (uninit_split_off e.sretPtr 0x18 0x10 0x8 (by decide))
    ir_steps
    have hopt_some :
        (ptsToU64 (e.sretPtr + 0x18#64) .full (BitVec.ofNat 64 keyCap) ∗
          ptsToU64 (e.sretPtr + 0x20#64) .full keyPtrW ∗
          ptsToU64 (e.sretPtr + 0x28#64) .full (BitVec.ofNat 64 rawKey.length) ∗
          (if keyCap = 0 then emp
           else ptsTo keyPtrW .full rawKey ∗
             ptsToUninit (keyPtrW + BitVec.ofNat 64 rawKey.length) (keyCap - rawKey.length) ∗
             m.Block keyPtrW keyCap)) ⊢
        SpqrOptByteVecOwn m.Block (e.sretPtr + 0x18#64) .full (some rawKey) := by
      unfold SpqrOptByteVecOwn SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ keyCap)
      refine Entails.trans ?_ (sepExists_intro _ keyPtrW)
      have hsret18 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
        have := e.hsret_bnd; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      refine pure_sepConj_intro_left ⟨hsret18, hkey_le, hkey_lt, hkey_nz, hkey_bnd⟩ ?_
      have ha20 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have ha28 : (e.sretPtr + 0x18#64) + 16#64 = e.sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha20, ha28]; simp only [↓reduceIte]; sep_frame
    ir_sep_apply hopt_some
    ir_sep_apply (pack_recvResult_ok_full m.Block e.sretPtr
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) (some rawKey) e.hsret_bnd)
    have hrecv' : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
        .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb, key := some rawKey } := by
      simpa [newPb, hisEmpty] using hrecv
    rw [← hrecv']
    exact IRReaches.conseq (by sep_frame) (v1_b100 e (pa := pa3) (sa := sa3) (by omega) (by omega))

/-- `B70..B71`: `Chain::recv_key`, returning error via `B71 -> B92` or continuing on `Ok` to `B96`. -/
private theorem v1_b70 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch0 ch1 : Chain}
    {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hch1 : (match rOut.key with
      | some es => ch0.addEpoch (spqrHkdfWith F) es
      | none => .ok ch0) = .ok ch1)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_rk : d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index ≤ pa)
    (hsa_rk : d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index ≤ sa)
    (hpa_err : ∀ err, SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .error (.err err) →
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index)
    (hsa_err : ∀ err, SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .error (.err err) →
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index)
    (hpa_ok : ∀ ch2 rawKey, SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .ok (ch2, rawKey) →
      let newPb := pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb }
      d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 + d.encPhys newPb ≤
        pa - d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        (pa - d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index) - d.statesIntoPbPhys rOut.state - d.chainIntoPbPhys ch2 - d.encPhys newPb)
    (hsa_ok : ∀ ch2 rawKey, SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .ok (ch2, rawKey) →
      let newPb := pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb }
      d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 + d.encSlots newPb ≤
        sa - d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        (sa - d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index) - d.statesIntoPbSlots rOut.state - d.chainIntoPbSlots ch2 - d.encSlots newPb)
    (hpa_le : pa ≤ e.physAvail) :
    TopApiReaches e 70 [.i64 (mp.epoch - 1#64), .i64 (BitVec.zeroExtend 64 mp.index),
        .i64 dropFlag, .i64 e.sretPtr, .i64 curVnWord, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x240 ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0xb28 ∗
        ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch1 ∗
        ptsToUninit (e.ab 0 + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        m.Heap pa sa) := by
  have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
  have hnp_rk := recvV1Post_recvKey_not_panic F K hnp_v1 hinner hdes hfp hsr hep hcf hch1
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_70) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_70, List.reverse]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x20 0xb08 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x20 0xae8 (by decide))
  ir_steps
  ir_call (chainRecvKeySpec F m.Heap m.Block (e.ab 0 + 0x790#64) (e.ab 0 + 0x1298#64)
    ch1 (mp.epoch - 1#64) mp.index pa sa
    (d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index)
    (d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index) d.chainRecvKeySN)
  swap
  · exact ⟨rfl, rfl, rfl, by bv_solve,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
      e.ab0_off_nz 0x1298 (by decide), e.ab0_off_al8 0x1298 (by decide) (by decide), e.ab0_off_bnd 0x1298 0x58 (by decide),
      hnp_rk, hpa_rk, hsa_rk⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  cases hrk : SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
  | error e1 =>
    cases e1 with
    | panic p => rw [hrk] at hnp_rk; exact Bool.noConfusion hnp_rk
    | err err =>
      dsimp only [ChainRecvKeyPostOwn, ByteVecResultOwn]
      ir_exists chErr
      have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
      simp only [ha798]
      ir_open_inv (e.hrel.reloc_err err (e.ab 0 + 0x798#64) (e.ab0_off_bnd 0x798 24 (by decide)))
        as [errBs, H_err, herrLen, herrRepack]
      have herr_split : ptsTo (e.ab 0 + 0x798#64) .full errBs =
          (ptsToU64 (e.ab 0 + 0x798#64) .full (word64OfBytesLE (errBs.take 8) 0) ∗
            ptsToU64 (e.ab 0 + 0x7a0#64) .full (word64OfBytesLE ((errBs.drop 8).take 8) 0) ∗
            ptsToU64 (e.ab 0 + 0x7a8#64) .full (word64OfBytesLE (errBs.drop 16) 0)) := by
        rw [ptsTo_split_len (e.ab 0 + 0x798#64) errBs 8 16 herrLen (by decide),
          ptsTo_split_len (e.ab 0 + 0x798#64 + BitVec.ofNat 64 8) (errBs.drop 8) 8 8 (by simp [herrLen]) (by decide)]
        rw [show e.ab 0 + 0x798#64 + BitVec.ofNat 64 8 = e.ab 0 + 0x7a0#64 by rw [BitVec.add_assoc]; rfl,
          show e.ab 0 + 0x7a0#64 + BitVec.ofNat 64 8 = e.ab 0 + 0x7a8#64 by rw [BitVec.add_assoc]; rfl]
        simp only [List.drop_drop]
        rw [ptsTo_as_u64 (e.ab 0 + 0x798#64) (errBs.take 8) (by simp [herrLen]),
          ptsTo_as_u64 (e.ab 0 + 0x7a0#64) ((errBs.drop 8).take 8) (by simp [herrLen]),
          ptsTo_as_u64 (e.ab 0 + 0x7a8#64) (errBs.drop 16) (by simp [herrLen])]
      ir_sep_rw [herr_split]
      ir_steps; ir_branch_bv hne
      · exfalso; simp at hne
      · -- `B71`
        apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_71) rfl
        dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_71, List.reverse]
        ir_sep_apply (uninit_split e.sretPtr 0x10 0x20 (by decide))
        ir_sep_apply (uninit_split_off e.sretPtr 0x10 0x10 0x10 (by decide))
        ir_steps
        -- Forget `0x790..0x7b0`
        ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) 1#64)
        ir_sep_apply (forget_u64 (e.ab 0 + 0x798#64) (word64OfBytesLE (errBs.take 8) 0))
        ir_sep_apply (forget_u64 (e.ab 0 + 0x7a0#64) (word64OfBytesLE ((errBs.drop 8).take 8) 0))
        ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE (errBs.drop 16) 0))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x7a0 8 8 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 8 16 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 8 24 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0xae8 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x20 0xb08 (by decide))
        -- `drop_glue<Chain>` at `0x1298` and `drop_glue<States>` at `0x3d0`
        ir_call (dropGlueSpec m.Heap (e.ab 0 + 0x1298#64) 88
          (ChainOwn m.Block (e.ab 0 + 0x1298#64) .full chErr) pa1 sa1 d.dropChainSN)
        swap; exact ⟨rfl, e.ab0_off_bnd 0x1298 88 (by decide)⟩
        ir_exists pa2; ir_pure_left hpa2
        ir_steps
        ir_call (dropGlueSpec m.Heap (e.ab 0 + 0x3d0#64) 0x3a0
          (StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state) pa2 sa1 d.dropStatesSN)
        swap; exact ⟨rfl, e.ab0_off_bnd 0x3d0 0x3a0 (by decide)⟩
        ir_exists pa3; ir_pure_left hpa3
        ir_steps
        -- Merge `0x190..0x1320`
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0xb28 0x88 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x3d0 0x3a0 0xbb0 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x240 0xf50 (by decide))
        -- Pack error at `sretPtr`
        ir_materialize_uninit (e.sretPtr + 0x20#64), resTail, hresTail
        have herr_pack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 (word64OfBytesLE (errBs.take 8) 0) ++
              leBytes64 (word64OfBytesLE ((errBs.drop 8).take 8) 0) ++
              leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗ H_err) ⊢ SpqrErrorOwn dst .full err := by
          intro dst hdst
          rw [leBytes64_word64OfBytesLE (by simp [herrLen]),
            leBytes64_word64OfBytesLE (by simp [herrLen]),
            leBytes64_word64OfBytesLE (by simp [herrLen])]
          simp only [List.drop_zero, List.take_of_length_le (show (errBs.take 8).length ≤ 8 by simp [herrLen]),
            List.take_of_length_le (show ((errBs.drop 8).take 8).length ≤ 8 by simp [herrLen]),
            List.take_of_length_le (show (errBs.drop 16).length ≤ 8 by simp [herrLen])]
          have hcat : errBs.take 8 ++ (errBs.drop 8).take 8 ++ errBs.drop 16 = errBs := by
            have h1 : (errBs.drop 8).take 8 ++ errBs.drop 16 = errBs.drop 8 := by
              simpa [List.drop_drop] using List.take_append_drop 8 (errBs.drop 8)
            rw [List.append_assoc, h1, List.take_append_drop]
          rw [hcat]; exact herrRepack dst hdst
        have hrecv_err := recvV1Post_recvKey_err F K hinner hdes hfp hsr hep hcf hch1 hrk
        rw [← hrecv_eq] at hrecv_err
        ir_sep_apply (pack_sret_err_8_8_8 m.Block e.sretPtr err _ _ _ resTail H_err e.hsret_bnd hresTail herr_pack)
        rw [← hrecv_err, zext32_trunc32_of_bool01 hdf]
        have hpa_e := hpa_err err hrk
        have hsa_e := hsa_err err hrk
        exact IRReaches.conseq (by sep_frame) (cleanup_b92 e (pa := pa3) (sa := sa1) (by omega) (by omega))
  | ok p =>
    rcases p with ⟨ch2, rawKey⟩
    dsimp only [ChainRecvKeyPostOwn, ByteVecResultOwn, SpqrByteVecOwn]
    ir_exists keyCap; ir_exists keyPtr
    ir_pure_left ⟨_, hkey_le, hkey_lt, hkey_nz, hkey_bnd⟩
    simp only [↓reduceIte]
    have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
    have ha7a0 : e.ab 0 + 0x798#64 + 8#64 = e.ab 0 + 0x7a0#64 := by rw [BitVec.add_assoc]; rfl
    have ha7a8 : e.ab 0 + 0x798#64 + 16#64 = e.ab 0 + 0x7a8#64 := by rw [BitVec.add_assoc]; rfl
    simp only [ha798, ha7a0, ha7a8]
    ir_steps; ir_branch_bv hne
    · -- Forget `0x790..0x7b0` and merge `0x770..0x1298`
      ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) 0#64)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x798#64) (BitVec.ofNat 64 keyCap))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x7a0#64) keyPtr)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) (BitVec.ofNat 64 rawKey.length))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x7a0 8 8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 8 16 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 8 24 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0xae8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x20 0xb08 (by decide))
      have hrecv_ok := recvV1Post_ok F K hinner hdes hfp hsr hep hcf hch1 hrk
      rw [← hrecv_eq] at hrecv_ok
      obtain ⟨hpa_need, hpa_fin⟩ := hpa_ok ch2 rawKey hrk
      obtain ⟨hsa_need, hsa_fin⟩ := hsa_ok ch2 rawKey hrk
      rw [zext32_trunc32_of_bool01 hdf]
      ir_sep_apply (m.Heap_mono hpa1 hsa1)
      exact IRReaches.conseq (by sep_frame)
        (v1_b96 e rfl rfl hkey_le hkey_lt hkey_nz hkey_bnd hrecv_ok
          (by omega) (by omega) (by omega) (by omega) (by omega))
    · exfalso; simp at hne

/-- `B68..B69`: reassemble `ChainOwn` at `ab 0 + 0x1298`, optionally invoke `Chain::add_epoch`
(`B69`), and continue at `B70`. -/
private theorem v1_b68 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch0 : Chain}
    {esW0 esW1 curVnWord dropFlag preVnWord chW0 : BitVec 64} {esQ2 : BitVec 128}
    {chBs : List (BitVec 8)} {H_ch : SepProp}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hes_tag : esW0 = vecNoneNicheWord ↔ rOut.key = none)
    (hch_len : chBs.length = 80)
    (hch_repack : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full chW0 ∗ ptsTo (dst + 8#64) .full chBs ∗ H_ch) ⊢ ChainOwn m.Block dst .full ch0)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_after : (match rOut.key with
      | some es => d.chainAddEpochPhys ch0 es +
          (match ch0.addEpoch (spqrHkdfWith F) es with
           | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                    d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
           | .error _ => 0)
      | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
          (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
           | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
               d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
           | .error _ => 0)) ≤ pa)
    (hsa_after : (match rOut.key with
      | some es => d.chainAddEpochSlots ch0 es +
          (match ch0.addEpoch (spqrHkdfWith F) es with
           | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                    d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
           | .error _ => 0)
      | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
          (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
           | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
               d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
           | .error _ => 0)) ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - (match rOut.key with
        | some es => d.chainAddEpochPhys ch0 es +
            (match ch0.addEpoch (spqrHkdfWith F) es with
             | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                 (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                  | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                      d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                  | .error _ => 0)
             | .error _ => 0)
        | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
            (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
             | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                 d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
             | .error _ => 0)))
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - (match rOut.key with
        | some es => d.chainAddEpochSlots ch0 es +
            (match ch0.addEpoch (spqrHkdfWith F) es with
             | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                 (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                  | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                      d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                  | .error _ => 0)
             | .error _ => 0)
        | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
            (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
             | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                 d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
             | .error _ => 0)))
    (hpa_le : pa ≤ e.physAvail) :
    TopApiReaches e 68 [.i64 esW0, .i64 mp.epoch, .i64 chW0,
        .i64 (BitVec.zeroExtend 64 mp.index), .i64 dropFlag, .i64 esW1,
        .i64 e.sretPtr, .i64 curVnWord, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x230 ∗
        ptsTo (e.ab 0 + 0x3c0#64) .full (leBytes128 esQ2) ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0x40 ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7c0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7d0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x7e0#64) .full (word64OfBytesLE (chBs.drop 72) 0) ∗
        ptsToUninit (e.ab 0 + 0x7e8#64) 0x368 ∗
        ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0xb60#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗
        H_ch ∗ OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_68) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_68, List.reverse]
  -- Split `0xb68..0x1320` (`0x7b8`) to expose `0x1298..0x12f0` (`0x58` B for `ChainOwn`)
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb68 0x730 0x88 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x1298 0x8 0x80 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12a0 0x10 0x70 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12b0 0x8 0x68 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12b8 0x20 0x48 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12d8 0x10 0x38 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12e8 0x8 0x30 (by decide))
  ir_steps
  -- Reassemble `ChainOwn` at `0x1298` and forget dead `0x7b0..0x7e8`, `0xb50..0xb68` inside each branch
  simp only [word128OfBytesLE_leBytes128]
  have hch_pack :
      (ptsToU64 (e.ab 0 + 0x1298#64) .full chW0 ∗
        ptsTo (e.ab 0 + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x12b0#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0x12b8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x12b8#64 + 16#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x12d8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x12e8#64) .full (word64OfBytesLE (chBs.drop 72) 0) ∗ H_ch) ⊢
      ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch0 := by
    have hs := ptsTo_80_split (e.ab 0 + 0x12a0#64) chBs hch_len
    simp only [BitVec.add_assoc] at hs
    have hjoin :
        (ptsTo (e.ab 0 + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x12b0#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
          ptsTo (e.ab 0 + 0x12b8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x12b8#64 + 16#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x12d8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x12e8#64) .full (word64OfBytesLE (chBs.drop 72) 0)) ⊢
        ptsTo ((e.ab 0 + 0x1298#64) + 8#64) .full chBs := by
      have ha1 : (e.ab 0 + 0x1298#64) + 8#64 = e.ab 0 + 0x12a0#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : (e.ab 0 + 0x12b8#64) + 16#64 = e.ab 0 + 0x12c8#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1, ha2, hs]; exact Entails.rfl
    refine Entails.trans ?_ (hch_repack (e.ab 0 + 0x1298#64) (e.ab0_off_bnd 0x1298 0x58 (by decide)))
    refine sepConj_mono_right _ (Entails.trans ?_ (sepConj_mono_left _ hjoin))
    sep_frame
  -- Branch on `esW0 + 1 == 0` (`EQ` -> `rOut.key = none`, `NE` -> `rOut.key = some es`)
  ir_branch_bv hbr
  · ir_sep_apply hch_pack
    ir_sep_apply (forget_q128 (e.ab 0 + 0x7b0#64) (word128OfBytesLE ((chBs.drop 24).take 16) 0))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x7c0#64) (word128OfBytesLE ((chBs.drop 40).take 16) 0))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x7d0#64) (word128OfBytesLE ((chBs.drop 56).take 16) 0))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x7e0#64) (word64OfBytesLE (chBs.drop 72) 0))
    ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) (word128OfBytesLE (chBs.take 16) 0))
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) (word64OfBytesLE ((chBs.drop 16).take 8) 0))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7d0 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7c0 0x10 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7b0 0x10 0x28 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7b0 0x38 0x368 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x40 0x3a0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x730 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x3e0 0x748 (by decide))
    have hnone : rOut.key = none := hes_tag.mp ((add_one_beq_zero_iff esW0).mp hbr)
    rw [hnone] at hpa_after hsa_after hpa_fin hsa_fin ⊢
    dsimp only at hpa_after hsa_after hpa_fin hsa_fin
    dsimp only [OptEpochResidualOwn]
    ir_pure_left _
    ir_sep_apply (forget_q128 (e.ab 0 + 0x3c0#64) esQ2)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x230 0x10 (by decide))
    exact IRReaches.conseq (by sep_frame)
      (v1_b70 e hrecv_eq hinner hdes hfp hsr hep hcf (by rw [hnone]) hdf
        (by omega) (by omega)
        (fun err hrk => by rw [hrk] at hpa_fin; simp only [Nat.add_zero] at hpa_fin; omega)
        (fun err hrk => by rw [hrk] at hsa_fin; simp only [Nat.add_zero] at hsa_fin; omega)
        (fun ch2 rk hrk => by rw [hrk] at hpa_after hpa_fin; simp only [Nat.add_assoc] at hpa_after hpa_fin ⊢; exact ⟨by omega, by omega⟩)
        (fun ch2 rk hrk => by rw [hrk] at hsa_after hsa_fin; simp only [Nat.add_assoc] at hsa_after hsa_fin ⊢; exact ⟨by omega, by omega⟩)
        hpa_le)
  · ir_sep_apply hch_pack
    ir_sep_apply (forget_q128 (e.ab 0 + 0x7b0#64) (word128OfBytesLE ((chBs.drop 24).take 16) 0))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x7c0#64) (word128OfBytesLE ((chBs.drop 40).take 16) 0))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x7d0#64) (word128OfBytesLE ((chBs.drop 56).take 16) 0))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x7e0#64) (word64OfBytesLE (chBs.drop 72) 0))
    ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) (word128OfBytesLE (chBs.take 16) 0))
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) (word64OfBytesLE ((chBs.drop 16).take 8) 0))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7d0 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7c0 0x10 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7b0 0x10 0x28 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7b0 0x38 0x368 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x40 0x3a0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x730 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x3e0 0x748 (by decide))
    have hne : esW0 ≠ vecNoneNicheWord := fun h => by
      have h1 := (add_one_beq_zero_iff esW0).mpr h; rw [h1] at hbr; cases hbr
    cases hkey : rOut.key with
    | none => exact absurd (hes_tag.mpr hkey) hne
    | some es =>
      have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
      obtain ⟨ch1, hadd⟩ := recvV1Post_addEpoch_ok F K hnp_v1 hinner hdes hfp hsr hep hcf hkey
      rw [hkey] at hpa_after hsa_after hpa_fin hsa_fin
      simp only at hpa_after hsa_after hpa_fin hsa_fin
      rw [hadd] at hpa_after hsa_after hpa_fin hsa_fin
      simp only [Nat.add_assoc] at hpa_after hsa_after hpa_fin hsa_fin
      apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_69) rfl
      dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_69, List.reverse]
      ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x20 0xb08 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x8 0xb00 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x798 0x8 0xaf8 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x7a0 0x10 0xae8 (by decide))
      ir_steps
      simp only [word128OfBytesLE_leBytes128]
      -- Pack `EpochSecretOwn` at `0x790`
      have hes_pack :
          (ptsToU64 (e.ab 0 + 0x790#64) .full esW0 ∗
            ptsToU64 (e.ab 0 + 0x798#64) .full esW1 ∗
            ptsTo (e.ab 0 + 0x7a0#64) .full (leBytes128 esQ2) ∗
            OptEpochResidualOwn m.Block esW0 esW1 esQ2 (some es)) ⊢
          EpochSecretOwn m.Block (e.ab 0 + 0x790#64) .full es := by
        have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
        have ha7a0 : (e.ab 0 + 0x790#64) + 16#64 = e.ab 0 + 0x7a0#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha798, ← ha7a0]
        exact optEpochResidual_repack_some m.Block (e.ab 0 + 0x790#64) esW0 esW1 esQ2 es
          (e.ab0_off_bnd 0x790 0x20 (by decide))
      ir_sep_apply hes_pack
      ir_call (chainAddEpochSpec F m.Heap m.Block (e.ab 0 + 0x1298#64) (e.ab 0 + 0x790#64)
        ch0 ch1 es pa sa (d.chainAddEpochPhys ch0 es) (d.chainAddEpochSlots ch0 es) d.chainAddEpochSN)
      swap
      · exact ⟨rfl, rfl,
          e.ab0_off_nz 0x1298 (by decide), e.ab0_off_al8 0x1298 (by decide) (by decide), e.ab0_off_bnd 0x1298 0x58 (by decide),
          e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
          hadd, by omega, by omega⟩
      ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
      ir_steps
      ir_sep_apply (forget_q128 (e.ab 0 + 0x3c0#64) esQ2)
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x230 0x10 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0xae8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x20 0xb08 (by decide))
      ir_sep_apply (m.Heap_mono hpa1 hsa1)
      exact IRReaches.conseq (by sep_frame)
        (v1_b70 e (pa := pa - d.chainAddEpochPhys ch0 es) (sa := sa - d.chainAddEpochSlots ch0 es)
          hrecv_eq hinner hdes hfp hsr hep hcf (by rw [hkey]; exact hadd) hdf
          (by omega) (by omega)
          (fun err hrk => by rw [hrk] at hpa_fin; simp only [Nat.add_zero] at hpa_fin; omega)
          (fun err hrk => by rw [hrk] at hsa_fin; simp only [Nat.add_zero] at hsa_fin; omega)
          (fun ch2 rk hrk => by rw [hrk] at hpa_after hpa_fin; simp only [Nat.add_assoc] at hpa_after hpa_fin ⊢; exact ⟨by omega, by omega⟩)
          (fun ch2 rk hrk => by rw [hrk] at hsa_after hsa_fin; simp only [Nat.add_assoc] at hsa_after hsa_fin ⊢; exact ⟨by omega, by omega⟩)
          (by omega))

/-- `B90..B91`: `chain_from` error handler: write error at `sretPtr`, drop `StatesOwn`, optionally
dealloc `OptEpochSecret` at `B91`, and finish via `B92`. -/
private theorem v1_b90 (e : TopApiVDecEnv F K m d)
    {esW0 esW1 curVnWord dropFlag preVnWord : BitVec 64} {esQ2 : BitVec 128}
    {errW16 : BitVec 128} {errW8 : BitVec 64} {H_err : SepProp}
    {st1 : States spqrPolyApi (spqrAuthApi F)} {optEs : Option EpochSecret} {err : Error}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes128 errW16 ++ leBytes64 errW8) ∗ H_err) ⊢ SpqrErrorOwn dst .full err)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 90 [.i64 e.sretPtr, .i64 esW0, .i64 dropFlag, .i64 curVnWord,
        .i64 esW1, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x240 ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full st1 ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0x3e0 ∗
        ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 errW16) ∗
        ptsToU64 (e.ab 0 + 0xb60#64) .full errW8 ∗
        ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗
        H_err ∗ OptEpochResidualOwn m.Block esW0 esW1 esQ2 optEs ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_90) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_90, List.reverse]
  ir_sep_apply (uninit_split e.sretPtr 0x8 0x28 (by decide))
  ir_sep_apply (uninit_split_off e.sretPtr 0x8 0x10 0x18 (by decide))
  ir_sep_apply (uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide))
  ir_steps
  ir_call (dropGlueSpec m.Heap (e.ab 0 + 0x3d0#64) 0x3a0
    (StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full st1) pa sa d.dropStatesSN)
  swap; exact ⟨rfl, e.ab0_off_bnd 0x3d0 0x3a0 (by decide)⟩
  ir_exists pa1; ir_pure_left hpa1
  -- Forget `0xb50..0xb68`, merge `0x190..0x1320`, and pack `RecvResultOwn` BEFORE `ir_steps` hits `condBr`
  simp only [word128OfBytesLE_leBytes128]
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) errW16)
  ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) errW8)
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x3e0 0x7d0 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x3d0 0x3a0 0xbb0 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x240 0xf50 (by decide))
  ir_materialize_uninit (e.sretPtr + 0x20#64), resTail, hresTail
  ir_sep_apply (show ptsToU64 (e.sretPtr + 0x18#64) .full errW8 ⊢ ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 errW8) from Entails.rfl)
  ir_sep_apply (pack_sret_err_16_8 m.Block e.sretPtr err errW16 errW8 resTail H_err e.hsret_bnd hresTail hpack)
  rw [← hrecv]
  ir_steps
  rw [zext32_trunc32_of_bool01 hdf, condHolds_cs_add2 esW0]
  ir_branch_bv hcs
  · have hhs : 2 ^ 64 ≤ (esW0 - 1#64).toNat + 2 := of_decide_eq_true hcs
    ir_sep_apply (optEpochResidual_drop_hs m.Block esW0 esW1 esQ2 optEs hhs)
    exact IRReaches.conseq (by sep_frame) (cleanup_b92 e (pa := pa1) (sa := sa) (by omega) hsa)
  · have hlt : (esW0 - 1#64).toNat + 2 < 2 ^ 64 := by
      have h1 : ¬ (2 ^ 64 ≤ (esW0 - 1#64).toNat + 2) := of_decide_eq_false hcs
      omega
    ir_open_inv (optEpochResidual_prep_dealloc m.Block esW0 esW1 esQ2 optEs hlt)
      as [cap, hcap_eq, _, hcap_lt, hbp_nz]
    subst hcap_eq
    apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_91) rfl
    dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_91, List.reverse]
    ir_steps
    ir_call (freeBlockBudgetSpec m.Heap m.Block esW1 cap pa1 sa d.deallocSN)
    ir_steps
    exact IRReaches.conseq (by sep_frame) (cleanup_b92 e (pa := _) (sa := sa) (by omega) hsa)

/-- `B67`: invoke `chain_from` borrowing `curVn` via `OptVnRefOwn`, branching to `B90` (err)
or `B68` (ok). -/
private theorem v1_b67 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    {esW0 esW1 curVnWord dropFlag preVnWord : BitVec 64} {esQ2 : BitVec 128}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hes_tag : esW0 = vecNoneNicheWord ↔ rOut.key = none)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_cf : d.chainFromPhys statePb.chain statePb.versionNegotiation ≤ pa)
    (hsa_cf : d.chainFromSlots statePb.chain statePb.versionNegotiation ≤ sa)
    (hpa_err : ∀ err, chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .error err →
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.chainFromPhys statePb.chain statePb.versionNegotiation)
    (hsa_err : ∀ err, chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .error err →
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.chainFromSlots statePb.chain statePb.versionNegotiation)
    (hpa_ok : ∀ ch0, chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0 →
      let remP := match rOut.key with
        | some es => d.chainAddEpochPhys ch0 es +
            (match ch0.addEpoch (spqrHkdfWith F) es with
             | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                 (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                  | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                      d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                  | .error _ => 0)
             | .error _ => 0)
        | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
            (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
             | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                 d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
             | .error _ => 0)
      remP ≤ pa - d.chainFromPhys statePb.chain statePb.versionNegotiation ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        (pa - d.chainFromPhys statePb.chain statePb.versionNegotiation) - remP)
    (hsa_ok : ∀ ch0, chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0 →
      let remS := match rOut.key with
        | some es => d.chainAddEpochSlots ch0 es +
            (match ch0.addEpoch (spqrHkdfWith F) es with
             | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                 (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                  | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                      d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                  | .error _ => 0)
             | .error _ => 0)
        | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
            (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
             | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                 d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
             | .error _ => 0)
      remS ≤ sa - d.chainFromSlots statePb.chain statePb.versionNegotiation ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        (sa - d.chainFromSlots statePb.chain statePb.versionNegotiation) - remS)
    (hpa_le : pa ≤ e.physAvail) :
    TopApiReaches e 67 [.i64 e.sretPtr, .i64 esW0, .i64 dropFlag, .i64 mp.epoch,
        .i64 esW1, .i64 (BitVec.zeroExtend 64 mp.index), .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x1e0 ∗
        ptsTo (e.ab 0 + 0x3c0#64) .full (leBytes128 esQ2) ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0xbb0 ∗
        OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_67) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_67, List.reverse]
  -- Split `curVn` at `0x160` to read `curVnWord` and pass `OptVnRefOwn` to `chain_from`
  ir_open_inv (optVnWordOwn_split_ref m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation
    (e.ab0_off_nz 0x160 (by decide)) (e.ab0_off_al8 0x160 (by decide) (by decide)))
    as [optVnPtr, hvn_iff, hvn_ptr]
  ir_steps
  -- Close wand to produce `OptVnRefOwn ∗ OptVnHalfResidualOwn`
  ir_sep_apply (AtomSep.sepImp_mp_symm (ptsToU64 (e.ab 0 + 0x160#64) (.own AtomSep.Qp.half) curVnWord)
    (OptVnRefOwn m.Block optVnPtr (.own AtomSep.Qp.half) statePb.versionNegotiation ∗
      OptVnHalfResidualOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation))
  have hcsel_vn : (if ConditionHolds .EQ (AtomSep.addPState curVnWord 1#64) = true
      then 0#64 else e.ab 0 + 0x160#64) = optVnPtr := by
    rw [hvn_ptr]
    have hcond : ConditionHolds .EQ (AtomSep.addPState curVnWord 1#64) = (curVnWord + 1#64 == 0#64) := by
      unfold ConditionHolds AtomSep.addPState AtomSep.AddWithCarry; bv_solve
    rw [hcond]
    by_cases h : curVnWord = vecNoneNicheWord
    · simp only [h, ↓reduceIte]; rfl
    · have hf : (curVnWord + 1#64 == 0#64) = false := by
        cases hb : (curVnWord + 1#64 == 0#64)
        · rfl
        · exact absurd ((add_one_beq_zero_iff curVnWord).mp hb) h
      simp only [hf, h, ↓reduceIte]; rfl
  ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x20 0xb90 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x58 0xb38 (by decide))
  ir_call (chainFromSpec F m.Heap m.Block (e.ab 0 + 0x790#64) (e.ab 0 + 0x190#64) optVnPtr
    (.own AtomSep.Qp.half) statePb.chain statePb.versionNegotiation pa sa
    (d.chainFromPhys statePb.chain statePb.versionNegotiation)
    (d.chainFromSlots statePb.chain statePb.versionNegotiation) d.chainFromSN)
  swap
  · exact ⟨rfl, rfl, hcsel_vn,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x58 (by decide),
      e.ab0_off_nz 0x190 (by decide), e.ab0_off_al8 0x190 (by decide) (by decide), e.ab0_off_bnd 0x190 0x50 (by decide),
      hpa_cf, hsa_cf⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  -- Rejoin `OptVnWordOwn` at `0x160` and merge `0x190..0x3c0` (`0x230`)
  ir_sep_apply (optVnWordOwn_rejoin_ref m.Block (e.ab 0 + 0x160#64) optVnPtr curVnWord
    statePb.versionNegotiation hvn_ptr)
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x50 0x1e0 (by decide))
  -- Split `0xb50..0xb68` for spill
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7e8 0x368 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
  cases hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
  | error err =>
    dsimp only [ChainResultOwn]
    ir_exists tail56; ir_pure_left ⟨_, htail56⟩
    ir_open_inv (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x790#64 + 8#64) err
      (by rw [BitVec.add_assoc]; exact e.ab0_off_bnd 0x798 24 (by decide)))
      as [w16, w8, H_err, hpack]
    simp only [BitVec.add_assoc]
    ir_steps; ir_branch_bv hbr
    · simp only [word64OfBytesLE_leBytes64, word128OfBytesLE_leBytes128]
      -- Forget `0x790..0x7e8` and `0x3c0..0x3d0`
      ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) vecNoneNicheWord)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) w16)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) w8)
      ir_sep_apply (forget_ptsTo htail56)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x3c0#64) esQ2)
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x230 0x10 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x7a8 8 56 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 16 64 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 8 80 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x58 0x368 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x20 0x3c0 (by decide))
      have hrecv_err := recvV1Post_chainFrom_err F K hinner hdes hfp hsr hep hcf
      rw [← hrecv_eq] at hrecv_err
      have hpa_e := hpa_err err hcf
      have hsa_e := hsa_err err hcf
      exact IRReaches.conseq (by sep_frame) (v1_b90 e hrecv_err hpack hdf (by omega) (by omega))
    · exfalso; simp [vecNoneNicheWord] at hbr
  | ok ch0 =>
    dsimp only [ChainResultOwn]
    ir_open_inv (chainOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) ch0)
      as [chW0, chBs, H_ch, _, hch_ne, hch_len, hch_repack]
    simp only [BitVec.add_assoc]
    ir_sep_rw [ptsTo_80_split (e.ab 0 + 0x798#64) chBs hch_len]
    simp only [BitVec.add_assoc]
    ir_steps; ir_branch_bv hbr
    · exact absurd ((add_one_beq_zero_iff chW0).mp hbr) hch_ne
    · simp only [word128OfBytesLE_leBytes128]
      -- Forget `0x790..0x7b0` and merge `0x770..0x7b0` (`0x40`)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) chW0)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) (word128OfBytesLE (chBs.take 16) 0))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE ((chBs.drop 16).take 8) 0))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x20 0x20 (by decide))
      ir_sep_apply (m.Heap_mono hpa1 hsa1)
      obtain ⟨hpa_rem, hpa_fin⟩ := hpa_ok ch0 hcf
      obtain ⟨hsa_rem, hsa_fin⟩ := hsa_ok ch0 hcf
      exact IRReaches.conseq (by sep_frame)
        (v1_b68 e hrecv_eq hinner hdes hfp hsr hep hcf hes_tag hch_len hch_repack hdf
          (by omega) (by omega) (by omega) (by omega) (by omega))

set_option linter.unusedSectionVars false in
/-- `B66`: `memcpy` 896B, reassemble `StatesOwn` at `ab 0 + 0x3d0`, unpack `OptEpochSecretOwn` at
`ab 0 + 0xb30`, check `epoch ≠ 0`, and jump to `B67`. -/
private theorem v1_b66 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    {stW0 dropFlag preVnWord curVnWord : BitVec 64} {stBs : List (BitVec 8)} {H_st : SepProp}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hst_len : stBs.length = 920)
    (hst_repack : ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
      (ptsToU64 dst .full stW0 ∗ ptsTo (dst + 8#64) .full stBs ∗ H_st) ⊢ StatesOwn m.Block dst .full rOut.state)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_rem : d.chainFromPhys statePb.chain statePb.versionNegotiation +
      (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
       | .ok ch0 => match rOut.key with
         | some es => d.chainAddEpochPhys ch0 es +
             (match ch0.addEpoch (spqrHkdfWith F) es with
              | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                  (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                   | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                       d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                   | .error _ => 0)
              | .error _ => 0)
         | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
             (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
              | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                  d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
              | .error _ => 0)
       | .error _ => 0) ≤ pa)
    (hsa_rem : d.chainFromSlots statePb.chain statePb.versionNegotiation +
      (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
       | .ok ch0 => match rOut.key with
         | some es => d.chainAddEpochSlots ch0 es +
             (match ch0.addEpoch (spqrHkdfWith F) es with
              | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                  (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                   | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                       d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                   | .error _ => 0)
              | .error _ => 0)
         | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
             (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
              | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                  d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
              | .error _ => 0)
       | .error _ => 0) ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - (d.chainFromPhys statePb.chain statePb.versionNegotiation +
        (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
         | .ok ch0 => match rOut.key with
           | some es => d.chainAddEpochPhys ch0 es +
               (match ch0.addEpoch (spqrHkdfWith F) es with
                | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                         d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
                | .error _ => 0)
           | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                    d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
         | .error _ => 0)))
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - (d.chainFromSlots statePb.chain statePb.versionNegotiation +
        (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
         | .ok ch0 => match rOut.key with
           | some es => d.chainAddEpochSlots ch0 es +
               (match ch0.addEpoch (spqrHkdfWith F) es with
                | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                         d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
                | .error _ => 0)
           | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                    d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
         | .error _ => 0)))
    (hpa_le : pa ≤ e.physAvail) :
    TopApiReaches e 66 [.i64 stW0, .i64 mp.epoch, .i64 e.sretPtr, .i64 dropFlag,
        .i64 (BitVec.zeroExtend 64 mp.index), .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x590 ∗
        ptsTo (e.ab 0 + 0x770#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x780#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0x788#64) 0x28 ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (stBs.drop 24) ∗
        OptEpochSecretOwn m.Block (e.ab 0 + 0xb30#64) .full rOut.key ∗
        ptsToUninit (e.ab 0 + 0xb50#64) 0x7d0 ∗
        H_st ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
  have hep := recvV1Post_epoch_ne_zero F K hnp_v1 hinner hdes hfp hsr
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_66) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_66, List.reverse]
  -- Split `0x1e0..0x770` (`0x590`) for `0x3c0` (`16`), `0x3d0` (`8`), `0x3d8` (`16`), `0x3e8` (`8`), `0x3f0` (`896`)
  ir_sep_apply (uninit_split_off (e.ab 0) 0x1e0 0x1e0 0x3b0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3c0 0x10 0x3a0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3d0 0x8 0x398 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3d8 0x10 0x388 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3e8 0x8 0x380 (by decide))
  ir_steps
  ir_call (memcpyUninitSpec .full (stBs.drop 24))
  swap
  · exact ⟨by simp [hst_len], e.ab0_off_bnd 0x3f0 0x380 (by decide), e.ab0_off_bnd 0x7b0 0x380 (by decide)⟩
  ir_pure_left _
  -- Unpack `OptEpochSecretOwn` at `0xb30`
  ir_open_inv (optEpochSecretOwn_unpack m.Block (e.ab 0 + 0xb30#64) rOut.key)
    as [esW0, esW1, esQ2, hes_tag]
  simp only [BitVec.add_assoc]
  ir_steps
  ir_branch_bv h0
  · exact absurd (beq_iff_eq.mp h0) hep
  · simp only [word128OfBytesLE_leBytes128]
    -- Reassemble `StatesOwn` at `0x3d0`
    have hst_pack :
        (ptsToU64 (e.ab 0 + 0x3d0#64) .full stW0 ∗
          ptsTo (e.ab 0 + 0x3d8#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x3e8#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
          ptsTo (e.ab 0 + 0x3f0#64) .full (stBs.drop 24) ∗ H_st) ⊢
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state := by
      have hs := ptsTo_920_split (e.ab 0 + 0x3d8#64) stBs hst_len
      simp only [BitVec.add_assoc] at hs
      have ha1 : (e.ab 0 + 0x3d0#64) + 8#64 = e.ab 0 + 0x3d8#64 := by rw [BitVec.add_assoc]; rfl
      refine Entails.trans ?_ (hst_repack (e.ab 0 + 0x3d0#64) (e.ab0_off_bnd 0x3d0 0x3a0 (by decide)))
      rw [ha1, hs]; sep_frame
    ir_sep_apply hst_pack
    -- Forget dead `0x770..0xb50` and merge `0x770..0x1320` (`0xbb0`)
    ir_sep_apply (forget_q128 (e.ab 0 + 0x770#64) (word128OfBytesLE (stBs.take 16) 0))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x780#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0))
    ir_sep_apply (forget_ptsTo (show (stBs.drop 24).length = 896 by simp [hst_len]))
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb30#64) esW0)
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb38#64) esW1)
    ir_sep_apply (forget_q128 (e.ab 0 + 0xb40#64) esQ2)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb38 0x8 0x10 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb30 0x8 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb30 0x20 0x7d0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7b0 0x380 0x7f0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x788 0x28 0xb70 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x780 0x8 0xb98 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x10 0xba0 (by decide))
    exact IRReaches.conseq (by sep_frame)
      (v1_b67 e hrecv_eq hinner hdes hfp hsr hep hes_tag hdf
        (by omega) (by omega)
        (fun err hcf => by rw [hcf] at hpa_fin; dsimp only at hpa_fin; omega)
        (fun err hcf => by rw [hcf] at hsa_fin; dsimp only at hsa_fin; omega)
        (fun ch0 hcf => by rw [hcf] at hpa_rem hpa_fin; dsimp only at hpa_rem hpa_fin; exact ⟨by omega, by omega⟩)
        (fun ch0 hcf => by rw [hcf] at hsa_rem hsa_fin; dsimp only at hsa_rem hsa_fin; exact ⟨by omega, by omega⟩)
        hpa_le)

set_option linter.unusedSectionVars false in
/-- `B65` + `B83`: `memcpy` 896B, reassemble `StatesOwn` at `ab 0 + 0xef8`, invoke `States::recv`,
branch to `B83 -> B84` (err) or `B66` (ok). -/
private theorem v1_b65 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {stW0 dropFlag preVnWord curVnWord : BitVec 64} {stBs : List (BitVec 8)} {H_st : SepProp}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hwf : StatesWf st0)
    (hst_len : stBs.length = 920)
    (hst_repack : ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
      (ptsToU64 dst .full stW0 ∗ ptsTo (dst + 8#64) .full stBs ∗ H_st) ⊢ StatesOwn m.Block dst .full st0)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_sr : d.statesRecvPhys st0 sckaMsg ≤ pa)
    (hsa_sr : d.statesRecvSlots st0 sckaMsg ≤ sa)
    (hpa_err : ∀ err, st0.recv K sckaMsg = .error (.err err) →
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.statesRecvPhys st0 sckaMsg)
    (hsa_err : ∀ err, st0.recv K sckaMsg = .error (.err err) →
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.statesRecvSlots st0 sckaMsg)
    (hpa_ok : ∀ rOut, st0.recv K sckaMsg = .ok rOut →
      let remP := d.chainFromPhys statePb.chain statePb.versionNegotiation +
        (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
         | .ok ch0 => match rOut.key with
           | some es => d.chainAddEpochPhys ch0 es +
               (match ch0.addEpoch (spqrHkdfWith F) es with
                | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                         d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
                | .error _ => 0)
           | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                    d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
         | .error _ => 0)
      remP ≤ pa - d.statesRecvPhys st0 sckaMsg ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ (pa - d.statesRecvPhys st0 sckaMsg) - remP)
    (hsa_ok : ∀ rOut, st0.recv K sckaMsg = .ok rOut →
      let remS := d.chainFromSlots statePb.chain statePb.versionNegotiation +
        (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
         | .ok ch0 => match rOut.key with
           | some es => d.chainAddEpochSlots ch0 es +
               (match ch0.addEpoch (spqrHkdfWith F) es with
                | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                         d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
                | .error _ => 0)
           | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                    d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
         | .error _ => 0)
      remS ≤ sa - d.statesRecvSlots st0 sckaMsg ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ (sa - d.statesRecvSlots st0 sckaMsg) - remS)
    (hpa_le : pa ≤ e.physAvail) :
    TopApiReaches e 65 [.i64 dropFlag, .i64 stW0, .i64 e.sretPtr, .i64 mp.epoch,
        .i64 (BitVec.zeroExtend 64 mp.index), .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x190 ∗
        MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg ∗
        ptsToUninit (e.ab 0 + 0x3a0#64) 0x7d0 ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (stBs.drop 24) ∗
        ptsToUninit (e.ab 0 + 0xef0#64) 0x400 ∗
        ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x1300#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0x1308#64) 0x18 ∗
        H_st ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  have hnp_sr : (!(st0.recv K sckaMsg).isPanic) = true := by
    have hnp_v1 : (!(recvV1Post F K mp statePb).isPanic) = true := by
      rw [← hrecv_eq]; exact e.hno_panic
    exact recvV1Post_statesRecv_not_panic F K hnp_v1 hinner hdes hfp
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_65) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_65, List.reverse]
  -- Split `0xef0..0x12f0` (`0x400`) to expose `0xef8..0x1298` (`0x3a0` B for `StatesOwn`)
  ir_sep_apply (uninit_split_off (e.ab 0) 0xef0 0x8 0x3f8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xef8 0x8 0x3f0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xf00 0x10 0x3e0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xf10 0x8 0x3d8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xf18 0x380 0x58 (by decide))
  ir_steps
  ir_call (memcpyUninitSpec .full (stBs.drop 24))
  swap
  · exact ⟨by simp [hst_len], e.ab0_off_bnd 0xf18 0x380 (by decide), e.ab0_off_bnd 0xb70 0x380 (by decide)⟩
  ir_pure_left _
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  -- Reassemble `StatesOwn` at `0xef8`
  have hst_pack :
      (ptsToU64 (e.ab 0 + 0xef8#64) .full stW0 ∗
        ptsTo (e.ab 0 + 0xf00#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0xf10#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0xf18#64) .full (stBs.drop 24) ∗ H_st) ⊢
      StatesOwn m.Block (e.ab 0 + 0xef8#64) .full st0 := by
    have hs := ptsTo_920_split (e.ab 0 + 0xf00#64) stBs hst_len
    simp only [BitVec.add_assoc] at hs
    have ha1 : (e.ab 0 + 0xef8#64) + 8#64 = e.ab 0 + 0xf00#64 := by rw [BitVec.add_assoc]; rfl
    refine Entails.trans ?_ (hst_repack (e.ab 0 + 0xef8#64) (e.ab0_off_bnd 0xef8 0x3a0 (by decide)))
    rw [ha1, hs]; sep_frame
  ir_sep_apply hst_pack
  -- Forget dead `0xb70..0xef0` and `0x12f0..0x1308`
  ir_sep_apply (forget_ptsTo (show (stBs.drop 24).length = 896 by simp [hst_len]))
  ir_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) (word128OfBytesLE (stBs.take 16) 0))
  ir_sep_apply (forget_u64 (e.ab 0 + 0x1300#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0))
  -- Split `0x3a0..0xb70` (`0x7d0`) to expose `0x770` (`16`), `0x780` (`8`), `0x790` (`0x3c0` for `States::recv`)
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3a0 0x3d0 0x400 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x10 0x3f0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x780 0x8 0x3e8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x788 0x8 0x3e0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x3c0 0x20 (by decide))
  have hcall_sr : (TopApiVDecBase.topApiCallees F K pl m d).hasCall 18
      (VDec.Lift.abiCallSpec 3 0 (statesRecvCt1AckByteSpec F K m.Heap m.Block (e.ab 0 + 0x790#64)
        (e.ab 0 + 0xef8#64) (e.ab 0 + 0x370#64) .full st0 sckaMsg emp emp pa sa
        (d.statesRecvPhys st0 sckaMsg) (d.statesRecvSlots st0 sckaMsg) d.statesRecvSN)) :=
    ⟨_, _, _, _, _, _, _, _, hwf, rfl⟩
  ir_call hcall_sr
  swap
  · exact ⟨rfl, rfl, rfl,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x3c0 (by decide),
      e.ab0_off_nz 0xef8 (by decide), e.ab0_off_al8 0xef8 (by decide) (by decide), e.ab0_off_bnd 0xef8 0x3a0 (by decide),
      e.ab0_off_nz 0x370 (by decide), e.ab0_off_al8 0x370 (by decide) (by decide), e.ab0_off_bnd 0x370 0x30 (by decide),
      hnp_sr, hpa_sr, hsa_sr⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  -- Forget `MessageOwn` at `0x370`, merge `0x1e0..0x770` (`0x590`) and `0xb50..0x1320` (`0x7d0`)
  ir_sep_apply (messageOwn_to_uninit (e.ab 0 + 0x370#64) sckaMsg)
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x370 0x30 0x3d0 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0x190 0x400 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xef8 0x3a0 0x88 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xef0 0x8 0x428 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb70 0x380 0x430 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x20 0x7b0 (by decide))
  cases hsr : st0.recv K sckaMsg with
  | error e1 =>
    cases e1 with
    | panic p => rw [hsr] at hnp_sr; exact Bool.noConfusion hnp_sr
    | err err =>
      dsimp only [StatesRecvResultOwn]
      ir_exists tail928; ir_pure_left ⟨_, htail928⟩
      ir_open_inv (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x790#64 + 8#64) err
        (by rw [BitVec.add_assoc]; exact e.ab0_off_bnd 0x798 24 (by decide)))
        as [w16, w8, H_err, hpack]
      simp only [BitVec.add_assoc]
      ir_steps; ir_branch_bv hbr
      · simp only [word128OfBytesLE_leBytes128]
        -- `B83` -> `cleanup_b84`
        apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_83) rfl
        dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_83, List.reverse]
        ir_sep_apply (uninit_split e.sretPtr 0x8 0x28 (by decide))
        ir_steps
        simp only [word64OfBytesLE_leBytes64, word128OfBytesLE_leBytes128]
        -- Forget `0x770..0xb50` and merge `0x1e0..0x1320` (`0x1140`)
        ir_sep_apply (forget_q128 (e.ab 0 + 0x770#64) w16)
        ir_sep_apply (forget_u64 (e.ab 0 + 0x780#64) w8)
        ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) vecNoneNicheWord)
        ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) w16)
        ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) w8)
        ir_sep_apply (forget_ptsTo htail928)
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x7a8 8 928 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 16 936 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 8 952 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x788 8 960 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x780 8 968 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 16 976 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x3e0 0x7d0 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0x590 0xbb0 (by decide))
        have hrecv_err := recvV1Post_statesRecv_err F K hinner hdes hfp hsr
        rw [← hrecv_eq] at hrecv_err
        have hpa_e := hpa_err err hsr
        have hsa_e := hsa_err err hsr
        rw [zext32_trunc32_of_bool01 hdf, zext32_trunc32_of_bool01 hdf]
        exact IRReaches.conseq (by sep_frame)
          (cleanup_b84 e hrecv_err hpack (pa := pa1) (sa := sa1) (by omega) (by omega))
      · exfalso; simp [vecNoneNicheWord] at hbr
  | ok rOut =>
    dsimp only [StatesRecvResultOwn]
    ir_open_inv (statesOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) rOut.state)
      as [stW1, stBs1, H_st1, _, hst1_ne, hst1_len, hst1_repack]
    simp only [BitVec.add_assoc]
    ir_sep_rw [ptsTo_920_split (e.ab 0 + 0x798#64) stBs1 hst1_len]
    simp only [BitVec.add_assoc]
    ir_steps; ir_branch_bv hbr
    · exact absurd ((add_one_beq_zero_iff stW1).mp hbr) hst1_ne
    · simp only [word128OfBytesLE_leBytes128]
      -- Forget `0x790..0x7b0` and merge `0x788..0x7b0` (`0x28`)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) stW1)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) (word128OfBytesLE (stBs1.take 16) 0))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE ((stBs1.drop 16).take 8) 0))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x788 0x8 0x20 (by decide))
      ir_sep_apply (m.Heap_mono hpa1 hsa1)
      obtain ⟨hpa_rem, hpa_fin⟩ := hpa_ok rOut hsr
      obtain ⟨hsa_rem, hsa_fin⟩ := hsa_ok rOut hsr
      rw [zext32_trunc32_of_bool01 hdf]
      exact IRReaches.conseq (by sep_frame)
        (v1_b66 e hrecv_eq hinner hdes hfp hsr hst1_len hst1_repack hdf
          (by omega) (by omega) (by omega) (by omega) (by omega))

/-- `B64` + `B76`: relocate `MessageOwnCt1AckByte` from `ab 0 + 0x790` to `ab 0 + 0x370`, invoke
`States::from_pb`, branch to `B76 -> B84` (err) or `B65` (ok). -/
private theorem v1_b64 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi}
    {tag : BitVec 8} {tail39 : List (BitVec 8)}
    {r1 dropFlag preVnWord curVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (htail39 : tail39.length = 39)
    (hmsg_repack : ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
      (ptsToU64 dst .full sckaMsg.epoch ∗ ptsToU8 (dst + 8#64) .full tag ∗
        ptsTo (dst + 9#64) .full tail39) ⊢ MessageOwnCt1AckByte dst .full sckaMsg)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_fp : d.statesFromPbPhys pb ≤ pa)
    (hsa_fp : d.statesFromPbSlots pb ≤ sa)
    (hpa_err : ∀ err, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err) →
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.statesFromPbPhys pb)
    (hsa_err : ∀ err, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err) →
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.statesFromPbSlots pb)
    (hpa_ok : ∀ st0, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
      let remP := d.statesRecvPhys st0 sckaMsg +
        (match st0.recv K sckaMsg with
         | .ok rOut => d.chainFromPhys statePb.chain statePb.versionNegotiation +
             (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
              | .ok ch0 => match rOut.key with
                | some es => d.chainAddEpochPhys ch0 es +
                    (match ch0.addEpoch (spqrHkdfWith F) es with
                     | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                         (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                          | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                              d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                          | .error _ => 0)
                     | .error _ => 0)
                | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                         d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
              | .error _ => 0)
         | .error _ => 0)
      remP ≤ pa - d.statesFromPbPhys pb ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ (pa - d.statesFromPbPhys pb) - remP)
    (hsa_ok : ∀ st0, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
      let remS := d.statesRecvSlots st0 sckaMsg +
        (match st0.recv K sckaMsg with
         | .ok rOut => d.chainFromSlots statePb.chain statePb.versionNegotiation +
             (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
              | .ok ch0 => match rOut.key with
                | some es => d.chainAddEpochSlots ch0 es +
                    (match ch0.addEpoch (spqrHkdfWith F) es with
                     | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                         (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                          | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                              d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                          | .error _ => 0)
                     | .error _ => 0)
                | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                         d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
              | .error _ => 0)
         | .error _ => 0)
      remS ≤ sa - d.statesFromPbSlots pb ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ (sa - d.statesFromPbSlots pb) - remS)
    (hpa_le : pa ≤ e.physAvail) :
    TopApiReaches e 64 [.i64 (BitVec.zeroExtend 64 tag), .i64 r1, .i64 e.sretPtr,
        .i64 dropFlag, .i64 mp.epoch, .i64 preVnWord, .i64 (BitVec.zeroExtend 64 mp.index)]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x1e0#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x2c0#64) 0x4d0 ∗
        ptsToU64 (e.ab 0 + 0x790#64) .full sckaMsg.epoch ∗
        ptsToU8 (e.ab 0 + 0x798#64) .full tag ∗
        ptsTo (e.ab 0 + 0x799#64) .full tail39 ∗
        ptsToUninit (e.ab 0 + 0x7c0#64) 0xb60 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
  have hnp_fp := recvV1Post_fromPb_not_panic F K hnp_v1 hinner hdes
  -- Decompose 39-byte `tail39` into `t0 (15) ++ b15 (1) ++ t1 (15) ++ t2 (8)`
  let t0 := tail39.take 15
  let b15 := (tail39.drop 15).take 1
  let t1 := (tail39.drop 16).take 15
  let t2 := tail39.drop 31
  have ht0 : t0.length = 15 := by simp [t0, htail39]
  have hb15 : b15.length = 1 := by simp [b15, htail39]
  have ht1 : t1.length = 15 := by simp [t1, htail39]
  have ht2 : t2.length = 8 := by simp [t2, htail39]
  have htail_eq : tail39 = t0 ++ b15 ++ t1 ++ t2 := by
    dsimp only [t0, b15, t1, t2]
    have h1 : (tail39.drop 16).take 15 ++ tail39.drop 31 = tail39.drop 16 := by
      have := List.take_append_drop 15 (tail39.drop 16); simp only [List.drop_drop] at this; exact this
    have h2 : (tail39.drop 15).take 1 ++ tail39.drop 16 = tail39.drop 15 := by
      have := List.take_append_drop 1 (tail39.drop 15); simp only [List.drop_drop] at this; exact this
    rw [List.append_assoc, List.append_assoc, h1, h2, List.take_append_drop]
  let w10 := word128OfBytesLE (b15 ++ t1) 0
  let w14 := word128OfBytesLE (t0 ++ b15) 0
  let w22 := word64OfBytesLE t2 0
  have hw10 : leBytes128 w10 = b15 ++ t1 := by
    dsimp only [w10]; rw [leBytes128_word128OfBytesLE (by simp [hb15, ht1]), List.drop_zero,
      List.take_of_length_le (by simp [hb15, ht1])]
  have hw14 : leBytes128 w14 = t0 ++ b15 := by
    dsimp only [w14]; rw [leBytes128_word128OfBytesLE (by simp [ht0, hb15]), List.drop_zero,
      List.take_of_length_le (by simp [ht0, hb15])]
  have hw22 : leBytes64 w22 = t2 := by
    dsimp only [w22]; rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_64) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_64, List.reverse]
  -- Split `0x2c0..0x790` (`0x4d0`) for dst `0x370..0x3a0` and temp spill `0x3a0..0x3bf`
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2c0 0xb0 0x420 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x370 0x8 0x418 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x378 0x1 0x417 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x379 0x10 0x407 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x389 0xf 0x3f8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x398 0x8 0x3f0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3a0 0xf 0x3e1 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3af 0x10 0x3d1 (by decide))
  -- Expose `0x7a8` (`b15 ++ t1`) for first `loadQ`
  have hsrc_split1 : ptsTo (e.ab 0 + 0x799#64) .full tail39 =
      (ptsTo (e.ab 0 + 0x799#64) .full t0 ∗
        ptsTo (e.ab 0 + 0x7a8#64) .full (leBytes128 w10) ∗
        ptsToU64 (e.ab 0 + 0x7b8#64) .full w22) := by
    rw [htail_eq, show t0 ++ b15 ++ t1 ++ t2 = t0 ++ ((b15 ++ t1) ++ t2) by simp [List.append_assoc],
      ptsTo_append (by simp [ht0, hb15, ht1, ht2]),
      ptsTo_append (by simp [hb15, ht1, ht2]),
      ht0, show (b15 ++ t1).length = 16 by simp [hb15, ht1],
      ← hw10, ← hw22]
    unfold ptsToU64; simp only [BitVec.add_assoc]; rfl
  have hsrc_split2 :
      (ptsTo (e.ab 0 + 0x799#64) .full t0 ∗ ptsTo (e.ab 0 + 0x7a8#64) .full (leBytes128 w10)) =
      (ptsTo (e.ab 0 + 0x799#64) .full (leBytes128 w14) ∗ ptsTo (e.ab 0 + 0x7a9#64) .full t1) := by
    rw [hw10, hw14, ptsTo_append (by simp [hb15, ht1]), ptsTo_append (by simp [ht0, hb15]),
      ht0, hb15]
    simp only [BitVec.add_assoc, sepConj_assoc]; rfl
  ir_sep_rw [hsrc_split1]
  -- Step 1: `loadQ 0x7a8` (`w10`), then reassociate `0x799..0x7b8` to expose `0x799` (`w14`)
  ir_steps
  ir_sep_rw [hsrc_split2]
  ir_steps
  -- `ir_steps` automatically stepped `storeQ 0x3af w10`, `storeQ 0x3a0 w14`, `loadQ 0x3a0`!
  -- Reassociate `0x3a0..0x3bf` (`t0 ++ b15` + `drop 1 (leBytes128 w10)` = `t0` + `b15 ++ t1`) to load `w10` from `0x3af`
  have hdrop1_w10 : List.drop 1 (leBytes128 w10) = t1 := by rw [hw10]; simp [hb15]
  have h3a0_reas :
      (ptsTo (e.ab 0 + 0x3a0#64) .full (leBytes128 w14) ∗ ptsTo (e.ab 0 + 0x3b0#64) .full t1) =
      (ptsTo (e.ab 0 + 0x3a0#64) .full t0 ∗ ptsTo (e.ab 0 + 0x3af#64) .full (leBytes128 w10)) := by
    rw [hw14, hw10, ptsTo_append (by simp [ht0, hb15]), ptsTo_append (by simp [hb15, ht1]), ht0, hb15]
    simp only [BitVec.add_assoc, sepConj_assoc]; rfl
  simp only [word128OfBytesLE_leBytes128, hdrop1_w10]
  ir_sep_rw [h3a0_reas]
  ir_steps
  -- `ir_steps` also stepped `storeQ 0x379 w14` and `storeQ 0x388 w10`! Let's normalize any `take 15 (leBytes128 w14)`
  have htake15_w14 : List.take 15 (leBytes128 w14) = t0 := by rw [hw14]; simp [ht0]
  have ha_388 : e.ab 0 + BitVec.ofInt 64 704 + 0xc8#64 = e.ab 0 + 0x388#64 := by rw [BitVec.add_assoc]; rfl
  have ha_379 : e.ab 0 + BitVec.ofInt 64 704 + 0xb9#64 = e.ab 0 + 0x379#64 := by rw [BitVec.add_assoc]; rfl
  have ha_3af : e.ab 0 + BitVec.ofInt 64 704 + 0xef#64 = e.ab 0 + 0x3af#64 := by rw [BitVec.add_assoc]; rfl
  simp only [word128OfBytesLE_leBytes128, htake15_w14, ha_388, ha_379, ha_3af]
  have htag_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 tag) = tag := by
    simp [BitVec.truncate_eq_setWidth]
  have hmsg_pack :
      (ptsToU64 (e.ab 0 + 0x370#64) .full sckaMsg.epoch ∗
        ptsToU8 (e.ab 0 + 0x378#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 tag)) ∗
        ptsTo (e.ab 0 + 0x379#64) .full t0 ∗
        ptsTo (e.ab 0 + 0x388#64) .full (leBytes128 w10) ∗
        ptsToU64 (e.ab 0 + 0x398#64) .full w22) ⊢
      MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg := by
    rw [htag_trunc]
    have hjoin :
        (ptsTo (e.ab 0 + 0x379#64) .full t0 ∗ ptsTo (e.ab 0 + 0x388#64) .full (leBytes128 w10) ∗
          ptsToU64 (e.ab 0 + 0x398#64) .full w22) =
        ptsTo ((e.ab 0 + 0x370#64) + 9#64) .full tail39 := by
      have ha1 : (e.ab 0 + 0x370#64) + 9#64 = e.ab 0 + 0x379#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1, htail_eq, show t0 ++ b15 ++ t1 ++ t2 = t0 ++ ((b15 ++ t1) ++ t2) by simp [List.append_assoc],
        ptsTo_append (by simp [ht0, hb15, ht1, ht2]),
        ptsTo_append (by simp [hb15, ht1, ht2]),
        ht0, show (b15 ++ t1).length = 16 by simp [hb15, ht1], ← hw10, ← hw22]
      unfold ptsToU64; simp only [BitVec.add_assoc]; rfl
    have ha378 : (e.ab 0 + 0x370#64) + 8#64 = e.ab 0 + 0x378#64 := by rw [BitVec.add_assoc]; rfl
    refine Entails.trans ?_ (hmsg_repack (e.ab 0 + 0x370#64) (e.ab0_off_bnd 0x370 0x30 (by decide)))
    rw [ha378, ← hjoin]; sep_frame
  ir_sep_apply hmsg_pack
  -- Forget dead `0x3a0..0x3bf` and `0x790..0x7c0`, merge `0x3a0..0x1320` (`0xf80`) and split `0xb50` (`0x3a0`) for `States::from_pb`
  ir_sep_apply (forget_ptsTo ht0 (p := e.ab 0 + 0x3a0#64))
  ir_sep_apply (forget_q128 (e.ab 0 + 0x3af#64) w10)
  ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) sckaMsg.epoch)
  ir_sep_apply (forget_ptsTo (show ([tag] : List (BitVec 8)).length = 1 from rfl) (p := e.ab 0 + 0x798#64))
  ir_sep_apply (forget_q128 (e.ab 0 + 0x799#64) w14)
  ir_sep_apply (forget_ptsTo ht1 (p := e.ab 0 + 0x7a9#64))
  ir_sep_apply (forget_u64 (e.ab 0 + 0x7b8#64) w22)
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x3af 0x10 0x3d1 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x3a0 0xf 0x3e1 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x7a9 0xf 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x799 0x10 0x17 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x1 0x27 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x28 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x30 0xb60 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x3a0 0x3f0 0xb90 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3a0 0x7b0 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x3a0 0x430 (by decide))
  ir_undef u1; ir_undef u2; ir_undef u3; ir_undef u4; ir_undef u5
  -- `States::from_pb(sret=0xb50, pb=0x1e0)`
  ir_call (statesFromPbSpec F m.Heap m.Block (e.ab 0 + 0x1e0#64) (e.ab 0 + 0xb50#64) pb
    pa sa (d.statesFromPbPhys pb) (d.statesFromPbSlots pb) d.statesFromPbSN)
  swap
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x1e0 0xe0 (by decide), e.ab0_off_al8 0x1e0 (by decide) (by decide),
      e.ab0_off_bnd 0xb50 0x3a0 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide), hpa_fp, hsa_fp⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0xe0 0xb0 (by decide))
  -- Expose `0x12f0` (`16`) and `0x1300` (`8`) for spill
  ir_sep_apply (uninit_split_off (e.ab 0) 0xef0 0x400 0x30 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x1300 0x8 0x18 (by decide))
  cases hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb with
  | error e1 =>
    cases e1 with
    | panic p => rw [hfp] at hnp_fp; exact Bool.noConfusion hnp_fp
    | err err =>
      dsimp only [StatesResultOwn]
      ir_exists tail896; ir_pure_left ⟨_, htail896⟩
      ir_open_inv (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0xb50#64 + 8#64) err
        (by rw [BitVec.add_assoc]; exact e.ab0_off_bnd 0xb58 24 (by decide)))
        as [w16, w8, H_err, hpack]
      simp only [BitVec.add_assoc]
      ir_steps; ir_branch_bv hbr
      · simp only [word64OfBytesLE_leBytes64, word128OfBytesLE_leBytes128]
        -- `B76` -> `cleanup_b84`
        apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_76) rfl
        dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_76, List.reverse]
        ir_sep_apply (uninit_split e.sretPtr 0x8 0x28 (by decide))
        ir_steps
        simp only [word128OfBytesLE_leBytes128]
        -- Forget `MessageOwnCt1AckByte` at `0x370`, `0xb50..0xef0`, `0x12f0..0x1308`, merge `0x1e0..0x1320`
        ir_open_inv (messageOwnCt1AckByte_unpack_tag_tail39 (e.ab 0 + 0x370#64) sckaMsg)
          as [t_, tl39_, _, _, htl39_, _]
        simp only [BitVec.add_assoc]
        ir_sep_apply (forget_u64 (e.ab 0 + 0x370#64) sckaMsg.epoch)
        ir_sep_apply (forget_ptsTo (show ([t_] : List (BitVec 8)).length = 1 from rfl) (p := e.ab 0 + 0x378#64))
        ir_sep_apply (forget_ptsTo htl39_ (p := e.ab 0 + 0x379#64))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x378 1 39 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x370 8 40 (by decide))
        ir_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) vecNoneNicheWord)
        ir_sep_apply (forget_q128 (e.ab 0 + 0xb58#64) w16)
        ir_sep_apply (forget_u64 (e.ab 0 + 0xb68#64) w8)
        ir_sep_apply (forget_ptsTo htail896)
        ir_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) w16)
        ir_sep_apply (forget_u64 (e.ab 0 + 0x1300#64) w8)
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0xef0 0x400 0x30 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0xb68 8 896 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0xb58 16 904 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 8 920 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x3a0 0x430 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x3a0 0x7b0 0x7d0 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x370 0x30 0xf80 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0x190 0xfb0 (by decide))
        have hrecv_err := recvV1Post_fromPb_err F K hinner hdes hfp
        rw [← hrecv_eq] at hrecv_err
        have hpa_e := hpa_err err hfp
        have hsa_e := hsa_err err hfp
        exact IRReaches.conseq (by sep_frame)
          (cleanup_b84 e hrecv_err hpack (pa := pa1) (sa := sa1) (by omega) (by omega))
      · exfalso; simp [vecNoneNicheWord] at hbr
  | ok st0 =>
    dsimp only [StatesResultOwn]
    have hwf : StatesWf st0 := states_from_pb_wf hfp
    ir_open_inv (statesOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) st0)
      as [stW0, stBs, H_st, _, hst_ne, hst_len, hst_repack]
    simp only [BitVec.add_assoc]
    ir_sep_rw [ptsTo_920_split (e.ab 0 + 0xb58#64) stBs hst_len]
    simp only [BitVec.add_assoc]
    ir_steps; ir_branch_bv hbr
    · exact absurd ((add_one_beq_zero_iff stW0).mp hbr) hst_ne
    · simp only [word128OfBytesLE_leBytes128]
      -- Forget `0xb50..0xb70` and merge `0x3a0..0xb70` (`0x7d0`)
      ir_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) stW0)
      ir_sep_apply (forget_q128 (e.ab 0 + 0xb58#64) (word128OfBytesLE (stBs.take 16) 0))
      ir_sep_apply (forget_u64 (e.ab 0 + 0xb68#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0xb58 0x10 0x8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x8 0x18 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x3a0 0x7b0 0x20 (by decide))
      ir_sep_apply (m.Heap_mono hpa1 hsa1)
      obtain ⟨hpa_rem, hpa_fin⟩ := hpa_ok st0 hfp
      obtain ⟨hsa_rem, hsa_fin⟩ := hsa_ok st0 hfp
      exact IRReaches.conseq (by sep_frame)
        (v1_b65 e hrecv_eq hinner hdes hfp hwf hst_len hst_repack hdf
          (by omega) (by omega)
          (fun err hsr => by rw [hsr] at hpa_fin; simp only [Nat.add_zero] at hpa_fin; omega)
          (fun err hsr => by rw [hsr] at hsa_fin; simp only [Nat.add_zero] at hsa_fin; omega)
          (fun rOut hsr => by rw [hsr] at hpa_rem hpa_fin; simp only [Nat.add_assoc] at hpa_rem hpa_fin ⊢; exact ⟨by omega, by omega⟩)
          (fun rOut hsr => by rw [hsr] at hsa_rem hsa_fin; simp only [Nat.add_assoc] at hsa_rem hsa_fin ⊢; exact ⟨by omega, by omega⟩)
          (by omega))

/-- **Public V1 entry (`B63` + `B72`)**: deserializes `mp.remaining` via `Message::deserialize`,
repacks `e.frame`, drops `curV1` and returns error via `B72 -> B85` on error, or continues to
`B64..B101` on `.ok sckaMsg`. -/
theorem v1_b63 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {remPtr curVnWord dropFlag preVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State}
    {frameRest : SepProp} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hrem_lt : mp.remaining.length < 2 ^ 63)
    (hrem_ne : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hrepack_frame : (ptsTo remPtr e.dqMsg mp.remaining ∗ frameRest) ⊢ e.frame)
    (hpa_v1 : recvV1PhysNeed d mp statePb ≤ pa)
    (hsa_v1 : recvV1SlotsNeed d mp statePb ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - recvV1PhysNeed d mp statePb)
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - recvV1SlotsNeed d mp statePb)
    (hpa_le : pa ≤ e.physAvail) :
    TopApiReaches e 63 [.i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
        .i64 e.sretPtr, .i64 dropFlag, .i64 preVnWord, .i64 (BitVec.zeroExtend 64 mp.index)]
      (frameRest ∗ ptsTo remPtr e.dqMsg mp.remaining ∗
        PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x1e0#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x2c0#64) 0x1060 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  ir_sep_apply (dropFlag_valid m.Block (e.ab 0) dropFlag preVnWord preVn preV1)
  ir_pure_left hdf
  -- Unfold `recvV1PhysNeed` / `recvV1SlotsNeed` at `statePb.inner = some pb`
  dsimp only [recvV1PhysNeed, recvV1SlotsNeed, recvV1CoreCost, spqrDeps] at hpa_v1 hsa_v1 hpa_fin hsa_fin
  rw [hinner] at hpa_v1 hsa_v1 hpa_fin hsa_fin
  dsimp only at hpa_v1 hsa_v1 hpa_fin hsa_fin
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_63) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_63, List.reverse]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2c0 0x4d0 0xb90 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x30 0xb60 (by decide))
  ir_steps
  ir_call (messageDeserializeCt1AckByteSpec m.Heap (e.ab 0 + 0x790#64) remPtr e.dqMsg
    mp.epoch mp.remaining pa sa
    (d.msgDeserPhys mp.epoch mp.remaining) (d.msgDeserSlots mp.epoch mp.remaining) d.msgDeserSN)
  swap
  · exact ⟨rfl, rfl, rfl, rfl,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x30 (by decide),
      hrem_lt, hrem_ne, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  -- Immediately repack `e.frame`!
  ir_sep_apply hrepack_frame
  cases hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining with
  | error err =>
    rw [hdes] at hpa_v1 hsa_v1 hpa_fin hsa_fin
    dsimp only at hpa_v1 hsa_v1 hpa_fin hsa_fin
    dsimp only [MessageDeserializeOutOwnCt1AckByte]
    ir_exists head8; ir_exists pad7; ir_exists tail8; ir_pure_left ⟨_, hhead8, hpad7, htail8⟩
    ir_open_inv (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x790#64 + 0x10#64) err
      (by rw [BitVec.add_assoc]; exact e.ab0_off_bnd 0x7a0 24 (by decide)))
      as [w16, w8, H_err, hpack]
    simp only [BitVec.add_assoc]
    ir_steps; ir_branch_bv hbr
    · -- `B72`: write error to `sretPtr`, drop `curV1` at `0x1e0`, jump to `B85`
      apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_72) rfl
      dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_72, List.reverse]
      ir_sep_apply (uninit_split_off (e.ab 0) 0x2c0 0xe7 0x3e9 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x3a7 0x10 0x3d9 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x3b7 0x8 0x3d1 (by decide))
      ir_sep_apply (uninit_split e.sretPtr 0x8 0x28 (by decide))
      ir_sep_apply (uninit_split_off e.sretPtr 0x8 0x10 0x18 (by decide))
      ir_sep_apply (uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide))
      ir_steps
      ir_call (dropGlueSpec m.Heap (e.ab 0 + 0x1e0#64) 0xe0
        (V1StatePBOwn m.Block (e.ab 0 + 0x1e0#64) .full pb) pa1 sa1 d.dropPbInnerSN)
      swap; exact ⟨rfl, e.ab0_off_bnd 0x1e0 0xe0 (by decide)⟩
      ir_exists pa2; ir_pure_left hpa2
      ir_steps
      simp only [word64OfBytesLE_leBytes64, word128OfBytesLE_leBytes128]
      -- Forget `0x3a7..0x3bf` and `0x790..0x7c0`, merge `0x1e0..0x1320` (`0x1140`)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x3a7#64) w16)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x3b7#64) w8)
      ir_sep_apply (forget_ptsTo hhead8 (p := e.ab 0 + 0x790#64))
      ir_sep_apply (forget_ptsTo (show ([0xff#8] : List (BitVec 8)).length = 1 from rfl) (p := e.ab 0 + 0x798#64))
      ir_sep_apply (forget_ptsTo hpad7 (p := e.ab 0 + 0x799#64))
      ir_sep_apply (forget_q128 (e.ab 0 + 0x7a0#64) w16)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x7b0#64) w8)
      ir_sep_apply (forget_ptsTo htail8 (p := e.ab 0 + 0x7b8#64))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x3b7 0x8 0x3d1 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x3a7 0x10 0x3d9 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x2c0 0xe7 0x3e9 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x7b0 0x8 0x8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x7a0 0x10 0x10 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x799 0x7 0x20 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x1 0x27 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x28 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x30 0xb60 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x2c0 0x4d0 0xb90 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0xe0 0x1060 (by decide))
      -- Pack `RecvResultOwn`
      ir_materialize_uninit (e.sretPtr + 0x20#64), resTail, hresTail
      ir_sep_apply (show ptsToU64 (e.sretPtr + 0x18#64) .full w8 ⊢ ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 w8) from Entails.rfl)
      ir_sep_apply (pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H_err e.hsret_bnd hresTail hpack)
      have hrecv_err := recvV1Post_msgDeser_err F K hinner hdes
      rw [← hrecv_eq] at hrecv_err
      rw [← hrecv_err]
      exact IRReaches.conseq (by sep_frame) (cleanup_b85 e (pa := pa2) (sa := sa1) (by omega) (by omega))
    · exfalso; simp at hbr
  | ok sckaMsg =>
    rw [hdes] at hpa_v1 hsa_v1 hpa_fin hsa_fin
    dsimp only at hpa_v1 hsa_v1 hpa_fin hsa_fin
    dsimp only [MessageDeserializeOutOwnCt1AckByte]
    ir_open_inv (messageOwnCt1AckByte_unpack_tag_tail39 (e.ab 0 + 0x790#64) sckaMsg)
      as [tag, tail39, _, htag_ne, htail39, hmsg_repack]
    simp only [BitVec.add_assoc]
    ir_steps; ir_branch_bv hbr
    · exfalso
      have htag_eq : tag = 0xff#8 := by bv_solve
      exact htag_ne htag_eq
    · have hzext : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 tag) = BitVec.zeroExtend 64 tag := by bv_solve
      rw [hzext]
      have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
      have hpa_fp : d.statesFromPbPhys pb ≤ pa - d.msgDeserPhys mp.epoch mp.remaining := by
        have hle := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hpa_v1; omega
      have hsa_fp : d.statesFromPbSlots pb ≤ sa - d.msgDeserSlots mp.epoch mp.remaining := by
        have hle := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hsa_v1; omega
      have hstep_cost : ∀ (st0 : States spqrPolyApi (spqrAuthApi F)),
          States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
          ∀ (pa0 minRem cDes cFP : Nat)
            (fSR : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
            (fCF : Option ChainPB → Option VersionNegotiationPB → Nat)
            (fAE : Chain → EpochSecret → Nat)
            (fRK : Chain → Epoch → BitVec 32 → Nat)
            (fSI : States spqrPolyApi (spqrAuthApi F) → Nat)
            (fCI : Chain → Nat)
            (fE : PqRatchetState → Nat),
          let core := cDes + (cFP + (fSR st0 sckaMsg +
            match st0.recv K sckaMsg with
            | .error _ => 0
            | .ok rOut =>
              if mp.epoch == 0#64 then 0
              else fCF statePb.chain statePb.versionNegotiation +
                match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
                | .error _ => 0
                | .ok ch0 =>
                  (match rOut.key with | none => 0 | some es => fAE ch0 es) +
                  match (match rOut.key with | none => Except.ok ch0 | some es => ch0.addEpoch (spqrHkdfWith F) es) with
                  | .error _ => 0
                  | .ok ch1 =>
                    fRK ch1 (mp.epoch - 1#64) mp.index +
                    match ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
                    | .error _ => 0
                    | .ok (ch2, _) => fSI rOut.state + fCI ch2 +
                        fE (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })))
          core ≤ pa0 → minRem ≤ pa0 - core →
          let rem := fSR st0 sckaMsg +
            match st0.recv K sckaMsg with
            | .ok rOut => fCF statePb.chain statePb.versionNegotiation +
                match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
                | .ok ch0 =>
                  match rOut.key with
                  | some es => fAE ch0 es +
                      match ch0.addEpoch (spqrHkdfWith F) es with
                      | .ok ch1 => fRK ch1 (mp.epoch - 1#64) mp.index +
                          match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                          | .ok (ch2, _) => fSI rOut.state + fCI ch2 +
                              fE (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                          | .error _ => 0
                      | .error _ => 0
                  | none => fRK ch0 (mp.epoch - 1#64) mp.index +
                      match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                      | .ok (ch2, _) => fSI rOut.state + fCI ch2 +
                          fE (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                      | .error _ => 0
                | .error _ => 0
            | .error _ => 0
          rem ≤ pa0 - cDes - cFP ∧ minRem ≤ pa0 - cDes - cFP - rem := by
        intro st0 hfp pa0 minRem cDes cFP fSR fCF fAE fRK fSI fCI fE core hle hfin rem
        have hcore_eq : core = cDes + (cFP + rem) := by
          dsimp only [core, rem]
          congr 2
          cases hsr : st0.recv K sckaMsg with
          | error _ => rfl
          | ok rOut =>
            have hep := recvV1Post_epoch_ne_zero F K hnp_v1 hinner hdes hfp hsr
            have hep_f : (mp.epoch == 0#64) = false := beq_false_of_ne hep
            simp only [hep_f, Bool.false_eq_true, ↓reduceIte]
            congr 1
            cases chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
            | error _ => rfl
            | ok ch0 =>
              dsimp only
              cases rOut.key with
              | none =>
                simp only [Nat.zero_add]
                congr 1
                cases ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
                | ok p => rcases p with ⟨ch2, rk⟩; rfl
                | error e1 => cases e1 <;> rfl
              | some es =>
                dsimp only; congr 1
                cases ch0.addEpoch (spqrHkdfWith F) es with
                | error _ => rfl
                | ok ch1 =>
                  dsimp only; congr 1
                  cases ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
                  | ok p => rcases p with ⟨ch2, rk⟩; rfl
                  | error e1 => cases e1 <;> rfl
        rw [hcore_eq] at hle hfin
        exact ⟨by omega, by omega⟩
      ir_sep_apply (m.Heap_mono hpa1 hsa1)
      exact IRReaches.conseq (by sep_frame)
        (v1_b64 e (pa := pa - d.msgDeserPhys mp.epoch mp.remaining) (sa := sa - d.msgDeserSlots mp.epoch mp.remaining)
          hrecv_eq hinner hdes htail39 hmsg_repack hdf hpa_fp hsa_fp
          (fun err hfp => by rw [hfp] at hpa_fin; simp only [Nat.add_zero] at hpa_fin; omega)
          (fun err hfp => by rw [hfp] at hsa_fin; simp only [Nat.add_zero] at hsa_fin; omega)
          (fun st0 hfp => by
            rw [hfp] at hpa_v1 hpa_fin; dsimp only at hpa_v1 hpa_fin
            exact hstep_cost st0 hfp pa (e.physAvail - recvPhysNeed d e.stateBs e.msgBs)
              (d.msgDeserPhys mp.epoch mp.remaining) (d.statesFromPbPhys pb)
              d.statesRecvPhys d.chainFromPhys d.chainAddEpochPhys d.chainRecvKeyPhys
              d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys hpa_v1 hpa_fin)
          (fun st0 hfp => by
            rw [hfp] at hsa_v1 hsa_fin; dsimp only at hsa_v1 hsa_fin
            exact hstep_cost st0 hfp sa (e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs)
              (d.msgDeserSlots mp.epoch mp.remaining) (d.statesFromPbSlots pb)
              d.statesRecvSlots d.chainFromSlots d.chainAddEpochSlots d.chainRecvKeySlots
              d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots hsa_v1 hsa_fin)
          (by omega))

end V1Blocks

end LibsignalBinary.Proofs.Spqr.TopApiVDecV1
