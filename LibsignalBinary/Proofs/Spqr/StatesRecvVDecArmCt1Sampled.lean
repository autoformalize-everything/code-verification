/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics

/-!
# SPQR v1.6.0 `States::recv` VDec Arm 7 `Ct1Sampled` (`StatesRecvVDecArmCt1Sampled`)

VDec proof of Arm 7 (`Ct1Sampled`, niche-tagged `word0 ∈ {0, 1}`, jump-table index `7`, `blk 28`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmCt1Sampled

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails subPState
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (IRReaches AllocaId AllocaBaseOk Val)
open VDec.Lift (abiCallSpec abiCallSpecSret)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch MlKem States Message PolyEncoder PolyDecoder spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (spqrStatesRecvMachCFG spqrStatesRecvIR)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn ChunkOwn PolyDecoderOwn PolyEncoderOwn
  PointSliceOwn PolySliceOwn SortedSetSliceOwn AuthenticatorOwn SpqrByteVecOwn
  SpqrOptByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts Ct1SentRecvEkResOwn SendCt2OutOwn
  ct1SentRecvEkSpec ct1SentEkRecvSendCt2Spec sendCt2EncoderSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn relocatable_spqrByteVecOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq statesRecvCalleeEnv
  epilogueStateBytes_length hab_ab_bnd hab_ab_al8
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  ByteVecTail spqrByteVecOwn_unpack spqrByteVecOwn_pack
  byteVecTail_zero byteVecTail_reclaim cap_eq_zero_of_bv
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim slice_append_contig
  relocatable_unchunkedCt2SentOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  rustOrd64_eval subPState_u8_ne_true subPState_u8_eq_false
  join_b496_528 epilogueSliceBytes epilogueStateBytes_eq_928
  statesRecv_lift_spec_mod16 statesRecvTailPost statesRecvIrPost StatesRecvReaches
  epilogue_163_raw_ok epilogue_163_finish_ok pack_epilogue_result_none
  logFilterOff_ls2 logFilterOff_repack
  addPState_eq_false_of_lt63 open_spqrErrorOwn open_authenticator_cap_lt
  messageOwn_open_tag_ne
  leBytes64_word64OfBytesLE_eq_take_drop leBytes128_word128OfBytesLE_eq_readSlice
  epilogueStateBytes_take464_off epilogueStateBytes_take536_off
  word128_take_drop_k word128_take_k word128_drop_k word64_take_drop word64_take0 word64_drop_k
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (send_ct2_lengths)

/-! ## 1. Private Spatial & Byte-Slice Helpers -/

private abbrev Ct1St (F : ShaCompress) :=
  CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)

private abbrev UcCt1Ek (F : ShaCompress) :=
  CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)

private abbrev UcCt2 (F : ShaCompress) :=
  CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent (spqrAuthApi F)

private abbrev RelocFn (n : Nat) (bs : List (BitVec 8)) (H : SepProp) (P : BitVec 64 → SepProp) :
    Prop :=
  ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H ⊢ P dst)

private theorem leBytes64_word64_0 (l : List (BitVec 8)) (hl : l.length = 8) :
    leBytes64 (word64OfBytesLE l 0) = l := by
  rw [leBytes64_word64OfBytesLE_eq_take_drop l (off := 0) (by omega)]; simp [hl]

private theorem leBytes128_word128_0 (l : List (BitVec 8)) (hl : l.length = 16) :
    leBytes128 (word128OfBytesLE l 0) = l := by
  rw [leBytes128_word128OfBytesLE_eq_readSlice l (off := 0) (by omega)]; simp [hl]

private theorem join_32_16_16 (addr : BitVec 64) (w0 w1 : BitVec 128) :
    (ptsTo addr .full (leBytes128 w0) ∗ ptsTo (addr + 16#64) .full (leBytes128 w1)) ⊢
    ptsTo addr .full (leBytes128 w0 ++ leBytes128 w1) := by
  rw [ptsTo_append (by simp)]
  have h16 : BitVec.ofNat 64 (leBytes128 w0).length = 16#64 := by simp
  rw [h16]; exact Entails.rfl

private theorem ptsTo_split_at (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs ⊢
      ptsTo addr dq (List.take n bs) ∗ ptsTo (addr + BitVec.ofNat 64 n) dq (List.drop n bs) := by
  have hcat : List.take n bs ++ List.drop n bs = bs := List.take_append_drop n bs
  have hlen : (List.take n bs).length = n := by simp [hn]
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := List.take n bs) (bs2 := List.drop n bs)
    (by simp [List.length_take, List.length_drop]; omega)
  rw [hcat, hlen] at happ
  exact Entails.of_eq happ

private theorem join_ptsTo_pair (addr : BitVec 64) (dq : Dfrac) (b1 b2 : List (BitVec 8))
    (n1 : Nat) (hn1 : b1.length = n1) (hbnd : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo addr dq b1 ∗ ptsTo (addr + BitVec.ofNat 64 n1) dq b2) ⊢
      ptsTo addr dq (b1 ++ b2) := by
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := b1) (bs2 := b2) hbnd
  rw [hn1] at happ
  exact Entails.of_eq happ.symm

private theorem join_16_8_rem (base : BitVec 64) (w128 : BitVec 128) (w64 : BitVec 64)
    (rem : List (BitVec 8)) (hrem : rem.length = 392) :
    (ptsTo base .full (leBytes128 w128) ∗ ptsTo (base + 16#64) .full (leBytes64 w64) ∗
      ptsTo (base + 24#64) .full rem) ⊢
    ptsTo base .full (leBytes128 w128 ++ (leBytes64 w64 ++ rem)) := by
  rw [ptsTo_append (by simp [hrem]), ptsTo_append (by simp [hrem])]
  have h16 : BitVec.ofNat 64 (leBytes128 w128).length = 16#64 := by simp
  have h8 : BitVec.ofNat 64 (leBytes64 w64).length = 8#64 := by simp
  rw [h16, h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem join_slice_0 (base : BitVec 64) (bs : List (BitVec 8)) (n1 n2 : Nat)
    (hle : n1 + n2 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (List.take n1 bs) ∗
      ptsTo (base + BitVec.ofNat 64 n1) .full (List.take n2 (List.drop n1 bs))) ⊢
    ptsTo base .full (List.take (n1 + n2) bs) := by
  have h1 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := List.take n1 bs) (bs2 := List.take n2 (List.drop n1 bs)) (by simp; omega)
  rw [← List.take_add, show (List.take n1 bs).length = n1 by simp; omega] at h1
  exact Entails.of_eq h1.symm

private theorem word64OfBytesLE_append_left (b1 b2 : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ b1.length) :
    word64OfBytesLE (b1 ++ b2) off = word64OfBytesLE b1 off := by
  rw [← VDec.IR.word64OfBytesLE_readSlice (b1 ++ b2) off, ← VDec.IR.word64OfBytesLE_readSlice b1 off]
  have htk : AtomSep.Pure.readSlice (b1 ++ b2) off 8 = AtomSep.Pure.readSlice b1 off 8 := by
    simp only [AtomSep.Pure.readSlice, List.drop_append]
    rw [List.take_append_of_le_length (by simp; omega)]
  rw [htk]

private theorem word128OfBytesLE_append_left (b1 b2 : List (BitVec 8)) (off : Nat)
    (h : off + 16 ≤ b1.length) :
    word128OfBytesLE (b1 ++ b2) off = word128OfBytesLE b1 off := by
  have h1 := leBytes128_word128OfBytesLE_eq_readSlice (b1 ++ b2) (off := off) (by simp; omega)
  have h2 := leBytes128_word128OfBytesLE_eq_readSlice b1 (off := off) h
  have htk : List.take 16 (List.drop off (b1 ++ b2)) = List.take 16 (List.drop off b1) := by
    rw [List.drop_append, List.take_append_of_le_length (by simp; omega)]
  have hle : leBytes128 (word128OfBytesLE (b1 ++ b2) off) = leBytes128 (word128OfBytesLE b1 off) := by
    rw [h1, h2, htk]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) hle

private theorem word64OfBytesLE_append_right (b1 b2 : List (BitVec 8)) (off : Nat)
    (h : b1.length ≤ off) :
    word64OfBytesLE (b1 ++ b2) off = word64OfBytesLE b2 (off - b1.length) := by
  rw [← VDec.IR.word64OfBytesLE_readSlice (b1 ++ b2) off,
      ← VDec.IR.word64OfBytesLE_readSlice b2 (off - b1.length)]
  have htk : AtomSep.Pure.readSlice (b1 ++ b2) off 8 =
      AtomSep.Pure.readSlice b2 (off - b1.length) 8 := by
    simp only [AtomSep.Pure.readSlice, List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
  rw [htk]

private theorem word128OfBytesLE_append_right (b1 b2 : List (BitVec 8)) (off : Nat)
    (h1 : b1.length ≤ off) (h2 : off + 16 ≤ b1.length + b2.length) :
    word128OfBytesLE (b1 ++ b2) off = word128OfBytesLE b2 (off - b1.length) := by
  have ha := leBytes128_word128OfBytesLE_eq_readSlice (b1 ++ b2) (off := off) (by simp; omega)
  have hb := leBytes128_word128OfBytesLE_eq_readSlice b2 (off := off - b1.length) (by omega)
  have htk : List.take 16 (List.drop off (b1 ++ b2)) =
      List.take 16 (List.drop (off - b1.length) b2) := by
    rw [List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append]
  have hle : leBytes128 (word128OfBytesLE (b1 ++ b2) off) =
      leBytes128 (word128OfBytesLE b2 (off - b1.length)) := by
    rw [ha, hb, htk]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) hle

private theorem word128_16_8_rem_0 (w128 : BitVec 128) (w64 : BitVec 64) (rem : List (BitVec 8)) :
    word128OfBytesLE (leBytes128 w128 ++ (leBytes64 w64 ++ rem)) 0 = w128 := by
  rw [word128OfBytesLE_append_left _ _ 0 (by simp), AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem word64_16_8_rem_16 (w128 : BitVec 128) (w64 : BitVec 64) (rem : List (BitVec 8)) :
    word64OfBytesLE (leBytes128 w128 ++ (leBytes64 w64 ++ rem)) 16 = w64 := by
  rw [word64OfBytesLE_append_right _ _ 16 (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, Nat.sub_self]
  rw [word64OfBytesLE_append_left _ _ 0 (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem or8_of_mod16 {a : BitVec 64} (h16 : a.toNat % 16 = 0) :
    ((a + 2672#64) ||| 8#64) = a + 2680#64 := by
  have h0 : (a + 2672#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]; change (a.toNat + 2672) % 2 ^ 64 % 16 = 0; omega
  have h15 : (a + 2672#64) &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    exact h0
  have hdisj : (a + 2672#64) &&& 8#64 = 0#64 := by
    have h8 : (15#64 : BitVec 64) &&& 8#64 = 8#64 := by decide
    rw [← h8, ← BitVec.and_assoc, h15, BitVec.zero_and]
  have h1 : ((a + 2672#64) ||| 8#64) = (a + 2672#64) + 8#64 :=
    (BitVec.add_eq_or_of_and_eq_zero (a + 2672#64) 8#64 hdisj).symm
  rw [h1, BitVec.add_assoc]; rfl

private theorem ct1Sent_recv_ek_ct1_eq {F : ShaCompress} {K : MlKem}
    {self : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F)}
    {ep : Epoch} {ek : List (BitVec 8)}
    {uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)}
    (h : self.recv_ek K ep ek = .ok uc') :
    uc'.ct1 = self.ct1 := by
  unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek at h
  split at h
  · simp at h
  · split at h
    · cases h; rfl
    · simp at h

private theorem open_polyEncoderTag64Own (block : BitVec 64 → Nat → SepProp)
    (enc : PolyEncoder) (ptr : BitVec 64) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp) (encTag : BitVec 64),
        ⌜bs.length = 400 ∧ word64OfBytesLE bs 0 = encTag ∧
          encTag = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∧
          (encTag = 0#64 ∨ encTag = 1#64) ∧
          (∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ PolyEncoderTag64Own block dst .full enc))⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  have hcore : ∀ (tag : BitVec 64) (sliceOwn : BitVec 64 → SepProp) (pad1 : List (BitVec 8)),
      ptr.toNat + 400 ≤ 2 ^ 64 → pad1.length = 4 →
      tag = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) →
      (tag = 0#64 ∨ tag = 1#64) →
      Relocatable 384 sliceOwn →
      (∀ dst, dst.toNat + 400 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 tag) ∗ sliceOwn (dst + 8#64) ∗
          ptsTo (dst + 0x188#64) .full (Arm64.leBytes32 enc.idx) ∗
          ptsTo (dst + 0x18c#64) .full pad1) ⊢ PolyEncoderTag64Own block dst .full enc) →
      (ptsToU64 ptr .full tag ∗ sliceOwn (ptr + 8#64) ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢
        ∃ₛ (bs : List (BitVec 8)) (H : SepProp) (encTag : BitVec 64),
          ⌜bs.length = 400 ∧ word64OfBytesLE bs 0 = encTag ∧
            encTag = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∧
            (encTag = 0#64 ∨ encTag = 1#64) ∧
            (∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
              (ptsTo dst .full bs ∗ H ⊢ PolyEncoderTag64Own block dst .full enc))⌝ ∗
          ptsTo ptr .full bs ∗ H := by
    intro tag sliceOwn pad1 hbnd hpad1 htag_m htag_or hrel hpack
    have hopen := hrel (ptr + 8#64) (add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 384) (by omega))
    refine Entails.trans (by sep_perm : _ ⊢ sliceOwn (ptr + 8#64) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hopen) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs384 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs384, hrec384⟩ => ?_
    let bsAll := leBytes64 tag ++ (bs384 ++ (Arm64.leBytes32 enc.idx ++ pad1))
    refine Entails.trans ?_ (sepExists_intro _ bsAll)
    refine Entails.trans ?_ (sepExists_intro _ H)
    refine Entails.trans ?_ (sepExists_intro _ tag)
    have hlen : bsAll.length = 400 := by simp [bsAll, hbs384, hpad1]
    have hw0 : word64OfBytesLE bsAll 0 = tag := by
      rw [word64OfBytesLE_append_left (leBytes64 tag) _ 0 (by simp)]
      exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
    have hsplit : ∀ p : BitVec 64,
        ptsTo p .full bsAll =
          ptsTo p .full (leBytes64 tag) ∗ ptsTo (p + 8#64) .full bs384 ∗
          ptsTo (p + 0x188#64) .full (Arm64.leBytes32 enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1 := by
      intro p; dsimp only [bsAll]
      rw [ptsTo_append (by simp [hbs384, hpad1]), ptsTo_append (by simp [hbs384, hpad1]),
          ptsTo_append (by simp [hpad1])]
      have h8 : BitVec.ofNat 64 (leBytes64 tag).length = 8#64 := by simp
      have h384 : BitVec.ofNat 64 bs384.length = 384#64 := by rw [hbs384]
      have h4 : BitVec.ofNat 64 (Arm64.leBytes32 enc.idx).length = 4#64 := by simp
      rw [h8, h384, h4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left ⟨hlen, hw0, htag_m, htag_or, ?_⟩ ?_
    · intro dst hdst; rw [hsplit dst]
      have hr := hrec384 (dst + 8#64) (add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 384) (by omega))
      refine Entails.trans ?_ (hpack dst hdst); sep_rw [hr]; sep_perm
    · rw [hsplit ptr]
      change _ ⊢ (ptsToU64 ptr .full tag ∗ ptsTo (ptr + 8#64) .full bs384 ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ∗ H
      sep_perm
  refine Entails.trans (show PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ pad1 : List (BitVec 8), ⌜ptr.toNat + 400 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        match enc.s with
        | .points pts => ⌜pts.length = 16⌝ ∗ ptsToU64 ptr .full 0#64 ∗
            PointSliceOwn block (ptr + 8#64) .full pts
        | .polys polys => ⌜polys.length = 16⌝ ∗ ptsToU64 ptr .full 1#64 ∗
            PolySliceOwn block (ptr + 8#64) .full polys
      from Entails.rfl) ?_
  refine sepExists_elim fun pad1 => pure_sepConj_elim_left fun ⟨hbnd, hpad1⟩ => ?_
  cases hs : enc.s with
  | points pts =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpts => ?_
    have hc := hcore 0#64 (fun p => PointSliceOwn block p .full pts) pad1 hbnd hpad1 (by rw [hs])
      (Or.inl rfl) (by simpa [hpts] using relocatable_pointSliceOwn block pts) fun dst hdst => by
        dsimp only [PolyEncoderTag64Own]; rw [hs]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hdst, hpad1⟩ ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hpts Entails.rfl)))
        sep_perm
    rw [hs] at hc
    exact Entails.trans (by sep_perm) hc
  | polys polys =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpolys => ?_
    have hc := hcore 1#64 (fun p => PolySliceOwn block p .full polys) pad1 hbnd hpad1 (by rw [hs])
      (Or.inr rfl) (by simpa [hpolys] using relocatable_polySliceOwn block polys) fun dst hdst => by
        dsimp only [PolyEncoderTag64Own]; rw [hs]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hdst, hpad1⟩ ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hpolys Entails.rfl)))
        sep_perm
    rw [hs] at hc
    exact Entails.trans (by sep_perm) hc

private theorem open_authVec3Epoch (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (v1 v2 v3 : List (BitVec 8)) (ep : Epoch) (ptr : BitVec 64) :
    (⌜ptr.toNat + 128 ≤ 2 ^ 64⌝ ∗ AuthenticatorOwn block ptr .full auth ∗
      SpqrByteVecOwn block (ptr + 0x30#64) .full v1 ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full v2 ∗
      SpqrByteVecOwn block (ptr + 0x60#64) .full v3 ∗
      ptsToU64 (ptr + 0x78#64) .full ep) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 128 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 120 = ep ∧
          ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              ⌜dst.toNat + 128 ≤ 2 ^ 64⌝ ∗ AuthenticatorOwn block dst .full auth ∗
              SpqrByteVecOwn block (dst + 0x30#64) .full v1 ∗
              SpqrByteVecOwn block (dst + 0x48#64) .full v2 ∗
              SpqrByteVecOwn block (dst + 0x60#64) .full v3 ∗
              ptsToU64 (dst + 0x78#64) .full ep)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hrel72 := Relocatable.seq
    (Relocatable.seq (relocatable_spqrByteVecOwn block v1) (relocatable_spqrByteVecOwn block v2))
    (relocatable_spqrByteVecOwn block v3)
  have hopen72 := hrel72 (ptr + 0x30#64) (add_ofNat_bound (ptr := ptr) (n1 := 0x30) (n2 := 72) (by omega))
  dsimp only at hopen72; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen72
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block ptr .full auth ∗
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full v1 ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full v2) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full v3) ∗
    ptsToU64 (ptr + 0x78#64) .full ep) ?_
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full v1 ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full v2) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full v3) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen72) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs72 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H72 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs72, hrec72⟩ => ?_
  let bsAll := bs48 ++ (bs72 ++ leBytes64 ep)
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ H72))
  have hlen : bsAll.length = 128 := by simp [bsAll, hbs48, hbs72]
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 :=
    word64OfBytesLE_append_left bs48 _ 0 (by omega)
  have hw120 : word64OfBytesLE bsAll 120 = ep := by
    dsimp only [bsAll]
    rw [word64OfBytesLE_append_right bs48 _ 120 (by omega), show 120 - bs48.length = 72 by omega,
        word64OfBytesLE_append_right bs72 _ 72 (by omega), show 72 - bs72.length = 0 by omega]
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  have hsplit : ∀ p : BitVec 64,
      ptsTo p .full bsAll =
        ptsTo p .full bs48 ∗ ptsTo (p + 0x30#64) .full bs72 ∗ ptsToU64 (p + 0x78#64) .full ep := by
    intro p; dsimp only [bsAll, ptsToU64]
    rw [ptsTo_append (by simp [hbs48, hbs72]), ptsTo_append (by simp [hbs72])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    rw [h48, h72]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, hw120, ?_⟩ ?_
  · intro dst hdst; rw [hsplit dst]
    refine pure_sepConj_intro_left hdst ?_
    have hra := hreca dst (by omega)
    have hr72 := hrec72 (dst + 0x30#64) (add_ofNat_bound (ptr := dst) (n1 := 0x30) (n2 := 72) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr72
    sep_rw [hra, hr72]; sep_perm
  · rw [hsplit ptr]; sep_perm

private theorem open_unchunkedCt1SentOwn {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F))
    (ptr : BitVec 64) :
    UnchunkedCt1SentOwn block ptr .full u ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 128 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 120 = u.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ UnchunkedCt1SentOwn block dst .full u)⌝ ∗
        ptsTo ptr .full bs ∗ H :=
  open_authVec3Epoch block u.auth u.hdr u.es u.ct1 u.epoch ptr

private theorem open_unchunkedCt1SentEkReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F))
    (ptr : BitVec 64) :
    UnchunkedCt1SentEkReceivedOwn block ptr .full u ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 128 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ UnchunkedCt1SentEkReceivedOwn block dst .full u)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  refine Entails.trans (open_authVec3Epoch block u.auth u.es u.ek u.ct1 u.epoch ptr) ?_
  refine sepExists_elim fun bs => sepExists_elim fun H => pure_sepConj_elim_left fun ⟨hl, hc, _, hr⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  exact pure_sepConj_intro_left ⟨hl, hc, hr⟩ Entails.rfl

private theorem pack_ct1Sampled_statesOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (bsEnc bsUc bsDec : List (BitVec 8)) (Henc Huc Hdec : SepProp)
    (hout : outPtr.toNat + 928 ≤ 2 ^ 64)
    (henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec : bsDec.length = 400)
    (hrec_enc : ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
      (ptsTo dst .full bsEnc ∗ Henc ⊢ PolyEncoderTag64Own block dst .full s'.sending_ct1))
    (hrec_uc : ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
      (ptsTo dst .full bsUc ∗ Huc ⊢ UnchunkedCt1SentOwn block dst .full s'.uc))
    (hrec_dec : ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
      (ptsTo dst .full bsDec ∗ Hdec ⊢ PolyDecoderOwn block dst .full s'.receiving_ek)) :
    (ptsTo outPtr .full (bsEnc ++ (bsUc ++ bsDec)) ∗ Henc ∗ Huc ∗ Hdec) ⊢
      StatesOwn block outPtr .full (.ct1Sampled s') := by
  dsimp only [StatesOwn]
  rw [ptsTo_append (by simp [henc, huc, hdec]), ptsTo_append (by simp [huc, hdec])]
  have h400 : BitVec.ofNat 64 bsEnc.length = 0x190#64 := by rw [henc]
  have h128 : BitVec.ofNat 64 bsUc.length = 0x80#64 := by rw [huc]
  rw [h400, h128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine pure_sepConj_intro_left hout ?_
  have hr1 := hrec_enc outPtr (by omega)
  have hr2 := hrec_uc (outPtr + 0x190#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x190) (n2 := 128) (by omega))
  have hr3 := hrec_dec (outPtr + 0x210#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x210) (n2 := 400) (by omega))
  sep_rw [hr1, hr2, hr3]; sep_perm

private theorem wpOps_call5_polyEncoderTag64 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (argIdx : Nat) (ops : List VDec.IR.Op) (env : List Val)
    (Kpost : List Val → SepProp → Prop)
    (ptr : BitVec 64) (enc : PolyEncoder) (physAvail slotsAvail : Nat) (frame : SepProp)
    (harg : VDec.IR.envGet env argIdx = Val.i64 (ptr + 8#64))
    (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64)
    (hk : ∀ physMid, physAvail ≤ physMid →
      VDec.IR.wpOps (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab ops env
        (ptsToUninit ptr 400 ∗ m.Heap physMid slotsAvail ∗ frame) Kpost) :
    VDec.IR.wpOps (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      (VDec.IR.Op.call 5 [argIdx] 0 :: ops) env
      (PolyEncoderTag64Own m.Block ptr .full enc ∗ m.Heap physAvail slotsAvail ∗ frame) Kpost := by
  have hdrop : ∀ (w0 : BitVec 64) (pad1 : List (BitVec 8)) (sliceOwn : SepProp),
      pad1.length = 4 →
      (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).hasCall 5
        (abiCallSpec 1 0 (dropGlueSpec m.Heap (ptr + 8#64) 0x180
          sliceOwn physAvail slotsAvail deps.dropPoly16SN)) →
      VDec.IR.wpOps (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (VDec.IR.Op.call 5 [argIdx] 0 :: ops) env
        (ptsToU64 ptr .full w0 ∗ sliceOwn ∗
          ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
          m.Heap physAvail slotsAvail ∗ frame) Kpost := by
    intro w0 pad1 sliceOwn hpad1 hcal
    refine VDec.IR.wpOps_call0
      (spec := abiCallSpec 1 0 (dropGlueSpec m.Heap (ptr + 8#64) 0x180
        sliceOwn physAvail slotsAvail deps.dropPoly16SN))
      (R := ptsToU64 ptr .full w0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1 ∗ frame) hcal
      (by simp only [VDec.IR.envGetList, harg]
          dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre, dropGlueSpec]
          change _ ⊢ (⌜ptr + 8#64 = ptr + 8#64 ∧ (ptr + 8#64).toNat + 0x180 ≤ 2 ^ 64⌝ ∗
            sliceOwn ∗ m.Heap physAvail slotsAvail) ∗ _
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨rfl, add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 0x180) (by omega)⟩ Entails.rfl))
          sep_perm) ?_
    dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost, dropGlueSpec]
    change VDec.IR.wpOps _ ab ops env
      ((∃ₛ physAfter, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit (ptr + 8#64) 0x180 ∗
        m.Heap physAfter slotsAvail) ∗ _) Kpost
    rw [AtomSep.sepExists_sepConj_left]; refine VDec.IR.wpOps.exists_left fun physMid => ?_
    rw [sepConj_assoc]; refine VDec.IR.wpOps.pure_left fun hpmid => ?_
    refine VDec.IR.wpOps.conseq ?_ (VDec.IR.wpOps.bupd (hk physMid hpmid))
    have hu0 : ptsToU64 ptr .full w0 ⊢ |==> ptsToUninit ptr 8 :=
      AtomSep.ptsTo_uninit_of_full ptr (leBytes64 w0)
    have hu1 : ptsToU32 (ptr + 0x188#64) .full enc.idx ⊢ |==> ptsToUninit (ptr + 0x188#64) 4 :=
      AtomSep.ptsTo_uninit_of_full (ptr + 0x188#64) (Arm64.leBytes32 enc.idx)
    have hu2 : ptsTo (ptr + 0x18c#64) .full pad1 ⊢ |==> ptsToUninit (ptr + 0x18c#64) 4 := by
      simpa [hpad1] using AtomSep.ptsTo_uninit_of_full (ptr + 0x18c#64) pad1
    have hreclaim :
        (ptsToU64 ptr .full w0 ∗ ptsToUninit (ptr + 8#64) 0x180 ∗
          ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢
        |==> ptsToUninit ptr 400 := by
      refine Entails.trans (AtomSep.sepConj_mono hu0
        (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hu1 hu2))) ?_
      refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)) ?_
      refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
      have ha1 := ptsToUninit_add (addr := ptr + 0x188#64) (m := 4) (n := 4) (by decide)
      have ha2 := ptsToUninit_add (addr := ptr + 8#64) (m := 384) (n := 8) (by decide)
      have ha3 := ptsToUninit_add (addr := ptr) (m := 8) (n := 392) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
      exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit ptr 8 ∗
          (ptsToUninit (ptr + 8#64) 384 ∗
            (ptsToUninit (ptr + 0x188#64) 4 ∗ ptsToUninit (ptr + 0x18c#64) 4)))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq ha1.symm)))
          (Entails.trans (sepConj_mono_right _ (Entails.of_eq ha2.symm)) (Entails.of_eq ha3.symm)))
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 ptr .full w0 ∗
        ptsToUninit (ptr + 8#64) 0x180 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1) ∗ m.Heap physMid slotsAvail ∗ frame) ?_
    exact Entails.trans (sepConj_mono_left _ hreclaim) (AtomSep.bupd_frame_r _ _)
  dsimp only [PolyEncoderTag64Own]
  rw [AtomSep.sepExists_sepConj_left]; refine VDec.IR.wpOps.exists_left fun pad1 => ?_
  rw [sepConj_assoc]; refine VDec.IR.wpOps.pure_left fun ⟨_, hpad1⟩ => ?_
  cases hs : enc.s with
  | points pts =>
    dsimp only
    refine VDec.IR.wpOps.conseq (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine VDec.IR.wpOps.pure_left fun hpts => ?_
    exact VDec.IR.wpOps.conseq (by sep_perm)
      (hdrop 0#64 pad1 (PointSliceOwn m.Block (ptr + 8#64) .full pts) hpad1
        (Or.inl ⟨ptr + 8#64, pts, physAvail, slotsAvail, hpts, rfl⟩))
  | polys polys =>
    dsimp only
    refine VDec.IR.wpOps.conseq (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine VDec.IR.wpOps.pure_left fun hpolys => ?_
    exact VDec.IR.wpOps.conseq (by sep_perm)
      (hdrop 1#64 pad1 (PolySliceOwn m.Block (ptr + 8#64) .full polys) hpad1
        (Or.inr ⟨ptr + 8#64, polys, physAvail, slotsAvail, hpolys, rfl⟩))

private theorem join_128_blk121 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 128) :
    (ptsToU64 base .full (word64OfBytesLE (List.take 8 bs) 0) ∗
      ptsToU64 (base + 8#64) .full (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0) ∗
      ptsToU64 (base + 24#64) .full (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)) ∗
      ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 48 bs)) 0)) ∗
      ptsTo (base + 64#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 64 bs)) 0)) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 80 bs)) 0)) ∗
      ptsTo (base + 96#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 96 bs)) 0)) ∗
      ptsTo (base + 112#64) .full (leBytes128 (word128OfBytesLE (List.drop 112 bs) 0))) ⊢
      ptsTo base .full bs := by
  dsimp only [ptsToU64]
  have hle64 : ∀ off, off + 8 ≤ 128 →
      leBytes64 (word64OfBytesLE (List.take 8 (List.drop off bs)) 0) = List.take 8 (List.drop off bs) :=
    fun off hoff => leBytes64_word64_0 _ (by simp [hbs]; omega)
  have hle128 : ∀ off, off + 16 ≤ 128 →
      leBytes128 (word128OfBytesLE (List.take 16 (List.drop off bs)) 0) = List.take 16 (List.drop off bs) :=
    fun off hoff => leBytes128_word128_0 _ (by simp [hbs]; omega)
  have hle112 : leBytes128 (word128OfBytesLE (List.drop 112 bs) 0) = List.take 16 (List.drop 112 bs) := by
    rw [leBytes128_word128_0 _ (by simp [hbs]), List.take_of_length_le (by simp [hbs])]
  have hle0 : leBytes64 (word64OfBytesLE (List.take 8 bs) 0) = List.take 8 bs := by
    simpa using hle64 0 (by omega)
  rw [hle0, hle64 8 (by omega), hle64 16 (by omega), hle64 24 (by omega),
      hle128 32 (by omega), hle128 48 (by omega), hle128 64 (by omega),
      hle128 80 (by omega), hle128 96 (by omega), hle112]
  sep_rw [join_slice_0 base bs 8 8 (by omega) (by omega),
    join_slice_0 base bs 16 8 (by omega) (by omega),
    join_slice_0 base bs 24 8 (by omega) (by omega),
    join_slice_0 base bs 32 16 (by omega) (by omega),
    join_slice_0 base bs 48 16 (by omega) (by omega),
    join_slice_0 base bs 64 16 (by omega) (by omega),
    join_slice_0 base bs 80 16 (by omega) (by omega),
    join_slice_0 base bs 96 16 (by omega) (by omega),
    join_slice_0 base bs 112 16 (by omega) (by omega)]
  rw [List.take_of_length_le (by omega : bs.length ≤ 128)]; exact Entails.rfl

private theorem join_56_blk122 (base : BitVec 64) (bs tail8 : List (BitVec 8))
    (hbs : bs.length = 56) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 48 bs)) 0)) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 16 (List.take 48 bs))) 0)) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.drop 32 (List.take 48 bs)) 0)) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE (List.drop 48 bs ++ tail8) 0)) ⊢
      ptsTo base .full bs := by
  dsimp only [ptsToU64]
  have h48 : leBytes64 (word64OfBytesLE (List.drop 48 bs ++ tail8) 0) = List.take 8 (List.drop 48 bs) := by
    rw [word64OfBytesLE_append_left (List.drop 48 bs) tail8 0 (by simp [hbs]),
        leBytes64_word64_0 _ (by simp [hbs]), List.take_of_length_le (by simp [hbs])]
  rw [leBytes128_word128_0 _ (by simp [hbs]), leBytes128_word128_0 _ (by simp [hbs]),
      leBytes128_word128_0 _ (by simp [hbs]), h48]
  simp only [List.drop_take, List.take_take]
  sep_rw [join_slice_0 base bs 16 16 (by omega) (by omega),
    join_slice_0 base bs 32 16 (by omega) (by omega),
    join_slice_0 base bs 48 8 (by omega) (by omega)]
  rw [List.take_of_length_le (by omega : bs.length ≤ 56)]; exact Entails.rfl

private theorem join_128_blk119 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 128) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 bs)) 0)) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 bs)) 0)) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.drop 32 bs))) 0)) ∗
      ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.drop 32 bs))) 0)) ∗
      ptsTo (base + 64#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.drop 64 bs))) 0)) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.drop 64 bs))) 0)) ∗
      ptsTo (base + 96#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 96 bs)) 0)) ∗
      ptsTo (base + 112#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.drop 96 bs)) 0))) ⊢
      ptsTo base .full bs := by
  repeat rw [leBytes128_word128_0 _ (by simp [hbs])]
  simp only [List.take_take, List.drop_take, List.drop_drop]
  rw [show List.drop 112 bs = List.take 16 (List.drop 112 bs) from
    (List.take_of_length_le (by simp [hbs])).symm]
  sep_rw [join_slice_0 base bs 16 16 (by omega) (by omega),
    join_slice_0 base bs 32 16 (by omega) (by omega),
    join_slice_0 base bs 48 16 (by omega) (by omega),
    join_slice_0 base bs 64 16 (by omega) (by omega),
    join_slice_0 base bs 80 16 (by omega) (by omega),
    join_slice_0 base bs 96 16 (by omega) (by omega),
    join_slice_0 base bs 112 16 (by omega) (by omega)]
  rw [List.take_of_length_le (by omega : bs.length ≤ 128)]; exact Entails.rfl

/-! ## 2. Unchanged Return (`blk 114/127 → 128 → 163`) & Error Drop (`blk 30..40 → tailCall 4`) -/

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  (deps : SpqrRecvDeps F K onExit pl ctx m)
  (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)

private theorem ct1Sampled_blk128_ok (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (post tailPost : List Val → SepProp) (frame : SepProp) (outPtr : BitVec 64) (s : Ct1St F)
    (bsEnc bsUc bsDec : List (BitVec 8)) (Henc Huc Hdec : SepProp)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec : bsDec.length = 400)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec : RelocFn 400 bsDec Hdec (fun d => PolyDecoderOwn m.Block d .full s.receiving_ek))
    (hpost :
      (StatesOwn m.Block outPtr .full (.ct1Sampled s) ∗
        OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    let bs928 := bsEnc ++ (bsUc ++ bsDec)
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      post 128
      [.v128 (word128OfBytesLE bs928 888), .v128 (word128OfBytesLE bs928 904),
       .i64 (word64OfBytesLE bs928 920),
       .i64 outPtr, .i64 (word64OfBytesLE bs928 504), .i64 (word64OfBytesLE bs928 24),
       .i64 (word64OfBytesLE bs928 0), .i64 (word64OfBytesLE bs928 8),
       .i64 (word64OfBytesLE bs928 32), .v128 (word128OfBytesLE bs928 40),
       .i64 (word64OfBytesLE bs928 56), .v128 (word128OfBytesLE bs928 64),
       .v128 (word128OfBytesLE bs928 88), .i64 (word64OfBytesLE bs928 104),
       .v128 (word128OfBytesLE bs928 112), .i64 (word64OfBytesLE bs928 128),
       .v128 (word128OfBytesLE bs928 136), .v128 (word128OfBytesLE bs928 152),
       .v128 (word128OfBytesLE bs928 168), .v128 (word128OfBytesLE bs928 184),
       .v128 (word128OfBytesLE bs928 200), .v128 (word128OfBytesLE bs928 216),
       .v128 (word128OfBytesLE bs928 232), .v128 (word128OfBytesLE bs928 248),
       .i64 (outPtr + 0x108#64),
       .v128 (word128OfBytesLE bs928 264), .v128 (word128OfBytesLE bs928 280),
       .v128 (word128OfBytesLE bs928 296), .v128 (word128OfBytesLE bs928 312),
       .v128 (word128OfBytesLE bs928 328), .v128 (word128OfBytesLE bs928 344),
       .v128 (word128OfBytesLE bs928 360), .v128 (word128OfBytesLE bs928 376),
       .v128 (word128OfBytesLE bs928 392), .v128 (word128OfBytesLE bs928 408),
       .v128 (word128OfBytesLE bs928 424), .v128 (word128OfBytesLE bs928 440),
       .i64 (word64OfBytesLE bs928 472), .i64 (word64OfBytesLE bs928 480)]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs928 464) ∗
        ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs928 80) ∗
        ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs928 456) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs928 16) ∗
        ptsToUninit (ab 0 + 432#64) 64 ∗
        ptsTo (ab 0 + 496#64) .full (List.take 376 (List.drop 512 bs928)) ∗
        ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full (leBytes128 (word128OfBytesLE bs928 488)) ∗
        ptsToUninit (ab 0 + 896#64) 3168 ∗
        Henc ∗ Huc ∗ Hdec ∗ frame)
      (tailPost := tailPost) := by
  intro bs928
  have hbs928 : bs928.length = 928 := by simp [bs928, henc, huc, hdec]
  ir_enter
  ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
  ir_steps_all
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_sep_apply (join_32_16_16 (ab 0 + 448#64) (word128OfBytesLE bs928 888) (word128OfBytesLE bs928 904))
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_raw_ok deps contracts ab hab post tailPost (Henc ∗ Huc ∗ Hdec ∗ frame)
      (word64OfBytesLE bs928 464) (word64OfBytesLE bs928 80)
      (word64OfBytesLE bs928 456) (word64OfBytesLE bs928 16) (word64OfBytesLE bs928 920)
      (b448 := leBytes128 (word128OfBytesLE bs928 888) ++ leBytes128 (word128OfBytesLE bs928 904))
      (b496 := List.take 376 (List.drop 512 bs928))
      (b880 := leBytes128 (word128OfBytesLE bs928 488))
      hout_bnd hb432 (by simp) (by simp [hbs928]) (by simp) ?_)
  · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
  · have h928 := epilogueStateBytes_eq_928 bs928 hbs928
    simp only [epilogueSliceBytes, Nat.reduceAdd] at h928
    rw [h928]
    have hpack := pack_ct1Sampled_statesOwn m.Block outPtr s bsEnc bsUc bsDec Henc Huc Hdec
      (by omega) henc huc hdec hrec_enc hrec_uc hrec_dec
    have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs928 480) b432
      (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
    refine Entails.trans ?_ hpost
    sep_rw [hpack, hopt]; sep_perm

private theorem ct1_join_split928 (selfPtr : BitVec 64)
    (bsEnc bsUc bsDec : List (BitVec 8))
    (hbsEnc : bsEnc.length = 400) (hbsUc : bsUc.length = 128) (hbsDec : bsDec.length = 400) :
    (ptsTo selfPtr .full bsEnc ∗ ptsTo (selfPtr + 0x190#64) .full bsUc ∗
      ptsTo (selfPtr + 0x210#64) .full bsDec) ⊢
      ptsTo selfPtr .full (List.take 512 (bsEnc ++ (bsUc ++ bsDec))) ∗
      ptsTo (selfPtr + 512#64) .full (List.take 376 (List.drop 512 (bsEnc ++ (bsUc ++ bsDec)))) ∗
      ptsTo (selfPtr + 888#64) .full (List.drop 888 (bsEnc ++ (bsUc ++ bsDec))) := by
  have h1 := join_ptsTo_pair (selfPtr + 0x190#64) .full bsUc bsDec 128 hbsUc (by omega)
  have h2 := join_ptsTo_pair selfPtr .full bsEnc (bsUc ++ bsDec) 400 hbsEnc
    (by simp [hbsEnc, hbsUc, hbsDec])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
  have hlen : (bsEnc ++ (bsUc ++ bsDec)).length = 928 := by simp [hbsEnc, hbsUc, hbsDec]
  have hsp1 := ptsTo_split_at selfPtr .full (bsEnc ++ (bsUc ++ bsDec)) 512 (by omega) (by omega)
  have hsp2 := ptsTo_split_at (selfPtr + 512#64) .full (List.drop 512 (bsEnc ++ (bsUc ++ bsDec))) 376
    (by simp [hlen]) (by simp [hlen])
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop] at hsp2
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo selfPtr .full bsEnc ∗
      (ptsTo (selfPtr + 0x190#64) .full bsUc ∗ ptsTo (selfPtr + 0x210#64) .full bsDec))
    (Entails.trans (sepConj_mono_right _ h1)
      (Entails.trans h2 (Entails.trans hsp1 (sepConj_mono_right _ hsp2))))

private abbrev ct1SampledUnchangedGoal (ab : AllocaId → BitVec 64)
    (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64) (s : Ct1St F) (encTag : BitVec 64)
    (bsEnc bsUc bsDec : List (BitVec 8)) (Henc Huc Hdec : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail bid : Nat) : Prop :=
  StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
    (.ok { key := none, state := .ct1Sampled s }) (MessageOwn msgPtr dqMsg msg)
    (LogFilterOff pl dqLog logVal) physAvail slotsAvail bid
    [.i64 selfPtr, .i64 (selfPtr + 0x108#64), .i64 outPtr, .i64 encTag]
    (ptsToUninit outPtr 960 ∗
      ptsTo selfPtr .full bsEnc ∗ Henc ∗
      ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗
      ptsTo (selfPtr + 0x210#64) .full bsDec ∗ Hdec ∗
      MessageOwn msgPtr dqMsg msg ∗
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
      m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
      ptsToUninit (ab 0) 4064)

local macro "ct1_unchanged_steps " ab:term "," hab:term "," selfPtr:term ","
    bs928:term "," hlen:term : tactic =>
  `(tactic| (
    ir_enter
    ir_alloca_split ($ab 0) [208, 192, 32, 64, 376, 8, 16, 3168]
    ir_alloca_split ($ab 0) [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    ir_alloca_split ($ab 0 + 208#64) [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    ir_alloca_split ($ab 0 + 400#64) [8, 8, 8, 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    ir_memcpy_uninit (List.take 376 (List.drop 512 $bs928)), $hlen,
      (hab_ab_bnd $hab 496 376 (by omega)),
      (add_ofNat_bound (ptr := $selfPtr) (n1 := 512) (n2 := 376) (by omega))
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_steps_all
    ir_alloca_reclaim $selfPtr 928 [512, 376, 40]
    ir_alloca_reclaim ($ab 0) 208 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    ir_alloca_reclaim ($ab 0 + 208#64) 192 [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    ir_alloca_reclaim ($ab 0) 400 [208, 192]
    conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
      VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]))

private theorem ct1_blk128_unchanged_post (ab : AllocaId → BitVec 64)
    (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64) (s : Ct1St F)
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat) :
    (StatesOwn m.Block outPtr .full (.ct1Sampled s) ∗
      OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
      ptsToUninit (ab 0) 4064 ∗
      (ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)) ⊢
      |==> statesRecvIrPost deps contracts ab outPtr selfPtr (.ct1Sampled s)
        (.ok { key := none, state := .ct1Sampled s }) (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail [] := by
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  dsimp only [statesRecvIrPost, statesRecvTailPost, StatesRecvResultOwn]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
  refine Entails.trans ?_ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
  sep_cancel

private theorem ct1Sampled_blk114_unchanged (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (encTag : BitVec 64) (bsEnc bsUc bsDec : List (BitVec 8))
    (Henc Huc Hdec : SepProp) (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hbsEnc : bsEnc.length = 400) (hbsUc : bsUc.length = 128) (hbsDec : bsDec.length = 400)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec : RelocFn 400 bsDec Hdec (fun d => PolyDecoderOwn m.Block d .full s.receiving_ek)) :
    ct1SampledUnchangedGoal deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
      s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail 114 := by
  ir_sep_apply (ct1_join_split928 selfPtr bsEnc bsUc bsDec hbsEnc hbsUc hbsDec)
  generalize hbs928_def : bsEnc ++ (bsUc ++ bsDec) = bs928
  have hbs928 : bs928.length = 928 := by rw [← hbs928_def]; simp [hbsEnc, hbsUc, hbsDec]
  ct1_unchanged_steps ab, hab, selfPtr, bs928, (by simp [hbs928])
  have hw0_928 : encTag = word64OfBytesLE bs928 0 := by
    rw [← hw0_enc, ← hbs928_def]
    exact (word64OfBytesLE_append_left bsEnc (bsUc ++ bsDec) 0 (by omega)).symm
  rw [hw0_928, ← hbs928_def]
  exact VDec.IR.IRReaches.conseq (by sep_cancel)
    (ct1Sampled_blk128_ok deps contracts ab hab _ _ _ outPtr s bsEnc bsUc bsDec Henc Huc Hdec
      hout_bnd hbsEnc hbsUc hbsDec hrec_enc hrec_uc hrec_dec
      (ct1_blk128_unchanged_post deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal s
        msg physAvail slotsAvail))

private theorem ct1Sampled_blk127_unchanged (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (encTag : BitVec 64) (bsEnc bsUc bsDec : List (BitVec 8))
    (Henc Huc Hdec : SepProp) (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hbsEnc : bsEnc.length = 400) (hbsUc : bsUc.length = 128) (hbsDec : bsDec.length = 400)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec : RelocFn 400 bsDec Hdec (fun d => PolyDecoderOwn m.Block d .full s.receiving_ek)) :
    ct1SampledUnchangedGoal deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
      s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail 127 := by
  ir_sep_apply (ct1_join_split928 selfPtr bsEnc bsUc bsDec hbsEnc hbsUc hbsDec)
  generalize hbs928_def : bsEnc ++ (bsUc ++ bsDec) = bs928
  have hbs928 : bs928.length = 928 := by rw [← hbs928_def]; simp [hbsEnc, hbsUc, hbsDec]
  ct1_unchanged_steps ab, hab, selfPtr, bs928, (by simp [hbs928])
  have hw0_928 : encTag = word64OfBytesLE bs928 0 := by
    rw [← hw0_enc, ← hbs928_def]
    exact (word64OfBytesLE_append_left bsEnc (bsUc ++ bsDec) 0 (by omega)).symm
  rw [hw0_928, ← hbs928_def]
  exact VDec.IR.IRReaches.conseq (by sep_cancel)
    (ct1Sampled_blk128_ok deps contracts ab hab _ _ _ outPtr s bsEnc bsUc bsDec Henc Huc Hdec
      hout_bnd hbsEnc hbsUc hbsDec hrec_enc hrec_uc hrec_dec
      (ct1_blk128_unchanged_post deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal s
        msg physAvail slotsAvail))

/-- `blk 30 → 31..40 → tailCall 4`: write `epochOutOfRange` to `outPtr`, drop `s.uc` (5 ByteVecs),
`s.sending_ct1` (`sym 5`), and `s.receiving_ek` (`tailCall 4`). -/
private theorem ct1Sampled_err_drop_ok (ab : AllocaId → BitVec 64) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64) (s : Ct1St F)
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (.error (.err (.epochOutOfRange msg.epoch))) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 30
      [.i64 selfPtr, .i64 outPtr, .i64 msg.epoch]
      (ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full (.ct1Sampled s) ∗
        MessageOwn msgPtr dqMsg msg ∗
        ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
        ptsToUninit (ab 0) 4064) := by
  let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
    .error (.err (.epochOutOfRange msg.epoch))
  ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
  dsimp only [StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn, PolyDecoderOwn]
  ir_pure_left _; ir_pure_left _
  ir_exists decPad; ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x190#64) s.uc.auth.rootKey)
  ir_exists rkCap; ir_exists rkPtr; ir_pure_left ⟨_, hrk_le, hrk_cap, hrk_nn, _⟩
  simp only [BitVec.add_assoc]
  ir_enter
  ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
  ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
  ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  ir_steps
  have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
  have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
  rw [h4]
  let coreFrame : SepProp :=
    ptsToU64 outPtr .full 18446744073709551615#64 ∗ ptsToU8 (outPtr + 8#64) .full 4#8 ∗
    ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 16#64) .full msg.epoch ∗
    ptsTo (outPtr + 24#64) .full pad8 ∗ ptsTo (outPtr + 32#64) .full tail928 ∗
    PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
    SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
    ptsToU64 (selfPtr + 0x390#64) .full (BitVec.ofNat 64 s.receiving_ek.ptsNeeded) ∗
    ptsToU8 (selfPtr + 0x398#64) .full (if s.receiving_ek.isComplete then 1#8 else 0#8) ∗
    ptsTo (selfPtr + 0x399#64) .full decPad ∗
    MessageOwn msgPtr dqMsg msg ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064
  have hblk40 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 40
      [.i64 selfPtr]
      (coreFrame ∗ ptsToUninit (selfPtr + 0x190#64) 128 ∗ m.Heap physAvail slotsAvail) := by
    dsimp only [coreFrame]
    ir_sep_apply herr_pack
    ir_alloca_reclaim (selfPtr + 0x390#64) 16 [8, 1, 7]
    ir_enter
    refine VDec.IR.wpOps.conseq (by sep_perm : _ ⊢
      PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physAvail slotsAvail ∗ _) ?_
    refine wpOps_call5_polyEncoderTag64 deps contracts ab _ _ _ _ selfPtr s.sending_ct1
      physAvail slotsAvail _ (by rfl) (by omega) fun physMid hpmid => ?_
    ir_steps
    ir_call (abiCallSpec 1 0
      (dropGlueSpec m.Heap (selfPtr + 0x210#64) 0x180
        (SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts)
        physMid slotsAvail deps.dropSortedSet16SN))
    rotate_left 1
    · exact ⟨selfPtr + 0x210#64, s.receiving_ek.pts, physMid, slotsAvail, hdec_pts16, rfl⟩
    · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 0x180) (by omega)⟩
    intro rv; dsimp only [VDec.Lift.abiCallPost, dropGlueSpec]
    cases rv with
    | nil =>
      change ((∃ₛ physAfter, ⌜physMid ≤ physAfter⌝ ∗ ptsToUninit (selfPtr + 0x210#64) 0x180 ∗
        m.Heap physAfter slotsAvail) ∗ _) ⊢ _
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜physMid ≤ physAfter⌝ ∗ _)
        (pure_sepConj_elim_left fun hpa => ?_)
      refine Entails.trans ?_ (sepExists_intro _ physAfter)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine Entails.trans ?_ (pure_sepConj_intro_left
        ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hpmid hpa), Nat.sub_le _ _⟩ Entails.rfl)
      have hself_reclaim :
          (ptsToUninit selfPtr 400 ∗ ptsToUninit (selfPtr + 0x190#64) 128 ∗
            ptsToUninit (selfPtr + 0x210#64) 0x180 ∗ ptsToUninit (selfPtr + 0x390#64) 16) ⊢
            ptsToUninit selfPtr 928 := by
        have h0 := ptsToUninit_add (addr := selfPtr) (m := 400) (n := 128) (by decide)
        have h1 := ptsToUninit_add (addr := selfPtr + 0x210#64) (m := 384) (n := 16) (by decide)
        have h2 := ptsToUninit_add (addr := selfPtr) (m := 528) (n := 400) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
        exact Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit selfPtr 400 ∗ ptsToUninit (selfPtr + 0x190#64) 128) ∗
            (ptsToUninit (selfPtr + 0x210#64) 384 ∗ ptsToUninit (selfPtr + 0x390#64) 16))
          (Entails.trans (AtomSep.sepConj_mono (Entails.of_eq h0.symm) (Entails.of_eq h1.symm))
            (Entails.of_eq h2.symm))
      sep_rw [hself_reclaim]; sep_cancel
    | cons _ _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
  have hblk38 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 38
      [.i64 selfPtr]
      (coreFrame ∗ ptsToUninit (selfPtr + 0x190#64) 96 ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1f0#64) .full s.uc.ct1 ∗
        ptsToU64 (selfPtr + 0x208#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (selfPtr + 0x1f0#64), s.uc.ct1,
      hblk40, (selfPtr + 0x190#64), 128, [96, 8, 8, 8, 8]
  have hblk36 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 36
      [.i64 selfPtr]
      (coreFrame ∗ ptsToUninit (selfPtr + 0x190#64) 72 ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1d8#64) .full s.uc.es ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1f0#64) .full s.uc.ct1 ∗
        ptsToU64 (selfPtr + 0x208#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (selfPtr + 0x1d8#64), s.uc.es,
      hblk38, (selfPtr + 0x190#64), 96, [72, 8, 8, 8]
  have hblk34 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 34
      [.i64 selfPtr]
      (coreFrame ∗ ptsToUninit (selfPtr + 0x190#64) 48 ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1c0#64) .full s.uc.hdr ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1d8#64) .full s.uc.es ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1f0#64) .full s.uc.ct1 ∗
        ptsToU64 (selfPtr + 0x208#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (selfPtr + 0x1c0#64), s.uc.hdr,
      hblk36, (selfPtr + 0x190#64), 72, [48, 8, 8, 8]
  have hblk32 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 32
      [.i64 selfPtr]
      (coreFrame ∗ ptsToUninit (selfPtr + 0x190#64) 24 ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1a8#64) .full s.uc.auth.macKey ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1c0#64) .full s.uc.hdr ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1d8#64) .full s.uc.es ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1f0#64) .full s.uc.ct1 ∗
        ptsToU64 (selfPtr + 0x208#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (selfPtr + 0x1a8#64), s.uc.auth.macKey,
      hblk34, (selfPtr + 0x190#64), 48, [24, 8, 8, 8]
  dsimp only [coreFrame] at hblk32
  ir_opt_free_vec m, deps, physAvail, slotsAvail, rkCap, rkPtr, hrk_cap, hrk_le,
    hblk32, (selfPtr + 0x190#64), 24, [8, 8, 8]

/-! ## 3. `blk 129` (`decoded = none`: `ack = false` → `blk 138`, `ack = true` → `blk 130`) -/

private abbrev ct1Blk129Pre (ab : AllocaId → BitVec 64) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (bsEnc bsUc bsDec' : List (BitVec 8)) (Henc Huc Hdec' : SepProp)
    (msg : Message spqrPolyApi) (physMid slotsMid : Nat) : SepProp :=
  ptsToUninit outPtr 960 ∗ ptsTo selfPtr .full bsEnc ∗ Henc ∗
    ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗ ptsToUninit (selfPtr + 0x210#64) 400 ∗
    ptsToUninit (ab 0) 2672 ∗ ptsTo (ab 0 + 2672#64) .full bsDec' ∗ Hdec' ∗
    ptsToUninit (ab 0 + 3072#64) 992 ∗ MessageOwn msgPtr dqMsg msg ∗
    m.Heap physMid slotsMid ∗ LogFilterOff pl dqLog logVal

private theorem ct1Sampled_blk129_ack_false (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (h16 : (ab 0).toNat % 16 = 0)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (dec' : PolyDecoder) (encTag : BitVec 64)
    (bsEnc bsUc bsDec' : List (BitVec 8)) (Henc Huc Hdec' : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (_hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec' : bsDec'.length = 400)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag) (henc_tag : encTag = 0#64 ∨ encTag = 1#64)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec' : RelocFn 400 bsDec' Hdec' (fun d => PolyDecoderOwn m.Block d .full dec'))
    (hpmid : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid) :
    let resSt : States spqrPolyApi (spqrAuthApi F) :=
      .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' }
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (.ok { key := none, state := resSt }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 129
      [.i64 0#64, .i64 selfPtr, .i64 (selfPtr + 0x108#64), .i64 encTag, .i64 outPtr, .i64 msgPtr]
      (ct1Blk129Pre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal
        bsEnc bsUc bsDec' Henc Huc Hdec' msg physMid slotsMid) := by
  intro resSt
  dsimp only [ct1Blk129Pre]
  ir_enter
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  ir_enter
  ir_alloca_split (ab 0) [8, 8, 16, 32, 32, 32, 32, 32, 16, 32, 32, 16, 32, 32, 32, 16,
    8, 8, 8, 8, 64, 376, 8, 16, 16, 8, 392, 480, 400, 480]
  ir_alloca_split (ab 0 + 3072#64) [64, 16, 16, 16, 8, 376, 448, 16, 8, 24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_memcpy_uninit bsDec', (by simp [hdec']), (hab_ab_bnd hab 1792 400 (by omega)),
    (hab_ab_bnd hab 2672 400 (by omega))
  let bs528 := bsEnc ++ bsUc
  have hbs528 : bs528.length = 528 := by simp [bs528, henc, huc]
  ir_sep_apply (join_ptsTo_pair selfPtr .full bsEnc bsUc 400 henc (by omega))
  ir_sep_apply (ptsTo_split_at (ab 0 + 2672#64) .full bsDec' 8 (by omega) (by omega))
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.ofInt_ofNat]
  rw [or8_of_mod16 h16]
  ir_memcpy_uninit (List.drop 8 bsDec'), (by simp [hdec']), (hab_ab_bnd hab 920 392 (by omega)),
    (hab_ab_bnd hab 2680 392 (by omega))
  ir_steps
  let bs928 := bs528 ++ bsDec'
  have hbs928 : bs928.length = 928 := by simp [bs928, hbs528, hdec']
  have hjoin416 :
      (ptsTo (ab 0 + 896#64) .full (leBytes128 (word128OfBytesLE (List.drop 512 (bsEnc ++ bsUc)) 0)) ∗
        ptsToU64 (ab 0 + 912#64) .full (word64OfBytesLE (List.take 8 bsDec') 0) ∗
        ptsTo (ab 0 + BitVec.ofInt 64 920) .full (List.drop 8 bsDec')) ⊢
      ptsTo (ab 0 + 896#64) .full (List.drop 512 bs928) := by
    dsimp only [ptsToU64]
    rw [show List.drop 512 (bsEnc ++ bsUc) = List.drop 512 bs528 from rfl,
        leBytes128_word128_0 _ (by simp [hbs528]), leBytes64_word64_0 _ (by simp [hdec'])]
    have hcat : List.drop 512 bs528 ++ (List.take 8 bsDec' ++ List.drop 8 bsDec') = List.drop 512 bs928 := by
      rw [List.take_append_drop]
      exact (List.drop_append_of_le_length (by omega : 512 ≤ bs528.length)).symm
    rw [← hcat, ptsTo_append (by simp [hbs528, hdec']), ptsTo_append (by simp [hdec'])]
    have ha1 : BitVec.ofNat 64 (List.drop 512 bs528).length = 16#64 := by simp [hbs528]
    have ha2 : BitVec.ofNat 64 (List.take 8 bsDec').length = 8#64 := by simp [hdec']
    have h920 : (BitVec.ofInt 64 920 : BitVec 64) = 920#64 := rfl
    rw [ha1, ha2, h920]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_sep_apply hjoin416
  ir_sep_apply (ptsTo_split_at (ab 0 + 896#64) .full (List.drop 512 bs928) 376
    (by simp [hbs928]) (by simp [hbs928]))
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, List.drop_drop]
  ir_sep_apply (ptsTo_split_at (ab 0 + 1272#64) .full (List.drop 888 bs928) 32
    (by simp [hbs928]) (by simp [hbs928]))
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, List.drop_drop]
  ir_enter
  ir_memcpy_uninit (List.take 376 (List.drop 512 bs928)), (by simp [hbs928]),
    (hab_ab_bnd hab 3192 376 (by omega)), (hab_ab_bnd hab 896 376 (by omega))
  ir_steps
  have hv26_zero :
      encTag - BitVec.zeroExtend 64
        (if Arm64.ConditionHolds .EQ (subPState encTag 0#64) = true then 0#32 else 0#32 + 1#32) = 0#64 := by
    rcases henc_tag with rfl | rfl <;> decide
  rw [hv26_zero]
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  ir_enter; ir_steps
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  ir_enter
  ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  ir_memcpy_uninit (List.take 376 (List.drop 512 bs928)), (by simp [hbs928]),
    (hab_ab_bnd hab 496 376 (by omega)), (hab_ab_bnd hab 3192 376 (by omega))
  ir_steps
  ir_sep_apply (ptsTo_split_at (ab 0 + 160#64) .full (List.take 32 (List.drop 360 (bsEnc ++ bsUc))) 16
    (by simp [henc, huc]) (by simp [henc, huc]))
  simp only [BitVec.add_assoc]
  ir_enter; ir_steps_all
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_alloca_reclaim selfPtr 928 [528, 400]
  ir_alloca_reclaim (ab 0) 400 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 16, 16, 16, 32, 16, 16, 16, 16, 16]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [376, 32, 8, 480, 400, 480, 8, 392, 64, 16, 16, 16, 8, 376, 448, 16, 8, 24]
  have hjoin448 := join_32_16_16 (ab 0 + 448#64)
    (word128OfBytesLE (leBytes128 (word128OfBytesLE bs928 888)) 0)
    (word128OfBytesLE (leBytes128 (word128OfBytesLE bs928 904)) 0)
  simp only [BitVec.add_assoc] at hjoin448
  ir_sep_apply hjoin448
  conv => arg 6; simp +zetaDelta (discharger := omega) only [
    AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word64OfBytesLE_leBytes64,
    VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or,
    word64_take_drop, word64_take0, word64_drop_k,
    word128_take_drop_k, word128_take_k, word128_drop_k, Nat.add_zero, Nat.reduceAdd]
  conv => arg 7; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE (bsEnc ++ bsUc) 464) (word64OfBytesLE (bsEnc ++ bsUc) 80)
      (word64OfBytesLE (bsEnc ++ bsUc) 456) (word64OfBytesLE (bsEnc ++ bsUc) 16)
      (word64OfBytesLE bs928 920)
      (b448 := leBytes128 (word128OfBytesLE bs928 888) ++ leBytes128 (word128OfBytesLE bs928 904))
      (b496 := List.take 376 (List.drop 512 bs928))
      (b880 := leBytes128 (word128OfBytesLE (bsEnc ++ bsUc) 488))
      (.ct1Sampled s) (.ok { key := none, state := resSt }) (Henc ∗ Huc ∗ Hdec')
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physMid slotsMid hout_bnd hb432 (by simp) (by simp [hbs928]) (by simp)
      hpmid hsmid ?_)
  · sep_cancel
  · have hw0_928 : encTag = word64OfBytesLE bs928 0 := by
      rw [← hw0_enc]; dsimp only [bs928, bs528]
      rw [word64OfBytesLE_append_left (bsEnc ++ bsUc) bsDec' 0 (by simp [henc, huc]),
          word64OfBytesLE_append_left bsEnc bsUc 0 (by omega)]
    have hpack := pack_ct1Sampled_statesOwn m.Block outPtr
      { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' }
      bsEnc bsUc bsDec' Henc Huc Hdec' (by omega) henc huc hdec' hrec_enc hrec_uc hrec_dec'
    have h928eq : bsEnc ++ (bsUc ++ bsDec') = bs928 := by simp [bs928, bs528, List.append_assoc]
    rw [h928eq] at hpack
    have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs928 480) b432
      (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
    dsimp only [resSt, StatesRecvResultOwn]
    rw [hw0_928]
    simp (discharger := omega) only [
      show bsEnc ++ bsUc = bs528 from rfl,
      ← word64OfBytesLE_append_left bs528 bsDec', ← word128OfBytesLE_append_left bs528 bsDec',
      show bs528 ++ bsDec' = bs928 from rfl]
    have h928 := epilogueStateBytes_eq_928 bs928 hbs928
    simp only [epilogueSliceBytes, Nat.reduceAdd] at h928
    rw [h928]
    sep_rw [hpack, hopt]; sep_cancel

private theorem pack_ct1Ack_epilogue (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F))
    (dec' : PolyDecoder) (bsUc bsDec' b432 b448 b520 : List (BitVec 8)) (Huc Hdec' : SepProp)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (huc : bsUc.length = 128) (hdec' : bsDec'.length = 400)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32) (hb520 : b520.length = 352)
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn block d .full uc))
    (hrec_dec' : RelocFn 400 bsDec' Hdec' (fun d => PolyDecoderOwn block d .full dec')) :
    let bs528' := bsUc ++ bsDec'
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs528' 496) (BitVec.zeroExtend 64 11#32)
        (word64OfBytesLE bs528' 464) (word64OfBytesLE bs528' 472)
        (word64OfBytesLE bs528' 456) (word64OfBytesLE bs528' 448) w480 bs528' b448
        (leBytes128 (word128OfBytesLE bs528' 504) ++
          (leBytes64 (word64OfBytesLE bs528' 520) ++ b520))
        (leBytes128 (word128OfBytesLE bs528' 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs528' 472) ++ b432)) ∗ (Huc ∗ Hdec')) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ct1Acknowledged { uc := uc, receiving_ek := dec' } }) := by
  intro bs528'
  have hbs528' : bs528'.length = 528 := by simp [bs528', huc, hdec']
  have hpref := epilogueStateBytes_take536_off 11#64 w480 bs528' b448 b520 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs528'.length ≤ 528)] at hpref
  refine pack_epilogue_result_none block outPtr 11#64 528
    (.ct1Acknowledged { uc := uc, receiving_ek := dec' }) _ bs528' b432 (Huc ∗ Hdec')
    (word64OfBytesLE bs528' 472) hout_bnd
    (epilogueStateBytes_length hb448 (by simp [hb520]) (by simp))
    (by omega) hbs528' hb432
    (by simpa only [BitVec.reduceZeroExtend, Nat.zero_add] using hpref) fun tail htail => ?_
  dsimp only [StatesOwn, bs528']
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
  rw [h536, ptsTo_append (by omega)]
  have h128 : BitVec.ofNat 64 bsUc.length = 0x80#64 := by rw [huc]
  rw [h128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hr1 := hrec_uc (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 128) (by omega))
  have hr2 := hrec_dec' (outPtr + 0x88#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x88) (n2 := 400) (by omega))
  sep_rw [hr1, hr2]; sep_cancel

private theorem ct1Sampled_blk129_ack_true (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (dec' : PolyDecoder) (encTag : BitVec 64)
    (bsEnc bsUc bsDec' : List (BitVec 8)) (Henc Huc Hdec' : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (_henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec' : bsDec'.length = 400)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec' : RelocFn 400 bsDec' Hdec' (fun d => PolyDecoderOwn m.Block d .full dec'))
    (hpmid : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid) :
    let resSt : States spqrPolyApi (spqrAuthApi F) :=
      .ct1Acknowledged { uc := s.uc, receiving_ek := dec' }
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (.ok { key := none, state := resSt }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 129
      [.i64 1#64, .i64 selfPtr, .i64 (selfPtr + 0x108#64), .i64 encTag, .i64 outPtr, .i64 msgPtr]
      (ct1Blk129Pre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal
        bsEnc bsUc bsDec' Henc Huc Hdec' msg physMid slotsMid) := by
  intro resSt
  dsimp only [ct1Blk129Pre]
  ir_enter
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  ir_enter
  ir_alloca_split (ab 0) [8, 8, 16, 32, 32, 32, 32, 32, 16, 32, 32, 16, 32, 32, 32, 16,
    8, 8, 16, 64, 16, 8, 352, 8, 16, 16, 8, 392, 1360]
  ir_alloca_split (ab 0 + 3072#64) [64, 16, 16, 16, 8, 376, 208, 16, 272]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_apply (hrec_enc selfPtr (by omega))
  ir_steps
  refine VDec.IR.wpOps.conseq (by sep_cancel; exact Entails.rfl : _ ⊢
    PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid slotsMid ∗ _) ?_
  refine wpOps_call5_polyEncoderTag64 deps contracts ab _ _ _ _ selfPtr s.sending_ct1
    physMid slotsMid _ (by rfl) (by omega) fun physMid2 hpmid2 => ?_
  ir_steps_all
  ir_materialize_uninit (ab 0 + 920#64) b920 hb920
  let b896_all := leBytes128 (word128OfBytesLE bsDec' 376) ++
    (leBytes64 (word64OfBytesLE bsDec' 392) ++ b920)
  have hb896_all : b896_all.length = 416 := by simp [b896_all, hb920]
  have hjoin896 := join_16_8_rem (ab 0 + 896#64)
    (word128OfBytesLE bsDec' 376) (word64OfBytesLE bsDec' 392) b920 hb920
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin896
  dsimp only [ptsToU64]
  conv => arg 7; simp only [BitVec.ofNat_eq_ofNat]
  ir_sep_apply hjoin896
  ir_sep_apply (ptsTo_split_at (ab 0 + 896#64) .full b896_all 376 (by omega) (by omega))
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  ir_enter
  ir_memcpy_uninit (List.take 376 b896_all), (by simp [hb896_all]),
    (hab_ab_bnd hab 3192 376 (by omega)), (hab_ab_bnd hab 896 376 (by omega))
  ir_steps
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  ir_enter; ir_steps
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
  ir_enter
  ir_alloca_reclaim (ab 0 + 896#64) 376 [376]
  ir_alloca_split (ab 0 + 896#64) [16, 8, 352]
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  ir_steps
  refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_enter; ir_steps_all
  ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_materialize_uninit (ab 0 + 448#64) b448 hb448
  ir_materialize_uninit (ab 0 + 480#64) b480 hb480
  ir_materialize_uninit (ab 0 + 520#64) b520 hb520
  conv => arg 7; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.ofNat_eq_ofNat]
  ir_sep_apply (join_b496_528 (ab 0) (word128OfBytesLE b896_all 0) (word64OfBytesLE b896_all 16) b520 hb520)
  ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480)
  ir_alloca_reclaim selfPtr 928 [400, 128, 400]
  ir_alloca_reclaim (ab 0) 208 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  ir_alloca_reclaim (ab 0 + 208#64) 192 [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  ir_alloca_reclaim (ab 0) 400 [208, 192]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [16, 8, 352, 40, 1360, 400, 64, 16, 16, 16, 8, 376, 208, 16, 272]
  conv => arg 6; simp +zetaDelta (discharger := omega) only [
    AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word64OfBytesLE_leBytes64,
    VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or,
    word64_take_drop, word64_take0, word64_drop_k,
    word128_take_drop_k, word128_take_k, word128_drop_k, Nat.add_zero, Nat.reduceAdd]
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE bsDec' 328) (word64OfBytesLE bsUc 72)
      (word64OfBytesLE bsDec' 320) (word64OfBytesLE bsUc 8) (word64OfBytesLE b480 0)
      (b496 := leBytes128 (word128OfBytesLE b896_all 0) ++
        (leBytes64 (word64OfBytesLE b896_all 16) ++ b520))
      (b880 := leBytes128 (word128OfBytesLE bsDec' 352))
      (.ct1Sampled s) (.ok { key := none, state := resSt }) (Huc ∗ Hdec')
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physMid2 slotsMid hout_bnd hb432 hb448 (by simp [hb520]) (by simp)
      (Nat.le_trans hpmid hpmid2) hsmid ?_)
  · dsimp only [ptsToU64]; simp only [BitVec.ofNat_eq_ofNat]
    sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]; sep_cancel
  · have hb896_0 : word128OfBytesLE b896_all 0 = word128OfBytesLE bsDec' 376 :=
      word128_16_8_rem_0 _ _ _
    have hb896_16 : word64OfBytesLE b896_all 16 = word64OfBytesLE bsDec' 392 :=
      word64_16_8_rem_16 _ _ _
    have hpack := pack_ct1Ack_epilogue m.Block outPtr (word64OfBytesLE b480 0) s.uc dec'
      bsUc bsDec' b432 b448 b520 Huc Hdec' hout_bnd huc hdec' hb432 hb448 hb520 hrec_uc hrec_dec'
    dsimp only at hpack
    simp only [epilogueSliceBytes, Nat.zero_add] at hpack
    simp (discharger := omega) only [
      word64OfBytesLE_append_left bsUc bsDec', word128OfBytesLE_append_left bsUc bsDec',
      word64OfBytesLE_append_right bsUc bsDec', word128OfBytesLE_append_right bsUc bsDec',
      huc, Nat.reduceSub] at hpack
    rw [← hb896_0, ← hb896_16] at hpack
    exact hpack

/-! ## 4. `blk 120` (`decoded = some ek`: `135 → 166`, `136..163`, `122..163`) -/

private abbrev ct1PostRekFrame (ab : AllocaId → BitVec 64) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64) (s : Ct1St F)
    (dec' : PolyDecoder) (decPad : List (BitVec 8))
    (msg : Message spqrPolyApi) (physMid1 slotsMid : Nat)
    (slot1776 slot3776 : SepProp) : SepProp :=
  ptsToUninit outPtr 960 ∗ PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
    ptsToUninit (selfPtr + 0x190#64) 528 ∗ ptsToUninit (ab 0) 1776 ∗
    slot1776 ∗ ptsToUninit (ab 0 + 1904#64) 768 ∗
    SortedSetSliceOwn m.Block (ab 0 + 2672#64) .full dec'.pts ∗
    ptsToU64 (ab 0 + 3056#64) .full (BitVec.ofNat 64 dec'.ptsNeeded) ∗
    ptsToU8 (ab 0 + 3064#64) .full (if dec'.isComplete then 1#8 else 0#8) ∗
    ptsTo (ab 0 + 3065#64) .full decPad ∗ ptsToUninit (ab 0 + 3072#64) 544 ∗
    ptsToUninit (ab 0 + 3616#64) 128 ∗ ptsToUninit (ab 0 + 3744#64) 8 ∗
    ptsToUninit (ab 0 + 3752#64) 24 ∗ slot3776 ∗
    MessageOwn msgPtr dqMsg msg ∗ m.Heap physMid1 slotsMid ∗ LogFilterOff pl dqLog logVal

private theorem ct1Sampled_blk135_err (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (dec' : PolyDecoder) (err : CryptoVerification.LibsignalSpqrV1.Error)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid1 slotsMid : Nat)
    (ew0 ew1 ew2 : BitVec 64) (Rerr : SepProp) (errTail96 decPad : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hdec_pts16 : dec'.pts.length = 16) (herr_tail96 : errTail96.length = 96)
    (hdec_pad7 : decPad.length = 7)
    (hpmid1 : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid1)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid)
    (herr_rec : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full ew0 ∗ ptsToU64 (p + 8#64) .full ew1 ∗
        ptsToU64 (p + 16#64) .full ew2 ∗ Rerr) ⊢
        LibsignalBinary.Proofs.Spqr.Defs.SpqrErrorOwn p .full err)
    (hres_eq : States.recv K (.ct1Sampled s) msg = .error (.err err)) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 135
      [.i64 selfPtr, .i64 outPtr, .i64 ew1, .i64 ew2, .i64 ew0]
      (ct1PostRekFrame (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s dec'
        decPad msg physMid1 slotsMid
        (ptsToU64 (ab 0 + 1776#64) .full vecNoneNicheWord ∗
          ptsToU64 (ab 0 + 1784#64) .full ew0 ∗ ptsToU64 (ab 0 + 1792#64) .full ew1 ∗
          ptsToU64 (ab 0 + 1800#64) .full ew2 ∗ Rerr ∗ ptsTo (ab 0 + 1808#64) .full errTail96)
        (ptsToUninit (ab 0 + 3776#64) 288)) := by
  dsimp only [ct1PostRekFrame]
  ir_enter
  refine VDec.IR.wpOps.conseq (by sep_cancel; exact Entails.rfl : _ ⊢
    PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid1 slotsMid ∗ _) ?_
  refine wpOps_call5_polyEncoderTag64 deps contracts ab _ _ _ _ selfPtr s.sending_ct1
    physMid1 slotsMid _ (by rfl) (by omega) fun physMid2 hpmid2 => ?_
  ir_steps
  ir_drop_sorted16 m, deps, (ab 0 + 2672#64), dec'.pts, physMid2, slotsMid,
    hdec_pts16, (hab_ab_bnd hab 2672 0x180 (by omega)), physMid3, hpmid3
  ir_alloca_split outPtr [8, 8, 8, 8, 928]
  ir_steps
  ir_materialize_uninit (outPtr + 32#64) outTail928 houtTail928
  ir_alloca_reclaim selfPtr 928 [400, 528]
  ir_alloca_reclaim (ab 0) 4064 [1776, 8, 8, 8, 8, 96, 768, 384, 8, 1, 7, 544, 128, 8, 24, 288]
  ir_enter
  have hres_pack :
      (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU64 (outPtr + 8#64) .full ew0 ∗
        ptsToU64 (outPtr + 16#64) .full ew1 ∗ ptsToU64 (outPtr + 24#64) .full ew2 ∗ Rerr ∗
        ptsTo (outPtr + 32#64) .full outTail928) ⊢
      StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) := by
    dsimp only [StatesRecvResultOwn]
    refine Entails.trans ?_ (sepExists_intro _ outTail928)
    refine pure_sepConj_intro_left ⟨hout_bnd, houtTail928⟩ ?_
    have hrec := herr_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
    simp only [BitVec.add_assoc] at hrec; sep_rw [hrec]; sep_cancel
  rw [hres_eq]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physMid3))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsMid))
  refine Entails.trans ?_ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨by omega, hsmid⟩ Entails.rfl))
  sep_rw [hres_pack]; sep_cancel

private theorem pack_ekReceivedCt1Sampled_epilogue
    (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (enc : PolyEncoder) (uc' : UcCt1Ek F)
    (bsEnc bsUc' b432 b448 b520 : List (BitVec 8)) (Henc Huc' : SepProp)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hbsEnc : bsEnc.length = 400) (hbsUc' : bsUc'.length = 128)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32) (hb520 : b520.length = 352)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own block d .full enc))
    (hrec_uc' : RelocFn 128 bsUc' Huc' (fun d => UnchunkedCt1SentEkReceivedOwn block d .full uc')) :
    let bs528'' := bsEnc ++ bsUc'
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs528'' 496) (BitVec.zeroExtend 64 10#32)
        (word64OfBytesLE bs528'' 464) (word64OfBytesLE bs528'' 472)
        (word64OfBytesLE bs528'' 456) (word64OfBytesLE bs528'' 448)
        w480 bs528'' b448
        (leBytes128 (word128OfBytesLE bs528'' 504) ++
          (leBytes64 (word64OfBytesLE bs528'' 520) ++ b520))
        (leBytes128 (word128OfBytesLE bs528'' 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs528'' 472) ++ b432)) ∗ (Henc ∗ Huc')) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := enc } }) := by
  intro bs528''
  have hbs528'' : bs528''.length = 528 := by simp [bs528'', hbsEnc, hbsUc']
  have hpref := epilogueStateBytes_take536_off 10#64 w480 bs528'' b448 b520 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs528''.length ≤ 528)] at hpref
  refine pack_epilogue_result_none block outPtr 10#64 528
    (.ekReceivedCt1Sampled { uc := uc', sending_ct1 := enc }) _ bs528'' b432
    (Henc ∗ Huc') (word64OfBytesLE bs528'' 472) hout_bnd
    (epilogueStateBytes_length hb448 (by simp [hb520]) (by simp))
    (by omega) hbs528'' hb432
    (by simpa only [BitVec.reduceZeroExtend, Nat.zero_add] using hpref) fun tail htail => ?_
  dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, bs528'']
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
  rw [h536, ptsTo_append (by omega)]
  have h400 : BitVec.ofNat 64 bsEnc.length = 0x190#64 := by rw [hbsEnc]
  rw [h400]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x210) (by omega))
      Entails.rfl)))
  have hr1 := Entails.trans
    (hrec_enc (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 400) (by omega)))
    (polyEncoderTag64Own_entails_polyEncoderOwn block (outPtr + 8#64) .full enc)
  have hr2 := hrec_uc' (outPtr + 0x198#64)
    (add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 128) (by omega))
  sep_rw [hr1, hr2]; sep_cancel

private theorem ct1Sampled_blk136_ack_false (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (uc' : UcCt1Ek F) (dec' : PolyDecoder) (encTag : BitVec 64)
    (bsUc' decPad : List (BitVec 8)) (Huc' : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid1 slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hbsUc' : bsUc'.length = 128) (hdec_pts16 : dec'.pts.length = 16) (hdec_pad7 : decPad.length = 7)
    (hpmid1 : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid1)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid)
    (hrec_uc' : RelocFn 128 bsUc' Huc' (fun d => UnchunkedCt1SentEkReceivedOwn m.Block d .full uc'))
    (henc_tag_eq : (match s.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) = encTag)
    (hres_eq : States.recv K (.ct1Sampled s) msg =
      .ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 } }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 136
      [.v128 (word128OfBytesLE bsUc' 16), .v128 (word128OfBytesLE bsUc' 0),
       .i64 selfPtr, .i64 encTag, .i64 outPtr, .i64 msgPtr]
      (ct1PostRekFrame (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s dec'
        decPad msg physMid1 slotsMid
        (ptsTo (ab 0 + 1776#64) .full bsUc')
        (ptsTo (ab 0 + 3776#64) .full bsUc' ∗ ptsToUninit (ab 0 + 3904#64) 160 ∗ Huc')) := by
  dsimp only [ct1PostRekFrame]
  ir_sep_apply (open_polyEncoderTag64Own m.Block s.sending_ct1 selfPtr)
  ir_exists bsEnc; ir_exists Henc; ir_exists encTag'
  ir_pure_left ⟨hbsEnc, hw0_enc', htag_eq', _, hrec_enc⟩
  have henc_eq : encTag' = encTag := htag_eq'.trans henc_tag_eq
  ir_enter
  ir_alloca_split (ab 0) [8, 8, 16, 32, 32, 32, 16, 16, 32, 16, 32, 32, 16, 32, 32, 32, 16,
    16, 16, 64, 16, 8, 352, 8, 16, 16, 8, 392, 464]
  ir_alloca_split (ab 0 + 3072#64) [64, 16, 16, 16, 8, 376, 48]
  ir_alloca_split (ab 0 + 3904#64) [112, 16, 8, 24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps; ir_enter
  ir_drop_sorted16 m, deps, (ab 0 + 2672#64), dec'.pts, physMid1, slotsMid,
    hdec_pts16, (hab_ab_bnd hab 2672 0x180 (by omega)), physMid2, hpmid2
  ir_steps
  ir_materialize_uninit (ab 0 + 920#64) b920 hb920
  let b896_all := leBytes128 (word128OfBytesLE (List.take 16 (List.drop 104 bsUc')) 0) ++
    (leBytes64 (word64OfBytesLE (List.drop 120 bsUc') 0) ++ b920)
  have hb896_all : b896_all.length = 416 := by simp [b896_all, hb920]
  have hjoin896 := join_16_8_rem (ab 0 + 896#64)
    (word128OfBytesLE (List.take 16 (List.drop 104 bsUc')) 0)
    (word64OfBytesLE (List.drop 120 bsUc') 0) b920 hb920
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin896
  dsimp only [ptsToU64]
  ir_sep_apply hjoin896
  ir_sep_apply (ptsTo_split_at (ab 0 + 896#64) .full b896_all 376 (by omega) (by omega))
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  ir_sep_apply (ptsTo_split_at (ab 0 + 1272#64) .full (List.drop 376 b896_all) 32
    (by simp [hb896_all]) (by simp [hb896_all]))
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, List.drop_drop]
  ir_enter
  ir_memcpy_uninit (List.take 376 b896_all), (by simp [hb896_all]),
    (hab_ab_bnd hab 3192 376 (by omega)), (hab_ab_bnd hab 896 376 (by omega))
  ir_steps
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  ir_enter; ir_steps
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
  ir_enter
  ir_alloca_reclaim (ab 0 + 896#64) 376 [376]
  ir_alloca_split (ab 0 + 896#64) [16, 8, 352]
  ir_alloca_reclaim (ab 0 + 3776#64) 128 [128]
  ir_alloca_split (ab 0 + 3776#64) [16, 112]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_sep_apply (ptsTo_split_at (ab 0 + 160#64) .full (List.take 32 (List.drop 352 bsEnc)) 16
    (by simp [hbsEnc]) (by simp [hbsEnc]))
  simp only [BitVec.add_assoc]
  ir_enter; ir_steps_all
  ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_materialize_uninit (ab 0 + 448#64) b448 hb448
  ir_materialize_uninit (ab 0 + 480#64) b480 hb480
  ir_materialize_uninit (ab 0 + 520#64) b520 hb520
  conv => arg 7; simp only [BitVec.ofNat_eq_ofNat, AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_apply (join_b496_528 (ab 0) (word128OfBytesLE b896_all 0) (word64OfBytesLE b896_all 16) b520 hb520)
  ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480)
  ir_alloca_reclaim selfPtr 928 [400, 528]
  ir_alloca_reclaim (ab 0) 208 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  ir_alloca_reclaim (ab 0 + 208#64) 192 [32, 16, 16, 16, 32, 16, 16, 16, 16, 16]
  ir_alloca_reclaim (ab 0) 400 [208, 192]
  ir_alloca_reclaim (ab 0 + 896#64) 1776 [16, 8, 352, 32, 8, 464, 128, 768]
  ir_alloca_reclaim (ab 0 + 2672#64) 896 [384, 8, 1, 7, 64, 16, 16, 16, 8, 376]
  ir_alloca_reclaim (ab 0 + 3568#64) 496 [48, 128, 8, 24, 16, 112, 112, 16, 8, 24]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 896, 496]
  conv => arg 6; simp +zetaDelta (discharger := omega) only [
    AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word64OfBytesLE_leBytes64,
    VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or,
    word64_take_drop, word64_take0, word64_drop_k,
    word128_take_drop_k, word128_take_k, word128_drop_k, Nat.add_zero, Nat.reduceAdd]
  rw [hres_eq]
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE bsUc' 56) (word64OfBytesLE bsEnc 72)
      (word64OfBytesLE bsUc' 48) (word64OfBytesLE bsEnc 8) (word64OfBytesLE b480 0)
      (b496 := leBytes128 (word128OfBytesLE b896_all 0) ++
        (leBytes64 (word64OfBytesLE b896_all 16) ++ b520))
      (b880 := leBytes128 (word128OfBytesLE bsUc' 80))
      (.ct1Sampled s) (.ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 } })
      (Henc ∗ Huc') (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physMid2 slotsMid hout_bnd hb432 hb448 (by simp [hb520]) (by simp)
      (by omega) hsmid ?_)
  · dsimp only [ptsToU64]; simp only [BitVec.ofNat_eq_ofNat]
    sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]; sep_cancel
  · have hb896_0 : word128OfBytesLE b896_all 0 = word128OfBytesLE bsUc' 104 :=
      (word128_16_8_rem_0 _ _ _).trans (word128_take_drop_k bsUc' 104 16 0 (by omega))
    have hb896_16 : word64OfBytesLE b896_all 16 = word64OfBytesLE bsUc' 120 :=
      (word64_16_8_rem_16 _ _ _).trans (word64_drop_k bsUc' 120 0)
    have hpack := pack_ekReceivedCt1Sampled_epilogue m.Block outPtr (word64OfBytesLE b480 0)
      s.sending_ct1 uc' bsEnc bsUc' b432 b448 b520 Henc Huc' hout_bnd hbsEnc hbsUc'
      hb432 hb448 hb520 hrec_enc hrec_uc'
    dsimp only at hpack
    simp only [epilogueSliceBytes, Nat.zero_add] at hpack
    simp (discharger := omega) only [
      word64OfBytesLE_append_left bsEnc bsUc', word128OfBytesLE_append_left bsEnc bsUc',
      word64OfBytesLE_append_right bsEnc bsUc', word128OfBytesLE_append_right bsEnc bsUc',
      hbsEnc, Nat.reduceSub] at hpack
    rw [hw0_enc', henc_eq, ← hb896_0, ← hb896_16] at hpack
    exact hpack

private theorem pack_ct2Sampled_epilogue
    (block : BitVec 64 → Nat → SepProp)
    (outPtr u64_158 w34 w0_142 w400 w480 : BitVec 64)
    (uc2 : UcCt2 F) (enc2 : PolyEncoder)
    (bsEnc2 bsUc2 bs456 b432 b448 b496 b880 : List (BitVec 8)) (Henc2 Huc2 : SepProp)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hbsEnc2 : bsEnc2.length = 400) (hbsUc2 : bsUc2.length = 56)
    (hbs456_def : bsEnc2 ++ bsUc2 = bs456)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (hb496 : b496.length = 376) (hb880 : b880.length = 16)
    (hrec_enc2 : RelocFn 400 bsEnc2 Henc2 (fun d => PolyEncoderOwn block d .full enc2))
    (hrec_uc2 : RelocFn 56 bsUc2 Huc2 (fun d => UnchunkedCt2SentOwn block d .full uc2)) :
    (ptsTo outPtr .full
      (epilogueSliceBytes u64_158 (BitVec.zeroExtend 64 12#32)
        w34 w0_142 w400 (word64OfBytesLE bs456 448) w480
        bs456 b448 b496 b880 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++ (leBytes64 w0_142 ++ b432)) ∗ (Henc2 ∗ Huc2)) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }) := by
  have hbs456 : bs456.length = 456 := by rw [← hbs456_def]; simp [hbsEnc2, hbsUc2]
  have hpref := epilogueStateBytes_take464_off 12#64 u64_158 w34 w0_142 w400 w480
    bs456 b448 b496 b880 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs456.length ≤ 456)] at hpref
  refine pack_epilogue_result_none block outPtr 12#64 456
    (.ct2Sampled { uc := uc2, sending_ct2 := enc2 }) _ bs456 b432 (Henc2 ∗ Huc2)
    w0_142 hout_bnd (epilogueStateBytes_length hb448 hb496 hb880)
    (by omega) hbs456 hb432
    (by simpa only [BitVec.reduceZeroExtend, Nat.zero_add] using hpref) fun tail htail => ?_
  dsimp only [StatesOwn, ChunkedCt2SampledOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
  rw [h464, ← hbs456_def, ptsTo_append (by omega)]
  have h400 : BitVec.ofNat 64 bsEnc2.length = 0x190#64 := by rw [hbsEnc2]
  rw [h400]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x1c8) (by omega))
      Entails.rfl)))
  have hr1 := hrec_enc2 (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 400) (by omega))
  have hr2 := hrec_uc2 (outPtr + 0x198#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 56) (by omega))
  sep_rw [hr1, hr2]; sep_cancel

private theorem ct1Sampled_blk123_ct2_tail (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr macPtr ct2Ptr w34 : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (uc2 : UcCt2 F) (enc2 : PolyEncoder) (dec' : PolyDecoder)
    (msg : Message spqrPolyApi) (ct2 mac bsEnc2 bsUc2 bs456 : List (BitVec 8))
    (Henc2 Huc2 : SepProp) (physAvail slotsAvail physMid3 slotsMid3 macCap ct2Cap : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hbsEnc2 : bsEnc2.length = 400) (hbsUc2 : bsUc2.length = 56)
    (hbs456_def : bsEnc2 ++ bsUc2 = bs456) (hdec_pts16 : dec'.pts.length = 16)
    (hmac_le : mac.length ≤ macCap) (hmac_cap : macCap < 2 ^ 63) (hmac_nz : macCap ≠ 0)
    (hmac_nn : macPtr ≠ 0#64)
    (hct2_len128 : ct2.length = 128) (hct2_le : ct2.length ≤ ct2Cap) (hct2_cap : ct2Cap < 2 ^ 63)
    (hct2_nn : ct2Ptr ≠ 0#64)
    (hpa_base : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid3)
    (hsa_base : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid3)
    (hrec_enc2 : RelocFn 400 bsEnc2 Henc2 (fun d => PolyEncoderOwn m.Block d .full enc2))
    (hrec_uc2 : RelocFn 56 bsUc2 Huc2 (fun d => UnchunkedCt2SentOwn m.Block d .full uc2))
    (hres_eq : States.recv K (.ct1Sampled s) msg =
      .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 123
      [.i64 macPtr, .i64 (BitVec.ofNat 64 macCap), .i64 (BitVec.ofNat 64 ct2Cap),
       .i64 selfPtr, .i64 (word64OfBytesLE bs456 120), .i64 ct2Ptr,
       .i64 (word64OfBytesLE bs456 0), .i64 (word64OfBytesLE bs456 48),
       .i64 (word64OfBytesLE bs456 96), .i64 outPtr,
       .i64 (word64OfBytesLE bs456 24), .i64 msgPtr, .i64 w34]
      (ptsToUninit outPtr 960 ∗ PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
        ptsToUninit (selfPtr + 0x190#64) 528 ∗
        ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE bs456 16) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE bs456 160)) ∗
        ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE bs456 144)) ∗
        ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE bs456 128)) ∗
        ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE bs456 104)) ∗
        ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE bs456 80)) ∗
        ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE bs456 56)) ∗
        ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE bs456 32)) ∗
        ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE bs456 416)) ∗
        ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE bs456 384)) ∗
        ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE bs456 352)) ∗
        ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE bs456 368)) ∗
        ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE bs456 400)) ∗
        ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE bs456 320)) ∗
        ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE bs456 336)) ∗
        ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE bs456 176)) ∗
        ptsTo (ab 0 + 256#64) .full (leBytes128 (word128OfBytesLE bs456 288)) ∗
        ptsTo (ab 0 + 272#64) .full (leBytes128 (word128OfBytesLE bs456 304)) ∗
        ptsTo (ab 0 + 288#64) .full (leBytes128 (word128OfBytesLE bs456 256)) ∗
        ptsTo (ab 0 + 304#64) .full (leBytes128 (word128OfBytesLE bs456 272)) ∗
        ptsTo (ab 0 + 320#64) .full (leBytes128 (word128OfBytesLE bs456 240)) ∗
        ptsTo (ab 0 + 336#64) .full (leBytes128 (word128OfBytesLE bs456 224)) ∗
        ptsTo (ab 0 + 352#64) .full (leBytes128 (word128OfBytesLE bs456 208)) ∗
        ptsTo (ab 0 + 368#64) .full (leBytes128 (word128OfBytesLE bs456 192)) ∗
        ptsTo (ab 0 + 384#64) .full (leBytes128 (word128OfBytesLE bs456 432)) ∗
        ptsToUninit (ab 0 + 400#64) 8 ∗
        ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs456 72) ∗
        ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs456 448) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs456 8) ∗
        ptsToUninit (ab 0 + 432#64) 2240 ∗
        SortedSetSliceOwn m.Block (ab 0 + 2672#64) .full dec'.pts ∗
        ptsToUninit (ab 0 + 3056#64) 1008 ∗
        ptsTo macPtr .full mac ∗ ByteVecTail m.Block macCap macPtr mac.length ∗
        ptsTo ct2Ptr .full ct2 ∗ ByteVecTail m.Block ct2Cap ct2Ptr ct2.length ∗
        Henc2 ∗ Huc2 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physMid3 slotsMid3 ∗ LogFilterOff pl dqLog logVal) := by
  ir_sep_apply (byteVecTail_reclaim m hmac_nz hmac_le hmac_cap)
  ir_enter
  ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block macPtr macCap physMid3 slotsMid3 deps.deallocSN))
  rotate_left 1
  · exact ⟨macPtr, macCap, physMid3, slotsMid3, rfl⟩
  ir_steps; ir_enter
  ir_branch_bv hct20
  · exfalso; have := cap_eq_zero_of_bv hct2_cap (beq_iff_eq.mp hct20); omega
  · have hct2_nz : ct2Cap ≠ 0 := by omega
    ir_sep_apply (byteVecTail_reclaim m hct2_nz hct2_le hct2_cap)
    ir_enter
    ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct2Ptr ct2Cap physMid3 slotsMid3 deps.deallocSN))
    rotate_left 1
    · exact ⟨ct2Ptr, ct2Cap, physMid3, slotsMid3, rfl⟩
    ir_steps; ir_enter
    refine VDec.IR.wpOps.conseq (by sep_cancel; exact Entails.rfl : _ ⊢
      PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid3 slotsMid3 ∗ _) ?_
    refine wpOps_call5_polyEncoderTag64 deps contracts ab _ _ _ _ selfPtr s.sending_ct1
      physMid3 slotsMid3 _ (by rfl) (by omega) fun pCur2 hpCur2 => ?_
    ir_steps; ir_enter
    ir_drop_sorted16 m, deps, (ab 0 + 2672#64), dec'.pts, pCur2, slotsMid3,
      hdec_pts16, (hab_ab_bnd hab 2672 0x180 (by omega)), pCur3, hpCur3
    ir_steps
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16, 376, 32, 8, 1360]
    ir_alloca_split (ab 0 + 3056#64) [96, 16, 16, 8, 376, 496]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_materialize_uninit (ab 0 + 896#64) b896 hb896
    ir_materialize_uninit (ab 0 + 1272#64) b1272 hb1272
    ir_materialize_uninit (ab 0 + 1304#64) b1304 hb1304
    ir_enter
    ir_memcpy_uninit b896, (by simp [hb896]), (hab_ab_bnd hab 3192 376 (by omega)),
      (hab_ab_bnd hab 896 376 (by omega))
    ir_steps
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    ir_materialize_uninit (ab 0) b0_142 hb0_142
    ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0) b0_142 hb0_142)
    ir_enter; ir_steps
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
    ir_enter; ir_steps
    refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
    ir_enter; ir_steps
    ir_enter; ir_steps; ir_undef u64_158
    ir_materialize_uninit (ab 0 + 400#64) b400 hb400
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 496#64) b496 hb496
    ir_materialize_uninit (ab 0 + 880#64) b880 hb880
    ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400)
    ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480)
    ir_alloca_reclaim selfPtr 928 [400, 528]
    ir_alloca_reclaim (ab 0) 208 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    ir_alloca_reclaim (ab 0 + 208#64) 192 [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    ir_alloca_reclaim (ab 0) 400 [208, 192]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [376, 32, 8, 1360, 384, 96, 16, 16, 8, 376, 496]
    conv => arg 6; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
      VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
    rw [hres_eq]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_finish_ok deps contracts ab hab
        (word64OfBytesLE b400 0) (word64OfBytesLE bs456 72)
        (word64OfBytesLE bs456 448) (word64OfBytesLE bs456 8) (word64OfBytesLE b480 0)
        (.ct1Sampled s) (.ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } })
        (Henc2 ∗ Huc2) (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail pCur3 slotsMid3 hout_bnd hb432 hb448 hb496 hb880
        (by omega) hsa_base ?_)
    · dsimp only [ptsToU64]; simp only [BitVec.ofNat_eq_ofNat]
      sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]; sep_cancel
    · simpa only [epilogueSliceBytes, Nat.zero_add] using
        pack_ct2Sampled_epilogue m.Block outPtr u64_158 w34
          (word64OfBytesLE b0_142 0) (word64OfBytesLE b400 0) (word64OfBytesLE b480 0)
          uc2 enc2 bsEnc2 bsUc2 bs456 b432 b448 b496 b880 Henc2 Huc2
          hout_bnd hbsEnc2 hbsUc2 hbs456_def hb432 hb448 hb496 hb880 hrec_enc2 hrec_uc2

private theorem ct1Sampled_blk122_ack_true (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (uc' : UcCt1Ek F) (dec' : PolyDecoder) (w34 : BitVec 64)
    (bsUc' decPad : List (BitVec 8)) (msg : Message spqrPolyApi)
    (physAvail slotsAvail physMid1 slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hbsUc' : bsUc'.length = 128) (hdec_pts16 : dec'.pts.length = 16) (hdec_pad7 : decPad.length = 7)
    (hct1_eq : uc'.ct1 = s.uc.ct1)
    (hphys_need : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hslots_need : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hpmid1 : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded) ≤ physMid1)
    (hsmid : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded) ≤ slotsMid)
    (hres_def : !(States.recv K (.ct1Sampled s) msg).isPanic)
    (hres_eq : States.recv K (.ct1Sampled s) msg =
      match uc'.send_ct2 K with
      | .error p => .error (.panic p)
      | .ok (uc2, ct2, mac) =>
        match CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
        | .error p => .error (.panic p)
        | .ok enc2 => .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 122
      [.i64 selfPtr, .i64 outPtr, .i64 msgPtr, .i64 w34]
      (ct1PostRekFrame (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s dec'
        decPad msg physMid1 slotsMid
        (ptsTo (ab 0 + 1776#64) .full bsUc')
        (UnchunkedCt1SentEkReceivedOwn m.Block (ab 0 + 3776#64) .full uc' ∗
          ptsToUninit (ab 0 + 3904#64) 160)) := by
  dsimp only [ct1PostRekFrame]
  rw [hres_eq] at hres_def
  cases hsend2 : uc'.send_ct2 K with
  | error p =>
    rw [hsend2] at hres_def
    simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
  | ok res2 =>
    rcases res2 with ⟨uc2, ct2, mac⟩
    rw [hsend2] at hres_eq hres_def; dsimp only at hres_eq hres_def
    cases henc2 : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
    | error p =>
      rw [henc2] at hres_def
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
    | ok enc2 =>
      rw [henc2] at hres_eq; dsimp only at hres_eq
      have ⟨_, hct2_len128, hmac_len32⟩ := send_ct2_lengths hsend2
      have hpn2_le : contracts.sendCt2PN uc'.ct1.length ≤ physMid1 := by
        rw [hct1_eq]; dsimp only [statesRecvPhysNeed] at hphys_need; omega
      have hsln2_le : contracts.sendCt2SlN ≤ slotsMid := by
        dsimp only [statesRecvSlotsNeed] at hslots_need; omega
      ir_enter
      ir_alloca_split (ab 0 + 3904#64) [8, 104, 48]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_call (abiCallSpec 2 0 (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block (ab 0 + 3912#64) (ab 0 + 3776#64)
        uc' (uc2, ct2, mac) (LogFilterOff pl dqLog logVal) physMid1 slotsMid
        (contracts.sendCt2PN uc'.ct1.length) contracts.sendCt2SlN contracts.sendCt2SN))
      rotate_left 1
      · exact ⟨ab 0 + 3912#64, ab 0 + 3776#64, uc', (uc2, ct2, mac), dqLog, logVal, physMid1, slotsMid, rfl⟩
      · exact ⟨rfl, rfl, hsend2,
          hab_ab_al8 hab 3912 (by decide) (by omega), hab_ab_bnd hab 3912 0x68 (by omega),
          hab_ab_al8 hab 3776 (by decide) (by omega), hab_ab_bnd hab 3776 0x80 (by omega), hpn2_le, hsln2_le⟩
      ir_exists physMid2; ir_exists slotsMid2; ir_pure_left ⟨hpmid2, hsmid2⟩
      dsimp only [SendCt2OutOwn]; ir_pure_left _
      ir_sep_apply (relocatable_unchunkedCt2SentOwn m.Block uc2 (ab 0 + 3912#64) (hab_ab_bnd hab 3912 56 (by omega)))
      ir_exists bsUc2; ir_exists Huc2; ir_pure_left ⟨hbsUc2, hrec_uc2⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 3912#64 + 0x38#64) ct2)
      ir_exists ct2Cap; ir_exists ct2Ptr; ir_pure_left ⟨hct2_bnd, hct2_le, hct2_cap, hct2_nn, _⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 3912#64 + 0x50#64) mac)
      ir_exists macCap; ir_exists macPtr; ir_pure_left ⟨hmac_bnd, hmac_le, hmac_cap, hmac_nn, _⟩
      ir_alloca_split (ab 0 + 1904#64) [272, 16, 16, 16, 8, 440]
      ir_sep_apply (ptsTo_split_at (ab 0 + 3912#64) .full bsUc2 48 (by omega) (by omega))
      simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
      have hpair3960 := join_ptsTo_pair (ab 0 + 3960#64) .full (List.drop 48 bsUc2)
        (leBytes64 (BitVec.ofNat 64 ct2Cap)) 8 (by simp [hbsUc2]) (by simp [hbsUc2])
      have hpair3976 := join_ptsTo_pair (ab 0 + 3976#64) .full (leBytes64 ct2Ptr)
        (leBytes64 (BitVec.ofNat 64 ct2.length)) 8 (by simp) (by simp)
      have hpair3992 := join_ptsTo_pair (ab 0 + 3992#64) .full (leBytes64 (BitVec.ofNat 64 macCap))
        (leBytes64 macPtr) 8 (by simp) (by simp)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair3960 hpair3976 hpair3992
      dsimp only [ptsToU64] at *
      ir_sep_apply hpair3960; ir_sep_apply hpair3976; ir_sep_apply hpair3992
      ir_alloca_reclaim (ab 0 + 1776#64) 400 [128, 272]
      ir_steps
      have hpn3_le : contracts.sendCt2EncPN ≤ physMid2 := by
        rw [hct1_eq] at hpmid2; dsimp only [statesRecvPhysNeed] at hphys_need; omega
      have hsln3_le : contracts.sendCt2EncSlN ≤ slotsMid2 := by
        dsimp only [statesRecvSlotsNeed] at hslots_need; omega
      ir_call (abiCallSpec 5 1 (sendCt2EncoderSpec m.Heap m.Block (ab 0 + 1776#64) ct2Ptr macPtr .full .full
        ct2 mac enc2 physMid2 slotsMid2 contracts.sendCt2EncPN contracts.sendCt2EncSlN contracts.sendCt2EncSN))
        with _rvEnc2
      rotate_left 1
      · exact ⟨ab 0 + 1776#64, ct2Ptr, macPtr, .full, .full, ct2, mac, enc2, physMid2, slotsMid2,
          hct2_len128, hmac_len32, rfl⟩
      · exact ⟨rfl,
          by rw [word64OfBytesLE_append_left _ _ 0 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _,
          by rw [word64OfBytesLE_append_right _ _ 8 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _,
          by rw [word64OfBytesLE_append_right _ _ 8 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _,
          AtomSep.Pure.word64OfBytesLE_leBytes64 _, henc2,
          hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 0x190 (by omega),
          by omega, by omega, hpn3_le, hsln3_le⟩
      ir_exists physMid3; ir_exists slotsMid3; ir_pure_left ⟨hpmid3, hsmid3⟩
      ir_sep_apply (relocatable_polyEncoderOwn m.Block enc2 (ab 0 + 1776#64) (hab_ab_bnd hab 1776 400 (by omega)))
      ir_exists bsEnc2; ir_exists Henc2; ir_pure_left ⟨hbsEnc2, hrec_enc2⟩
      have hj56 := join_56_blk122 (ab 0 + 2176#64) bsUc2 (leBytes64 (BitVec.ofNat 64 ct2Cap)) hbsUc2
      simp only [BitVec.add_assoc] at hj56
      conv => arg 5; simp only [BitVec.ofNat_eq_ofNat]
      ir_sep_apply hj56
      ir_sep_apply (join_ptsTo_pair (ab 0 + 1776#64) .full bsEnc2 bsUc2 400 hbsEnc2 (by omega))
      generalize hbs456_def : bsEnc2 ++ bsUc2 = bs456
      have hbs456 : bs456.length = 456 := by rw [← hbs456_def]; simp [hbsEnc2, hbsUc2]
      ir_alloca_split (ab 0) [208, 192, 32, 1344]
      ir_alloca_split (ab 0) [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
      ir_alloca_split (ab 0 + 208#64) [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
      ir_alloca_split (ab 0 + 400#64) [8, 8, 8, 8]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      have hmacCap_w : word64OfBytesLE (leBytes64 (BitVec.ofNat 64 macCap) ++ leBytes64 macPtr) 0 =
          BitVec.ofNat 64 macCap := by
        rw [word64OfBytesLE_append_left _ _ 0 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
      have hmacPtr_w : word64OfBytesLE (leBytes64 (BitVec.ofNat 64 macCap) ++ leBytes64 macPtr) 8 =
          macPtr := by
        rw [word64OfBytesLE_append_right _ _ 8 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
      have hct2Cap_w : word64OfBytesLE (List.drop 48 bsUc2 ++ leBytes64 (BitVec.ofNat 64 ct2Cap)) 8 =
          BitVec.ofNat 64 ct2Cap := by
        have hlen8 : (List.drop 48 bsUc2).length = 8 := by simp [hbsUc2]
        rw [word64OfBytesLE_append_right _ _ 8 (by omega), hlen8]
        exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
      have hct2Ptr_w : word64OfBytesLE (leBytes64 ct2Ptr ++ leBytes64 (BitVec.ofNat 64 ct2.length)) 0 =
          ct2Ptr := by
        rw [word64OfBytesLE_append_left _ _ 0 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
      rw [hmacCap_w, hmacPtr_w, hct2Cap_w, hct2Ptr_w]
      ir_branch_bv hmac0
      · exfalso; have := cap_eq_zero_of_bv hmac_cap (beq_iff_eq.mp hmac0); omega
      · have hmac_nz : macCap ≠ 0 := by omega
        ir_alloca_reclaim (ab 0 + 432#64) 2240 [1344, 456, 440]
        ir_alloca_reclaim (ab 0 + 3056#64) 856 [8, 1, 7, 544, 128, 8, 24, 128, 8]
        ir_alloca_reclaim (ab 0 + 3912#64) 152 [48, 16, 16, 16, 8, 48]
        ir_alloca_reclaim (ab 0 + 3056#64) 1008 [856, 152]
        have hpa_base : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid3 := by
          rw [hct1_eq] at hpmid2; dsimp only [statesRecvPhysNeed]; omega
        have hsa_base : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid3 := by
          dsimp only [statesRecvSlotsNeed]; omega
        conv => arg 6; simp (discharger := omega) only [
          word64_take_drop, word64_take0, word64_drop_k, Nat.add_zero]
        conv => arg 7; simp (discharger := omega) only [
          AtomSep.Pure.word128OfBytesLE_leBytes128,
          word128_take_drop_k, word128_take_k, word128_drop_k,
          word64_take_drop, word64_take0, word64_drop_k, Nat.add_zero]
        exact VDec.IR.IRReaches.conseq (by dsimp only [ptsToU64]; sep_cancel)
          (ct1Sampled_blk123_ct2_tail deps contracts ab hab outPtr selfPtr msgPtr macPtr ct2Ptr w34
            dqMsg dqLog logVal s uc2 enc2 dec' msg ct2 mac bsEnc2 bsUc2 bs456 Henc2 Huc2
            physAvail slotsAvail physMid3 slotsMid3 macCap ct2Cap
            hout_bnd hself_bnd hbsEnc2 hbsUc2 hbs456_def hdec_pts16
            hmac_le hmac_cap hmac_nz hmac_nn hct2_len128 hct2_le hct2_cap hct2_nn
            hpa_base hsa_base hrec_enc2 hrec_uc2 hres_eq)

private theorem ct1Sampled_blk120_some_ok (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (dec' : PolyDecoder) (ek : List (BitVec 8)) (ack : Bool) (encTag : BitVec 64)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hphys_need : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hslots_need : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hpmid : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded) ≤ physMid)
    (hsmid : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded) ≤ slotsMid)
    (hres_def : !(States.recv K (.ct1Sampled s) msg).isPanic)
    (hres_eq :
      States.recv K (.ct1Sampled s) msg =
        match s.uc.recv_ek K msg.epoch ek with
        | .error e => .error e
        | .ok uc' =>
          if ack then
            match uc'.send_ct2 K with
            | .error p => .error (.panic p)
            | .ok (uc2, ct2, mac) =>
              match CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
              | .error p => .error (.panic p)
              | .ok enc2 => .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }
          else .ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 } })
    (henc_tag_eq : (match s.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) = encTag) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 120
      [.i64 msg.epoch, .i64 selfPtr, .i64 outPtr, .i64 (if ack then 1#64 else 0#64),
       .i64 encTag, .i64 msgPtr]
      (ptsToUninit outPtr 960 ∗ PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
        ptsToUninit (selfPtr + 0x190#64) 528 ∗ ptsToUninit (ab 0) 2672 ∗
        PolyDecoderOwn m.Block (ab 0 + 2672#64) .full dec' ∗ ptsToUninit (ab 0 + 3072#64) 544 ∗
        UnchunkedCt1SentOwn m.Block (ab 0 + 3616#64) .full s.uc ∗ ptsToUninit (ab 0 + 3744#64) 8 ∗
        SpqrByteVecOwn m.Block (ab 0 + 3752#64) .full ek ∗ ptsToUninit (ab 0 + 3776#64) 288 ∗
        MessageOwn msgPtr dqMsg msg ∗ m.Heap physMid slotsMid ∗ LogFilterOff pl dqLog logVal) := by
  have hrek_not_panic : !(s.uc.recv_ek K msg.epoch ek).isPanic := by
    cases h : s.uc.recv_ek K msg.epoch ek with
    | ok _ => rfl
    | error e => cases e with
      | err _ => rfl
      | panic _ =>
        rw [hres_eq, h] at hres_def
        simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
  dsimp only [PolyDecoderOwn]; ir_exists decPad; ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
  ir_enter
  ir_alloca_split (ab 0) [1776, 128, 768]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_call (abiCallSpec 4 0 (ct1SentRecvEkSpec F K m.Heap m.Block (ab 0 + 1776#64) (ab 0 + 3616#64)
    (ab 0 + 3752#64) s.uc msg.epoch ek physMid slotsMid contracts.ct1RecvEkSN))
  rotate_left 1
  · exact ⟨ab 0 + 1776#64, ab 0 + 3616#64, ab 0 + 3752#64, s.uc, msg.epoch, ek, physMid, slotsMid, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, hrek_not_panic,
      hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 128 (by omega),
      hab_ab_al8 hab 3616 (by decide) (by omega), hab_ab_bnd hab 3616 128 (by omega),
      hab_ab_al8 hab 3752 (by decide) (by omega), hab_ab_bnd hab 3752 24 (by omega)⟩
  ir_exists physMid1; ir_pure_left hpmid1
  cases hrek : s.uc.recv_ek K msg.epoch ek with
  | error e =>
    cases e with
    | panic p =>
      rw [hrek] at hrek_not_panic
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hrek_not_panic
    | err err =>
      rw [hrek] at hres_eq
      dsimp only [Ct1SentRecvEkResOwn]; ir_exists errTail96; ir_pure_left ⟨_, herr_tail96⟩
      ir_sep_apply (open_spqrErrorOwn (ab 0 + 1776#64 + 8#64) err)
      ir_exists ew0; ir_exists ew1; ir_exists ew2; ir_exists Rerr; ir_pure_left herr_rec
      simp only [BitVec.add_assoc]; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hpm : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid1 := by
        dsimp only [statesRecvPhysNeed]; omega
      have hsm : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid := by
        dsimp only [statesRecvSlotsNeed]; omega
      exact VDec.IR.IRReaches.conseq (by dsimp only [ct1PostRekFrame]; sep_cancel)
        (ct1Sampled_blk135_err deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s dec' err msg physAvail slotsAvail physMid1 slotsMid ew0 ew1 ew2 Rerr errTail96 decPad
          hout_bnd hself_bnd hdec_pts16 herr_tail96 hdec_pad7 hpm hsm herr_rec hres_eq)
  | ok uc' =>
    rw [hrek] at hres_eq; dsimp only at hres_eq
    dsimp only [Ct1SentRecvEkResOwn]
    ir_sep_apply (open_unchunkedCt1SentEkReceivedOwn m.Block uc' (ab 0 + 1776#64))
    ir_exists bsUc'; ir_exists Huc'; ir_pure_left ⟨hbsUc', hcapUc', hrec_uc'⟩
    ir_steps
    have hcapUc0 : (word64OfBytesLE (List.take 8 bsUc') 0).toNat < 2 ^ 63 := by
      have heq0 : word64OfBytesLE (List.take 8 bsUc') 0 = word64OfBytesLE bsUc' 0 :=
        word64_take0 bsUc' 8 0 (by omega)
      rwa [heq0]
    have hneq0 := addPState_eq_false_of_lt63 _ (k := 1#64) hcapUc0 (by decide) (by decide)
    refine ⟨fun h => absurd h (by rw [hneq0]; decide), fun _ => ?_⟩
    ir_enter
    ir_alloca_split (ab 0 + 3776#64) [8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 160]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    have hj121 := join_128_blk121 (ab 0 + 3776#64) bsUc' hbsUc'
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj121
    cases ack
    · simp only [Bool.false_eq_true, ↓reduceIte] at hres_eq ⊢
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      ir_sep_apply hj121
      have hpm : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid1 := by
        dsimp only [statesRecvPhysNeed]; omega
      have hsm : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid := by
        dsimp only [statesRecvSlotsNeed]; omega
      have h16 : word128OfBytesLE (List.take 16 (List.drop 16 bsUc')) 0 = word128OfBytesLE bsUc' 16 :=
        word128_take_drop_k bsUc' 16 16 0 (by omega)
      have h0 : word128OfBytesLE (List.take 16 bsUc') 0 = word128OfBytesLE bsUc' 0 :=
        word128_take_k bsUc' 16 0 (by omega)
      rw [h16, h0]
      exact VDec.IR.IRReaches.conseq (by dsimp only [ct1PostRekFrame]; sep_cancel)
        (ct1Sampled_blk136_ack_false deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s uc' dec' encTag bsUc' decPad Huc' msg physAvail slotsAvail physMid1 slotsMid
          hout_bnd hbsUc' hdec_pts16 hdec_pad7 hpm hsm hrec_uc' henc_tag_eq hres_eq)
    · simp only [↓reduceIte] at hres_eq ⊢
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply hj121
      ir_sep_apply (hrec_uc' (ab 0 + 3776#64) (hab_ab_bnd hab 3776 128 (by omega)))
      exact VDec.IR.IRReaches.conseq (by dsimp only [ct1PostRekFrame]; sep_cancel)
        (ct1Sampled_blk122_ack_true deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s uc' dec' _ bsUc' decPad msg physAvail slotsAvail physMid1 slotsMid
          hout_bnd hself_bnd hbsUc' hdec_pts16 hdec_pad7 (ct1Sent_recv_ek_ct1_eq hrek)
          hphys_need hslots_need (by omega) hsmid hres_def hres_eq)

/-! ## 5. `blk 119` (`.ek`/`.ekCt1Ack` chunk) & Top-Level `arm_ct1Sampled_ok` -/

private theorem ct1Sampled_blk119_chunk (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (h16 : (ab 0).toNat % 16 = 0)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (encTag : BitVec 64) (bsEnc bsUc bsDec : List (BitVec 8))
    (Henc Huc Hdec : SepProp) (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hwf : StatesWf (.ct1Sampled s))
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hnp : !(States.recv K (.ct1Sampled s) msg).isPanic)
    (hphys : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hbsEnc : bsEnc.length = 400) (hbsUc : bsUc.length = 128) (hbsDec : bsDec.length = 400)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag)
    (htag_match : encTag = (match s.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64))
    (henc_tag : encTag = 0#64 ∨ encTag = 1#64)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec : RelocFn 400 bsDec Hdec (fun d => PolyDecoderOwn m.Block d .full s.receiving_ek))
    (ack : Bool) (chunk : spqrPolyApi.Chunk) (p0 p1 : List (BitVec 8))
    (heq_ep : msg.epoch = s.uc.epoch)
    (hpay : msg.payload = if ack then .ekCt1Ack chunk else .ek chunk)
    (hp0 : p0.length = 1) (hp1 : p1.length = 4) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Sampled s)
      (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 119
      [.i64 selfPtr, .i64 msgPtr, .i64 (if ack then 1#64 else 0#64), .i64 msg.epoch,
       .i64 (selfPtr + 0x108#64), .i64 outPtr, .i64 encTag]
      (ptsToUninit outPtr 960 ∗ ptsTo selfPtr .full bsEnc ∗ Henc ∗
        ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗ ptsTo (selfPtr + 0x210#64) .full bsDec ∗ Hdec ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg (if ack then 3#8 else 2#8) ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
        ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064) := by
  have hrecv_unfold :
      States.recv K (.ct1Sampled s) msg =
        match spqrPolyApi.add_chunk s.receiving_ek chunk with
        | .error p => .error (.panic (.spqr p))
        | .ok dec' =>
          match spqrPolyApi.decoded_message dec' with
          | .error p => .error (.panic (.spqr p))
          | .ok none =>
            if ack then .ok { key := none, state := .ct1Acknowledged { uc := s.uc, receiving_ek := dec' } }
            else .ok { key := none, state := .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' } }
          | .ok (some ek) =>
            match s.uc.recv_ek K msg.epoch ek with
            | .error e => .error e
            | .ok uc' =>
              if ack then
                match uc'.send_ct2 K with
                | .error p => .error (.panic p)
                | .ok (uc2, ct2, mac) =>
                  match CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
                  | .error p => .error (.panic p)
                  | .ok enc2 => .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }
              else .ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 } } := by
    have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq_ep]; exact BitVec.lt_irrefl _
    have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq_ep]; exact BitVec.lt_irrefl _
    unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.recv_ek_chunk
    dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
    simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
    cases ack <;>
    · cases h1 : spqrPolyApi.add_chunk s.receiving_ek chunk with
      | error _ =>
        simp [h1, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
      | ok dec' =>
        cases h2 : spqrPolyApi.decoded_message dec' with
        | error _ =>
          simp [h1, h2, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
            CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
        | ok o => cases o with
          | none => simp [h1, h2, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
          | some ek =>
            cases h3 : s.uc.recv_ek K msg.epoch ek with
            | error _ => simp [h1, h2, h3, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
            | ok uc' =>
              first
              | (simp [h1, h2, h3, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]; done)
              | (cases h4 : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.send_ct2 K uc' with
                | error _ =>
                  simp [h1, h2, h3, h4, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
                    CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
                | ok v =>
                  rcases v with ⟨uc2, ct2, mac⟩
                  cases h5 : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac <;>
                    simp [h1, h2, h3, h4, h5, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
                      CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic])
  have hnp_u := hnp; rw [hrecv_unfold] at hnp_u
  cases hadd : spqrPolyApi.add_chunk s.receiving_ek chunk with
  | error p =>
    rw [hadd] at hnp_u
    simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_u
  | ok dec' =>
    rw [hadd] at hnp_u hrecv_unfold; dsimp only at hnp_u hrecv_unfold
    cases hdec_msg : spqrPolyApi.decoded_message dec' with
    | error p =>
      rw [hdec_msg] at hnp_u
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_u
    | ok optMsg =>
      rw [hdec_msg] at hnp_u hrecv_unfold
      ir_enter
      ir_alloca_split (ab 0) [2672, 400, 544, 16, 16, 16, 16, 16, 16, 16, 16, 8, 24, 288]
      ir_steps
      ir_memcpy_uninit bsDec, (by simp [hbsDec]), (hab_ab_bnd hab 2672 400 (by omega)),
        (add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 400) (by omega))
      ir_sep_apply (hrec_dec (ab 0 + 2672#64) (hab_ab_bnd hab 2672 400 (by omega)))
      ir_steps
      have hpn_add : deps.addChunkPhysNeed ≤ physAvail := by dsimp only [statesRecvPhysNeed] at hphys; omega
      have hsln_add : deps.addChunkSlotsNeed ≤ slotsAvail := by dsimp only [statesRecvSlotsNeed] at hslots; omega
      have hadd' : PolyDecoder.addChunk s.receiving_ek chunk = .ok dec' := by
        dsimp only [spqrPolyApi] at hadd
        cases h : PolyDecoder.addChunk s.receiving_ek chunk <;> simp [Except.mapError, h] at hadd
        exact congrArg Except.ok (Except.ok.inj hadd)
      have hdec_msg' : PolyDecoder.decodedMessage dec' = .ok optMsg := by
        dsimp only [spqrPolyApi] at hdec_msg
        cases h : PolyDecoder.decodedMessage dec' <;> simp [Except.mapError, h] at hdec_msg
        exact congrArg Except.ok hdec_msg
      ir_call (abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block (ab 0 + 2672#64) (msgPtr + 0x0a#64) dqMsg
        s.receiving_ek dec' chunk physAvail slotsAvail deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN))
      rotate_left 1
      · exact ⟨ab 0 + 2672#64, msgPtr + 0x0a#64, dqMsg, s.receiving_ek, dec', chunk, physAvail, slotsAvail, rfl⟩
      · exact ⟨rfl, rfl, hadd', hwf.1,
          hab_ab_al8 hab 2672 (by decide) (by omega), hab_ab_bnd hab 2672 0x190 (by omega),
          add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega), hpn_add, hsln_add⟩
      ir_exists physMid1; ir_exists slotsMid1; ir_pure_left ⟨hpmid1, hsmid1, hwf_dec', hpts_eq⟩
      ir_steps
      have hpn_dec : deps.decodedMsgPhysNeed dec'.ptsNeeded ≤ physMid1 := by
        rw [hpts_eq]; dsimp only [statesRecvPhysNeed] at hphys; omega
      have hsln_dec : deps.decodedMsgSlotsNeed dec'.ptsNeeded ≤ slotsMid1 := by
        rw [hpts_eq]; dsimp only [statesRecvSlotsNeed] at hslots; omega
      ir_call (abiCallSpecSret 1 0 (polyDecoderDecodedMsgCallSpec m.Heap m.Block (ab 0 + 2672#64) (ab 0 + 3752#64) .full
        dec' optMsg physMid1 slotsMid1 (deps.decodedMsgPhysNeed dec'.ptsNeeded)
        (deps.decodedMsgSlotsNeed dec'.ptsNeeded) deps.decodedMsgSN))
      rotate_left 1
      · exact ⟨ab 0 + 2672#64, ab 0 + 3752#64, .full, dec', optMsg, physMid1, slotsMid1, rfl⟩
      · exact ⟨rfl, rfl, hdec_msg', ⟨hwf_dec', hpts_eq ▸ hwf.2⟩,
          hab_ab_al8 hab 2672 (by decide) (by omega), hab_ab_bnd hab 2672 0x190 (by omega),
          hab_ab_al8 hab 3752 (by decide) (by omega), hab_ab_bnd hab 3752 24 (by omega), hpn_dec, hsln_dec⟩
      ir_exists physMid2; ir_exists slotsMid2; ir_pure_left ⟨hpmid2, hsmid2⟩
      ir_sep_apply (messageOwn_close_chunk msgPtr dqMsg msg (if ack then 3#8 else 2#8) chunk p0 p1
        hmsg_bnd hp0 hp1 (by cases ack
                             · exact .inr (.inl ⟨hpay, rfl⟩)
                             · exact .inr (.inr (.inl ⟨hpay, rfl⟩))))
      ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
      cases optMsg with
      | none =>
        dsimp only [SpqrOptByteVecOwn]; ir_exists optTail16; ir_pure_left ⟨_, hoptTail16⟩
        ir_steps
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        ir_sep_apply (relocatable_polyDecoderOwn m.Block dec' (ab 0 + 2672#64) (hab_ab_bnd hab 2672 400 (by omega)))
        ir_exists bsDec'; ir_exists Hdec'; ir_pure_left ⟨hbsDec', hrec_dec'⟩
        ir_alloca_reclaim (selfPtr + 0x210#64) 400 [400]
        ir_alloca_reclaim (ab 0 + 3072#64) 992 [544, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 16, 288]
        have hpm : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid2 := by
          rw [hpts_eq] at hpmid2; dsimp only [statesRecvPhysNeed]; omega
        have hsm : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid2 := by
          rw [hpts_eq] at hsmid2; dsimp only [statesRecvSlotsNeed]; omega
        cases ack with
        | false =>
          rw [hrecv_unfold]; dsimp only
          exact VDec.IR.IRReaches.conseq (by dsimp only [ct1Blk129Pre]; sep_perm)
            (ct1Sampled_blk129_ack_false deps contracts ab hab h16 outPtr selfPtr msgPtr dqMsg dqLog logVal
              s dec' encTag bsEnc bsUc bsDec' Henc Huc Hdec' msg physAvail slotsAvail physMid2 slotsMid2
              hout_bnd hself_bnd hbsEnc hbsUc hbsDec' hw0_enc henc_tag hrec_enc hrec_uc hrec_dec' hpm hsm)
        | true =>
          rw [hrecv_unfold]; dsimp only
          exact VDec.IR.IRReaches.conseq (by dsimp only [ct1Blk129Pre]; sep_perm)
            (ct1Sampled_blk129_ack_true deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
              s dec' encTag bsEnc bsUc bsDec' Henc Huc Hdec' msg physAvail slotsAvail physMid2 slotsMid2
              hout_bnd hself_bnd hbsEnc hbsUc hbsDec' hrec_enc hrec_uc hrec_dec' hpm hsm)
      | some ek =>
        dsimp only [SpqrOptByteVecOwn]
        ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 3752#64) ek)
        ir_exists ekCap; ir_exists ekPtr; ir_pure_left ⟨hek_bnd, hek_le, hek_cap, hek_nn, hek_cap63⟩
        ir_steps
        have hneq0 := addPState_eq_false_of_lt63 (BitVec.ofNat 64 ekCap) (k := 1#64)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hek_cap) (by decide) (by decide)
        refine ⟨fun h => absurd h (by rw [hneq0]; decide), fun _ => ?_⟩
        ir_sep_apply (spqrByteVecOwn_pack m.Block (ab 0 + 3752#64) ekPtr ekCap ek
          hek_bnd hek_le hek_cap hek_nn hek_cap63)
        have hj119 := join_128_blk119 (ab 0 + 3616#64) bsUc hbsUc
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj119
        ir_sep_apply hj119
        ir_sep_apply (hrec_uc (ab 0 + 3616#64) (hab_ab_bnd hab 3616 128 (by omega)))
        ir_sep_apply (hrec_enc selfPtr (by omega))
        ir_alloca_reclaim (selfPtr + 0x190#64) 528 [128, 400]
        have hpm : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded) ≤ physMid2 := by
          rw [hpts_eq] at hpmid2; omega
        have hsm : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded) ≤ slotsMid2 := by
          rw [hpts_eq] at hsmid2; omega
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (ct1Sampled_blk120_some_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s dec' ek ack encTag msg physAvail slotsAvail physMid2 slotsMid2
            hout_bnd hself_bnd hphys hslots hpm hsm hnp hrecv_unfold htag_match.symm)

end

/-- Arm 7 (`Ct1Sampled`): `States::recv` via VDec (`blk 28`). -/
theorem arm_ct1Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ct1Sampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec_mod16 deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab h16
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  dsimp only [StatesOwn]; ir_pure_left _
  ir_sep_apply (open_polyEncoderTag64Own m.Block s.sending_ct1 selfPtr)
  ir_exists bsEnc; ir_exists Henc; ir_exists encTag
  ir_pure_left ⟨hbsEnc, hw0_enc, htag_match, henc_tag, hrec_enc⟩
  ir_sep_apply (open_unchunkedCt1SentOwn m.Block s.uc (selfPtr + 0x190#64))
  ir_exists bsUc; ir_exists Huc; ir_pure_left ⟨hbsUc, _, hepoch_uc, hrec_uc⟩
  ir_sep_apply (relocatable_polyDecoderOwn m.Block s.receiving_ek (selfPtr + 0x210#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 400) (by omega)))
  ir_exists bsDec; ir_exists Hdec; ir_pure_left ⟨hbsDec, hrec_dec⟩
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  have hw0_load : word64OfBytesLE (List.take 8 bsEnc) 0 = encTag := by
    rw [← hw0_enc]; exact word64_take0 bsEnc 8 0 (by omega)
  have hidx7 :
      (if Arm64.ConditionHolds .HI (subPState encTag 1#64) = true then
        encTag - 2#64 else BitVec.zeroExtend 64 7#32) = 7#64 := by
    rcases henc_tag with rfl | rfl <;> decide
  ir_enter; ir_steps
  rw [hw0_load, hidx7]
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 7, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 7 (by omega)]
  ir_switch (231#64)
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]; ir_pure_left _
  ir_enter; ir_steps_all
  rw [hepoch_uc]
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    by_cases hek : (∃ c, msg.payload = .ek c) ∨ (∃ c, msg.payload = .ekCt1Ack c)
    · rcases hek with ⟨chunk, hpay⟩ | ⟨chunk, hpay⟩
      · rw [hpay]; dsimp only [MessagePayloadOwn]; ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
        ir_enter; ir_steps
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        ir_enter
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (ct1Sampled_blk119_chunk deps contracts ab hab h16 outPtr selfPtr msgPtr dqMsg dqLog logVal
            s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail hwf
            hout_bnd hself_bnd hmsg_bnd hnp hphys hslots hbsEnc hbsUc hbsDec
            hw0_enc htag_match henc_tag hrec_enc hrec_uc hrec_dec false chunk p0 p1 heq hpay hp0 hp1)
      · rw [hpay]; dsimp only [MessagePayloadOwn]; ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
        ir_enter; ir_steps
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        ir_enter
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        ir_enter
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (ct1Sampled_blk119_chunk deps contracts ab hab h16 outPtr selfPtr msgPtr dqMsg dqLog logVal
            s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail hwf
            hout_bnd hself_bnd hmsg_bnd hnp hphys hslots hbsEnc hbsUc hbsDec
            hw0_enc htag_match henc_tag hrec_enc hrec_uc hrec_dec true chunk p0 p1 heq hpay hp0 hp1)
    · have hne_ek : ∀ c, msg.payload ≠ .ek c := fun c h => hek (Or.inl ⟨c, h⟩)
      have hne_ekAck : ∀ c, msg.payload ≠ .ekCt1Ack c := fun c h => hek (Or.inr ⟨c, h⟩)
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg (fun t => t ≠ 2#8 ∧ t ≠ 3#8)
        (by cases h : msg.payload <;> simp_all))
      ir_exists mtag; ir_exists mrest; ir_pure_left ⟨⟨hmtag_ne2, hmtag_ne3⟩, hmtag_close⟩
      ir_enter; ir_steps
      have hne2 := subPState_u8_eq_false mtag 2#8 hmtag_ne2
      simp only [BitVec.reduceZeroExtend] at hne2
      refine ⟨fun h => absurd h (by rw [hne2]; decide), fun _ => ?_⟩
      ir_enter
      have hne3 := subPState_u8_ne_true mtag 3#8 hmtag_ne3
      simp only [BitVec.reduceZeroExtend] at hne3
      have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 mtag)) =
          BitVec.zeroExtend 32 mtag := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [htr, hne3]; decide)⟩
      ir_sep_apply hmtag_close
      have hr : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s } := by
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        cases h : msg.payload <;>
          simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
      rw [hr]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (ct1Sampled_blk127_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail hout_bnd hself_bnd
          hbsEnc hbsUc hbsDec hw0_enc hrec_enc hrec_uc hrec_dec)
  · by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
    · have hcmp_lt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 255#32 := by simp [hlt]
      rw [hcmp_lt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hr : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s } := by
        have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
        unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
        simp only [hgt_f, hlt_bv, ↓reduceIte]
      rw [hr]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (ct1Sampled_blk114_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail hout_bnd hself_bnd
          hbsEnc hbsUc hbsDec hw0_enc hrec_enc hrec_uc hrec_dec)
    · have hcmp_gt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 1#32 := by simp [hlt, heq]
      rw [hcmp_gt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_bv : msg.epoch > s.uc.epoch := by
        have hne_nat : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        simp [BitVec.lt_def]; omega
      have hr : States.recv K (.ct1Sampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
        unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
        simp only [hgt_bv, ↓reduceIte]
      rw [hr]
      have hself_repack :
          (ptsTo selfPtr .full bsEnc ∗ Henc ∗
            ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗
            ptsTo (selfPtr + 0x210#64) .full bsDec ∗ Hdec) ⊢
          StatesOwn m.Block selfPtr .full (.ct1Sampled s) := by
        dsimp only [StatesOwn]
        refine pure_sepConj_intro_left hself_bnd ?_
        have r1 := hrec_enc selfPtr (by omega)
        have r2 := hrec_uc (selfPtr + 0x190#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 0x190) (n2 := 128) (by omega))
        have r3 := hrec_dec (selfPtr + 0x210#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 400) (by omega))
        sep_rw [r1, r2, r3]; sep_perm
      ir_sep_apply hself_repack
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (ct1Sampled_err_drop_ok deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail hout_bnd hself_bnd)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmCt1Sampled
