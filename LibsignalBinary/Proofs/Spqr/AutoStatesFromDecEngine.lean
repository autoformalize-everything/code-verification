/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.IPM
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil

/-!
# Shared Decoder / Dual-Arm Engine for `States::from_pb` (`AutoStatesFromDecEngine`)

Companion to `AutoStatesFromEngine` providing `OptDecHeap` / `Ct1SentPBHeap` relocation,
`PolyDecoderFromPbOutOwn` error cleanup, and shared BitVec helpers for Arms `2`, `7`, and `9`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine

open Arm64
open AtomSep (SepProp Entails ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc ptsTo_append ptsToUninit_add)
open AtomSep.Pure (readSlice)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder PolynomialError V1State pbToProtoPolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPolyDecoderPBOwn PolynomialDecoderPBOwn
  UnchunkedCt1SentPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (polyErrTagByte)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (leBytes64_length ptsTo_leBytes64_pair
  add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (forget_u64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (NestedVecHeap ProtoPolyDecHeap
  unpack_protoPolyDecoderOwn repack_protoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (bupd_uninit_pts bupd_uninit_pair
  ByteVecHeap OptProtoAuthHeap unpack_byteVecOwn unpack_byteVecOwn24 repack_byteVecOwn
  unpack_optProtoAuth repack_optProtoAuth)

/-! ## 1. Pure BitVec & Error Cleanup Helpers -/

theorem lsr8_reconstruct_u64 (w : BitVec 64) :
    [w.truncate 8] ++ (leBytes64 (w >>> 8)).take 7 = leBytes64 w := by
  have h0 : w.truncate 8 = w.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hk : ∀ k : Nat, (w >>> 8).extractLsb' k 8 = w.extractLsb' (8 + k) 8 := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; congr 1; omega
  unfold leBytes64; simp only [List.take, h0, hk, Nat.reduceAdd, List.singleton_append]

theorem polyDecOut_err_to_uninit (ptr : BitVec 64) (err : PolynomialError) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsToU8 (ptr + 8#64) .full (polyErrTagByte err) ∗
      ptsToUninit (ptr + 9#64) 391) ⊢ |==> ptsToUninit ptr 0x190 := by
  iStart as [h0 [h1 h2]]
  iMod (bupd_uninit_pair ptr 8 1 9 (forget_u64 ptr vecNoneNicheWord)
    (bupd_uninit_pts (ptr + 8#64) [polyErrTagByte err] 1 rfl)) with [h0 h1] as h9
  iModIntro
  rw [ptsToUninit_add (addr := ptr) (m := 9) (n := 391) (by decide)]; iFrame!

/-! ## 2. Pointer-Independent `OptPolyDecoderPBOwn` Relocation (`OptDecHeap`) -/

@[expose] def OptDecHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w22 = vecNoneNicheWord⌝
  | some dpb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyDecHeap block (pbToProtoPolyDecoder dpb) cap0 (src32.take 25)

theorem unpack_optPolyDecPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialDecoder) :
    OptPolyDecoderPBOwn block ptr .full opt ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src32 : List (BitVec 8),
        ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ src32.length = 32⌝ ∗
        ptsToU64 ptr .full w22 ∗ ptsTo (ptr + 8#64) .full src32 ∗
        OptDecHeap block opt w22 src32 := by
  cases opt with
  | none =>
    dsimp only [OptPolyDecoderPBOwn, OptDecHeap]
    iStart as ⟨%tail, %hp, h0, ht⟩
    iExists vecNoneNicheWord; iExists tail
    iSplitL []; · iPureIntro; exact hp
    iSplitL [h0]; · iExact h0
    iSplitL [ht]; · iExact ht
    iPureIntro; rfl
  | some dpb =>
    dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, OptDecHeap]
    iStart as h
    iDestruct (unpack_protoPolyDecoderOwn block ptr (pbToProtoPolyDecoder dpb)) with [h] as
      ⟨%cap0, %mid25, %pad7, %hp, hc0, hmid, hpad, hheap⟩
    rcases hp with ⟨hbnd, hc0_63, hmid_len, hpad_len⟩
    have hm : ptsTo (ptr + 8#64) .full (mid25 ++ pad7) =
        (ptsTo (ptr + 8#64) .full mid25 ∗ ptsTo (ptr + 0x21#64) .full pad7) := by
      rw [ptsTo_append (by simp [hmid_len, hpad_len]), hmid_len,
        show (ptr + 8#64) + BitVec.ofNat 64 25 = ptr + 0x21#64 by rw [BitVec.add_assoc]; rfl]
    iExists (BitVec.ofNat 64 cap0); iExists (mid25 ++ pad7)
    iSplitL []; · iPureIntro; exact ⟨hbnd, by simp [hmid_len, hpad_len]⟩
    iSplitL [hc0]; · iExact hc0
    iSplitL [hmid hpad]; · rw [hm]; iFrame!
    iExists cap0
    rw [List.take_append_of_le_length (Nat.le_of_eq hmid_len.symm),
      List.take_of_length_le (Nat.le_of_eq hmid_len)]
    iSplitL []; · iPureIntro; exact ⟨hc0_63, rfl⟩
    iExact hheap

theorem repack_optPolyDec_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8))
    (hdst : dst.toNat + 0x28 ≤ 2 ^ 64) (h32 : src32.length = 32) :
    (ptsToU64 dst .full w22 ∗ ptsTo (dst + 8#64) .full src32 ∗
      OptDecHeap block (some dpb) w22 src32) ⊢
      ProtoPolyDecoderOwn block dst .full (pbToProtoPolyDecoder dpb) := by
  dsimp only [OptDecHeap]
  iStart as [hw [hsrc ⟨%cap0, %hp, hheap⟩]]
  rcases hp with ⟨_, rfl⟩
  have ht25 : (src32.take 25).length = 25 := by simp [List.length_take, h32]
  have hd7 : (src32.drop 25).length = 7 := by simp [List.length_drop, h32]
  have hsp : ptsTo (dst + 8#64) .full src32 =
      (ptsTo (dst + 8#64) .full (src32.take 25) ∗ ptsTo (dst + 0x21#64) .full (src32.drop 25)) := by
    conv_lhs => rw [← List.take_append_drop 25 src32]
    rw [ptsTo_append (by simp [ht25, hd7]), ht25,
      show (dst + 8#64) + BitVec.ofNat 64 25 = dst + 0x21#64 by rw [BitVec.add_assoc]; rfl]
  iDestruct (Entails.of_eq hsp) with [hsrc] as [ht hp7]
  iApply (repack_protoPolyDecoderOwn block dst (pbToProtoPolyDecoder dpb) cap0
    (src32.take 25) (src32.drop 25) hdst hd7); iFrame!

theorem optDec_some_pure (block : BitVec 64 → Nat → SepProp)
    (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) :
    OptDecHeap block (some dpb) w22 src32 ⊢
      ⌜∃ cap0 : Nat, cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0 ∧
        word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded⌝ ∗
      OptDecHeap block (some dpb) w22 src32 := by
  dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  iStart as ⟨%cap0, %hp, %buf0, %h1, hnv⟩
  have hslice : readSlice src32 16 4 = leBytes32 dpb.ptsNeeded := by
    have hr : readSlice src32 16 4 = ((src32.take 25).drop 16).take 4 := by
      unfold readSlice; rw [List.drop_take]; simp [List.take_take]
    have hrest : src32.take 25 =
        (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)) ++
          (leBytes32 dpb.ptsNeeded ++ (leBytes32 dpb.polys ++ [if dpb.isComplete = true then 1#8 else 0#8])) := by
      simpa [List.append_assoc] using h1.2
    rw [hr, hrest, List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp),
      List.nil_append, List.take_append_of_le_length (by simp [leBytes32]),
      List.take_of_length_le (by simp [leBytes32])]
  iSplitL []
  · iPureIntro; exact ⟨cap0, hp.1, hp.2, by rw [hslice]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 _⟩
  · iExists cap0; iSplitL []; · iPureIntro; exact hp
    iExists buf0; iSplitL []; · iPureIntro; exact h1
    iExact hnv

/-! ## 3. Pointer-Independent `UnchunkedCt1SentPBOwn` Relocation (`Ct1SentPBHeap`) -/

@[expose] def Ct1SentPBHeap (block : BitVec 64 → Nat → SepProp)
    (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8)) : SepProp :=
  ∃ₛ hdr16 es24 ct1_24 auth48 : List (BitVec 8),
    ⌜capHdr < 2 ^ 63 ∧ hdr16.length = 16 ∧ es24.length = 24 ∧
      ct1_24.length = 24 ∧ auth48.length = 48 ∧
      mid120 = hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 u.epoch)))⌝ ∗
    ByteVecHeap block u.hdr (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) ∗
    ByteVecHeap block u.es es24 ∗
    ByteVecHeap block u.ct1 ct1_24 ∗
    OptProtoAuthHeap block u.auth auth48

private theorem ct1Sent_mid120_pts (ptr : BitVec 64) (hdr16 es24 ct1_24 auth48 : List (BitVec 8))
    (ep : BitVec 64) (hh : hdr16.length = 16) (he : es24.length = 24)
    (hc : ct1_24.length = 24) (ha : auth48.length = 48) :
    ptsTo (ptr + 8#64) .full (hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 ep)))) =
      (ptsTo (ptr + 8#64) .full hdr16 ∗ ptsTo (ptr + 0x18#64) .full es24 ∗
        ptsTo (ptr + 0x30#64) .full ct1_24 ∗ ptsTo (ptr + 0x48#64) .full auth48 ∗
        ptsToU64 (ptr + 0x78#64) .full ep) := by
  rw [ptsTo_append (by simp [hh, he, hc, ha]), hh,
    ptsTo_append (by simp [he, hc, ha]), he,
    ptsTo_append (by simp [hc, ha]), hc,
    ptsTo_append (by simp [ha]), ha]
  simp only [BitVec.add_assoc]; rfl

theorem unpack_unchunkedCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (u : V1State.Unchunked.Ct1Sent) :
    UnchunkedCt1SentPBOwn block src .full u ⊢
      ∃ₛ capHdr : Nat, ∃ₛ mid120 : List (BitVec 8),
        ⌜src.toNat + 0x80 ≤ 2 ^ 64 ∧ capHdr < 2 ^ 63 ∧ mid120.length = 120⌝ ∗
        ptsToU64 src .full (BitVec.ofNat 64 capHdr) ∗
        ptsTo (src + 8#64) .full mid120 ∗
        Ct1SentPBHeap block u capHdr mid120 := by
  unfold UnchunkedCt1SentPBOwn Ct1SentPBHeap
  iStart as [%hsrc [hhdr [hes [hct [hau hep]]]]]
  iDestruct (unpack_byteVecOwn block src u.hdr) with [hhdr] as ⟨%capHdr, %hdr16, %hh, hc0, hhP, hhH⟩
  iDestruct (unpack_byteVecOwn24 block (src + 0x18#64) u.es) with [hes] as ⟨%es24, %he, heP, heH⟩
  iDestruct (unpack_byteVecOwn24 block (src + 0x30#64) u.ct1) with [hct] as ⟨%ct1_24, %hc, hcP, hcH⟩
  iDestruct (unpack_optProtoAuth block (src + 0x48#64) u.auth) with [hau] as ⟨%auth48, %ha, haP, haH⟩
  set mid120 := hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 u.epoch)))
  iExists capHdr; iExists mid120
  iSplitL []; · iPureIntro; exact ⟨hsrc, hh.1, by simp [mid120, hh.2, he, hc, ha]⟩
  iSplitL [hc0]; · iExact hc0
  iSplitL [hhP heP hcP haP hep]; · rw [ct1Sent_mid120_pts src hdr16 es24 ct1_24 auth48 u.epoch hh.2 he hc ha]; iFrame!
  iExists hdr16; iExists es24; iExists ct1_24; iExists auth48
  iSplitL []; · iPureIntro; exact ⟨hh.1, hh.2, he, hc, ha, rfl⟩
  iFrame!

theorem repack_unchunkedCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8))
    (hdst : dst.toNat + 0x80 ≤ 2 ^ 64) :
    (ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗
      ptsTo (dst + 8#64) .full mid120 ∗
      Ct1SentPBHeap block u capHdr mid120) ⊢
      UnchunkedCt1SentPBOwn block dst .full u := by
  unfold Ct1SentPBHeap UnchunkedCt1SentPBOwn
  iStart as [hc0 [hmid ⟨%hdr16, %es24, %ct1_24, %auth48, %hp, hhH, heH, hcH, haH⟩]]
  rcases hp with ⟨_, hh, he, hc, ha, rfl⟩
  iDestruct (Entails.of_eq (ct1Sent_mid120_pts dst hdr16 es24 ct1_24 auth48 u.epoch hh he hc ha))
    with [hmid] as [hhP [heP [hcP [haP hep]]]]
  have hm0 : (ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (dst + 8#64) .full hdr16) =
      ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) := by
    rw [ptsTo_append (by simp [hh]), leBytes64_length]; rfl
  iSplitL []; · iPureIntro; exact hdst
  iSplitL [hc0 hhP hhH]
  · iApply (repack_byteVecOwn block dst u.hdr _ (by omega)); rw [← hm0]; iFrame!
  iSplitL [heP heH]
  · iApply (repack_byteVecOwn block (dst + 0x18#64) u.es es24 (add_ofNat_bound hdst (by decide))); iFrame!
  iSplitL [hcP hcH]
  · iApply (repack_byteVecOwn block (dst + 0x30#64) u.ct1 ct1_24 (add_ofNat_bound hdst (by decide))); iFrame!
  iSplitL [haP haH]
  · iApply (repack_optProtoAuth block (dst + 0x48#64) u.auth auth48 (add_ofNat_bound hdst (by decide))); iFrame!
  iExact hep

end LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine
