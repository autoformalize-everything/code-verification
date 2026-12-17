/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import

/-!
# Runtime `States`, `StatesBodyOwn`, & Protobuf `V1State` Relocation (`Cli.SpqrSendRelocStates`)

Relocation instances for tag-split `StatesBodyOwn` (`0x398` B) and protobuf `V1StatePBOwn` /
`OptPqRatchetInnerPBOwn` (`0xe0` B) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendRelocStates

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails Dfrac ptsTo ptsToU8 ptsToU32 ptsToU64 emp sepConj_mono
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder ProtoAuthenticator PolynomialEncoder
  PolynomialDecoder States V1State PqRatchetState spqrPolyApi spqrAuthApi
  pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (
  KeysUnsampled HeaderSent EkSent EkSentCt1Received)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  NoHeaderReceived HeaderReceived Ct1Sent Ct1SentEkReceived Ct2Sent)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrNestedByteVecOwn PointSliceOwn PolySliceOwn
  PolyEncoderOwn PolyDecoderOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (nicheMinus2Word nicheMinus3Word
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn
  OptPolyDecoderPBOwn OptUnchunkedKeysUnsampledPBOwn OptUnchunkedHeaderSentPBOwn
  OptUnchunkedEkSentPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  OptUnchunkedHeaderReceivedPBOwn OptUnchunkedCt1SentPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  OptUnchunkedCt2SentPBOwn V1StatePBOwn OptPqRatchetInnerPBOwn PolyEncoderTag64Own
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn ChunkedHeaderSentOwn
  ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn ChunkedEkReceivedCt1SampledOwn
  ChunkedCt2SampledOwn StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_ptsTo relocatable_ptsToU8
  relocatable_ptsToU32 relocatable_ptsToU64 relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polySliceOwn relocatable_pointSliceOwn relocatable_polyEncoderOwn
  relocatable_polyDecoderOwn relocatable_bound_pure_frame relocatable_padded relocatable_padded_seq2
  relocatable_seq3 relocatable_seq4 relocatable_seq5)

/-! ## 1. Tagged-Envelope Relocation Combinators -/

theorem relocatable_niche_none (tag : BitVec 64) (tlen : Nat) :
    Relocatable (8 + tlen) (fun p =>
      ∃ₛ tail : List (BitVec 8), ⌜p.toNat + (8 + tlen) ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        ptsToU64 p .full tag ∗ ptsTo (p + 8#64) .full tail) :=
  SpqrSendReloc.relocatable_niche_none tag tlen

private theorem reloc_pad_seq2 {n1 n2 tlen sz : Nat} (o1 o2 : BitVec 64)
    {P1 P2 : BitVec 64 → SepProp} (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2)
    (hsz : n1 + n2 + tlen = sz := by omega)
    (ho1 : o1 = BitVec.ofNat 64 n1 := by decide) (ho2 : o2 = BitVec.ofNat 64 (n1 + n2) := by decide) :
    Relocatable sz (fun p =>
      ∃ₛ tail : List (BitVec 8), ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        P1 p ∗ P2 (p + o1) ∗ ptsTo (p + o2) .full tail) := by
  subst hsz ho1 ho2; exact relocatable_padded_seq2 h1 h2

private theorem relocatable_tagged_padded (tag o2 : BitVec 64) {isz tlen sz : Nat}
    {P : BitVec 64 → SepProp} (hP : Relocatable isz P)
    (hsz : 8 + isz + tlen = sz := by omega) (ho2 : o2 = BitVec.ofNat 64 (8 + isz) := by decide) :
    Relocatable sz (fun p =>
      ∃ₛ tail : List (BitVec 8), ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        ptsToU64 p .full tag ∗ P (p + 8#64) ∗ ptsTo (p + o2) .full tail) :=
  reloc_pad_seq2 8#64 o2 (relocatable_ptsToU64 tag) hP hsz rfl ho2

private theorem reloc_seq2 {n1 n2 sz : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (hsz : n1 + n2 = sz := by omega) :
    Relocatable sz (fun p =>
      ⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗ P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) := by
  subst hsz; exact Relocatable.bound_left (Relocatable.seq h1 h2)

private theorem reloc_seq3 {n1 n2 n3 sz : Nat} (o1 o2 : BitVec 64)
    {P1 P2 P3 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3)
    (hsz : n1 + n2 + n3 = sz := by omega)
    (ho1 : o1 = BitVec.ofNat 64 n1 := by decide) (ho2 : o2 = BitVec.ofNat 64 (n1 + n2) := by decide) :
    Relocatable sz (fun p =>
      ⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗ P1 p ∗ P2 (p + o1) ∗ P3 (p + o2)) := by
  subst hsz ho1 ho2; exact relocatable_seq3 h1 h2 h3

/-! ## 2. Runtime `Unchunked*Own`, `Chunked*Own`, & `StatesBodyOwn` -/

section RuntimeReloc
variable {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)

theorem relocatable_unchunkedKeysUnsampledOwn (u : KeysUnsampled (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedKeysUnsampledOwn block p .full u) :=
  reloc_seq2 (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)

theorem relocatable_unchunkedHeaderSentOwn (u : HeaderSent (spqrAuthApi F)) :
    Relocatable 0x68 (fun p => UnchunkedHeaderSentOwn block p .full u) :=
  relocatable_seq4 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.ek) (relocatable_spqrByteVecOwn block u.dk)
    (relocatable_ptsToU64 u.epoch)

theorem relocatable_unchunkedEkSentOwn (u : EkSent (spqrAuthApi F)) :
    Relocatable 0x50 (fun p => UnchunkedEkSentOwn block p .full u) :=
  relocatable_seq3 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.dk) (relocatable_ptsToU64 u.epoch)

theorem relocatable_unchunkedEkSentCt1ReceivedOwn (u : EkSentCt1Received (spqrAuthApi F)) :
    Relocatable 0x68 (fun p => UnchunkedEkSentCt1ReceivedOwn block p .full u) :=
  relocatable_seq4 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.dk) (relocatable_spqrByteVecOwn block u.ct1)
    (relocatable_ptsToU64 u.epoch)

theorem relocatable_unchunkedNoHeaderReceivedOwn (u : NoHeaderReceived (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedNoHeaderReceivedOwn block p .full u) :=
  reloc_seq2 (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)

theorem relocatable_unchunkedHeaderReceivedOwn (u : HeaderReceived (spqrAuthApi F)) :
    Relocatable 0x50 (fun p => UnchunkedHeaderReceivedOwn block p .full u) :=
  relocatable_seq3 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.hdr) (relocatable_ptsToU64 u.epoch)

theorem relocatable_unchunkedCt1SentOwn (u : Ct1Sent (spqrAuthApi F)) :
    Relocatable 0x80 (fun p => UnchunkedCt1SentOwn block p .full u) :=
  relocatable_seq5 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.hdr) (relocatable_spqrByteVecOwn block u.es)
    (relocatable_spqrByteVecOwn block u.ct1) (relocatable_ptsToU64 u.epoch)

theorem relocatable_unchunkedCt1SentEkReceivedOwn (u : Ct1SentEkReceived (spqrAuthApi F)) :
    Relocatable 0x80 (fun p => UnchunkedCt1SentEkReceivedOwn block p .full u) :=
  relocatable_seq5 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.es) (relocatable_spqrByteVecOwn block u.ek)
    (relocatable_spqrByteVecOwn block u.ct1) (relocatable_ptsToU64 u.epoch)

theorem relocatable_unchunkedCt2SentOwn (u : Ct2Sent (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedCt2SentOwn block p .full u) :=
  reloc_seq2 (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)

theorem relocatable_chunkedHeaderSentOwn
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x370 (fun p => ChunkedHeaderSentOwn block p .full s) :=
  relocatable_seq3 (relocatable_polyEncoderOwn block s.sending_ek)
    (relocatable_unchunkedEkSentOwn block s.uc) (relocatable_polyDecoderOwn block s.receiving_ct1)

theorem relocatable_chunkedCt1ReceivedOwn
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1f8 (fun p => ChunkedCt1ReceivedOwn block p .full s) :=
  reloc_seq2 (relocatable_polyEncoderOwn block s.sending_ek)
    (relocatable_unchunkedEkSentCt1ReceivedOwn block s.uc)

theorem relocatable_chunkedEkSentCt1ReceivedOwn
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1f8 (fun p => ChunkedEkSentCt1ReceivedOwn block p .full s) :=
  reloc_seq2 (relocatable_unchunkedEkSentCt1ReceivedOwn block s.uc)
    (relocatable_polyDecoderOwn block s.receiving_ct2)

theorem relocatable_chunkedEkReceivedCt1SampledOwn
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x210 (fun p => ChunkedEkReceivedCt1SampledOwn block p .full s) :=
  reloc_seq2 (relocatable_polyEncoderOwn block s.sending_ct1)
    (relocatable_unchunkedCt1SentEkReceivedOwn block s.uc)

theorem relocatable_chunkedCt2SampledOwn
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1c8 (fun p => ChunkedCt2SampledOwn block p .full s) :=
  reloc_seq2 (relocatable_polyEncoderOwn block s.sending_ct2)
    (relocatable_unchunkedCt2SentOwn block s.uc)

end RuntimeReloc

/-- 64-bit tag word at `+0x00` of runtime `States` (`0`/`1` niche for `ct1Sampled`, `2..12` tags). -/
@[expose] def statesTagWord {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → BitVec 64
  | .keysUnsampled _ => 2#64
  | .keysSampled _ => 3#64
  | .headerSent _ => 4#64
  | .ct1Received _ => 5#64
  | .ekSentCt1Received _ => 6#64
  | .noHeaderReceived _ => 7#64
  | .headerReceived _ => 8#64
  | .ct1Sampled s => match s.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64
  | .ekReceivedCt1Sampled _ => 10#64
  | .ct1Acknowledged _ => 11#64
  | .ct2Sampled _ => 12#64

/-- `0x188`-byte body of `PolyEncoderTag64Own` starting at `ptr + 8` (`bodyPtr`). -/
@[expose] def PolyEncoderBodyOwn (block : BitVec 64 → Nat → SepProp)
    (bodyPtr : BitVec 64) (dq : Dfrac) (enc : PolyEncoder) : SepProp :=
  ∃ₛ pad1 : List (BitVec 8),
    ⌜bodyPtr.toNat + 0x188 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
    ptsToU32 (bodyPtr + 0x180#64) dq enc.idx ∗ ptsTo (bodyPtr + 0x184#64) dq pad1 ∗
    match enc.s with
    | .points pts => ⌜pts.length = 16⌝ ∗ PointSliceOwn block bodyPtr dq pts
    | .polys polys => ⌜polys.length = 16⌝ ∗ PolySliceOwn block bodyPtr dq polys

private theorem relocatable_polyEncoderBody_arm (idx : BitVec 32) (len : Nat)
    (SliceOwn : BitVec 64 → SepProp) (hsl : len = 16 → Relocatable 384 SliceOwn) :
    Relocatable 0x188 (fun p =>
      ∃ₛ pad1 : List (BitVec 8), ⌜p.toNat + 0x188 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (p + 0x180#64) .full idx ∗ ptsTo (p + 0x184#64) .full pad1 ∗
        (⌜len = 16⌝ ∗ SliceOwn p)) := by
  apply Relocatable.sepExists; intro pad1
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) (Relocatable.bound_left (Relocatable.pure_left
    (pad1.length = 4 ∧ len = 16) fun ⟨hp1, hlen⟩ =>
      Relocatable.seq (Relocatable.seq (hsl hlen) (relocatable_ptsToU32 idx))
        (relocatable_ptsTo pad1 hp1)))
  · exact pure_sepConj_elim_left fun hb => pure_sepConj_elim_left fun ⟨hp1, hlen⟩ =>
      pure_sepConj_intro_left ⟨hb, hp1⟩
        (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (pure_sepConj_intro_left hlen Entails.rfl))))
  · exact pure_sepConj_elim_left fun ⟨hb, hp1⟩ =>
      Entails.trans (by sep_perm : _ ⊢ ⌜len = 16⌝ ∗
        ((SliceOwn p ∗ ptsToU32 (p + 0x180#64) .full idx) ∗ ptsTo (p + 0x184#64) .full pad1))
        (pure_sepConj_elim_left fun hlen =>
          pure_sepConj_intro_left hb (pure_sepConj_intro_left ⟨hp1, hlen⟩ Entails.rfl))

theorem relocatable_polyEncoderBodyOwn (block : BitVec 64 → Nat → SepProp) (enc : PolyEncoder) :
    Relocatable 0x188 (fun p => PolyEncoderBodyOwn block p .full enc) := by
  unfold PolyEncoderBodyOwn
  cases hs : enc.s with
  | points pts =>
    exact relocatable_polyEncoderBody_arm enc.idx pts.length _
      (fun h => by simpa [h] using relocatable_pointSliceOwn block pts)
  | polys polys =>
    exact relocatable_polyEncoderBody_arm enc.idx polys.length _
      (fun h => by simpa [h] using relocatable_polySliceOwn block polys)

/-- `0x398 = 920` B payload body of runtime `States` starting at `ptr + 8` (`bodyPtr`). -/
@[expose] def StatesBodyOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (bodyPtr : BitVec 64) (dq : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) : SepProp :=
  match st with
  | .keysUnsampled s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 864⌝ ∗
      UnchunkedKeysUnsampledOwn block bodyPtr dq s.uc ∗ ptsTo (bodyPtr + 0x38#64) dq tail
  | .keysSampled s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      PolyEncoderOwn block bodyPtr dq s.sending_hdr ∗
      UnchunkedHeaderSentOwn block (bodyPtr + 0x190#64) dq s.uc ∗ ptsTo (bodyPtr + 0x1f8#64) dq tail
  | .headerSent s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ChunkedHeaderSentOwn block bodyPtr dq s ∗ ptsTo (bodyPtr + 0x370#64) dq tail
  | .ct1Received s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      ChunkedCt1ReceivedOwn block bodyPtr dq s ∗ ptsTo (bodyPtr + 0x1f8#64) dq tail
  | .ekSentCt1Received s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      ChunkedEkSentCt1ReceivedOwn block bodyPtr dq s ∗ ptsTo (bodyPtr + 0x1f8#64) dq tail
  | .noHeaderReceived s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗
      UnchunkedNoHeaderReceivedOwn block bodyPtr dq s.uc ∗
      PolyDecoderOwn block (bodyPtr + 0x38#64) dq s.receiving_hdr ∗ ptsTo (bodyPtr + 0x1c8#64) dq tail
  | .headerReceived s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 440⌝ ∗
      UnchunkedHeaderReceivedOwn block bodyPtr dq s.uc ∗
      PolyDecoderOwn block (bodyPtr + 0x50#64) dq s.receiving_ek ∗ ptsTo (bodyPtr + 0x1e0#64) dq tail
  | .ct1Sampled s =>
    ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64⌝ ∗ PolyEncoderBodyOwn block bodyPtr dq s.sending_ct1 ∗
    UnchunkedCt1SentOwn block (bodyPtr + 0x188#64) dq s.uc ∗
    PolyDecoderOwn block (bodyPtr + 0x208#64) dq s.receiving_ek
  | .ekReceivedCt1Sampled s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗
      ChunkedEkReceivedCt1SampledOwn block bodyPtr dq s ∗ ptsTo (bodyPtr + 0x210#64) dq tail
  | .ct1Acknowledged s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗
      UnchunkedCt1SentOwn block bodyPtr dq s.uc ∗
      PolyDecoderOwn block (bodyPtr + 0x80#64) dq s.receiving_ek ∗ ptsTo (bodyPtr + 0x210#64) dq tail
  | .ct2Sampled s =>
    ∃ₛ tail : List (BitVec 8), ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗
      ChunkedCt2SampledOwn block bodyPtr dq s ∗ ptsTo (bodyPtr + 0x1c8#64) dq tail

theorem relocatable_statesBodyOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (st : States spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x398 (fun p => StatesBodyOwn block p .full st) := by
  cases st with
  | keysUnsampled s =>
    dsimp only [StatesBodyOwn]
    exact relocatable_padded (tlen := 864) (relocatable_unchunkedKeysUnsampledOwn block s.uc)
  | keysSampled s =>
    dsimp only [StatesBodyOwn]
    exact reloc_pad_seq2 0x190#64 0x1f8#64 (tlen := 416)
      (relocatable_polyEncoderOwn block s.sending_hdr) (relocatable_unchunkedHeaderSentOwn block s.uc)
  | headerSent s =>
    dsimp only [StatesBodyOwn]
    exact relocatable_padded (tlen := 40) (relocatable_chunkedHeaderSentOwn block s)
  | ct1Received s =>
    dsimp only [StatesBodyOwn]
    exact relocatable_padded (tlen := 416) (relocatable_chunkedCt1ReceivedOwn block s)
  | ekSentCt1Received s =>
    dsimp only [StatesBodyOwn]
    exact relocatable_padded (tlen := 416) (relocatable_chunkedEkSentCt1ReceivedOwn block s)
  | noHeaderReceived s =>
    dsimp only [StatesBodyOwn]
    exact reloc_pad_seq2 0x38#64 0x1c8#64 (tlen := 464)
      (relocatable_unchunkedNoHeaderReceivedOwn block s.uc) (relocatable_polyDecoderOwn block s.receiving_hdr)
  | headerReceived s =>
    dsimp only [StatesBodyOwn]
    exact reloc_pad_seq2 0x50#64 0x1e0#64 (tlen := 440)
      (relocatable_unchunkedHeaderReceivedOwn block s.uc) (relocatable_polyDecoderOwn block s.receiving_ek)
  | ct1Sampled s =>
    dsimp only [StatesBodyOwn]
    exact reloc_seq3 0x188#64 0x208#64 (relocatable_polyEncoderBodyOwn block s.sending_ct1)
      (relocatable_unchunkedCt1SentOwn block s.uc) (relocatable_polyDecoderOwn block s.receiving_ek)
  | ekReceivedCt1Sampled s =>
    dsimp only [StatesBodyOwn]
    exact relocatable_padded (tlen := 392) (relocatable_chunkedEkReceivedCt1SampledOwn block s)
  | ct1Acknowledged s =>
    dsimp only [StatesBodyOwn]
    exact reloc_pad_seq2 0x80#64 0x210#64 (tlen := 392)
      (relocatable_unchunkedCt1SentOwn block s.uc) (relocatable_polyDecoderOwn block s.receiving_ek)
  | ct2Sampled s =>
    dsimp only [StatesBodyOwn]
    exact relocatable_padded (tlen := 464) (relocatable_chunkedCt2SampledOwn block s)

private theorem polyEncoderTag64Own_iff (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (enc : PolyEncoder)
    (h190 : ptr.toNat + 0x190 ≤ 2 ^ 64) (hb_enc : (ptr + 8#64).toNat + 0x188 ≤ 2 ^ 64) :
    let tag := match enc.s with | .points _ => 0#64 | .polys _ => 1#64
    (PolyEncoderTag64Own block ptr dq enc ⊢
      ptsToU64 ptr dq tag ∗ PolyEncoderBodyOwn block (ptr + 8#64) dq enc) ∧
    ((ptsToU64 ptr dq tag ∗ PolyEncoderBodyOwn block (ptr + 8#64) dq enc) ⊢
      PolyEncoderTag64Own block ptr dq enc) := by
  dsimp only
  cases hs : enc.s <;> constructor
  all_goals unfold PolyEncoderTag64Own PolyEncoderBodyOwn; simp only [hs, BitVec.add_assoc]
  · refine sepExists_elim fun pad1 => pure_sepConj_elim_left fun ⟨_, hp1⟩ => ?_
    refine Entails.trans (by sep_perm) (sepConj_mono Entails.rfl ?_)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    exact pure_sepConj_intro_left ⟨hb_enc, hp1⟩ Entails.rfl
  · rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun pad1 => ?_
    simp only [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hp1⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    exact pure_sepConj_intro_left ⟨h190, hp1⟩ (by sep_perm)
  · refine sepExists_elim fun pad1 => pure_sepConj_elim_left fun ⟨_, hp1⟩ => ?_
    refine Entails.trans (by sep_perm) (sepConj_mono Entails.rfl ?_)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    exact pure_sepConj_intro_left ⟨hb_enc, hp1⟩ Entails.rfl
  · rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun pad1 => ?_
    simp only [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hp1⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    exact pure_sepConj_intro_left ⟨h190, hp1⟩ (by sep_perm)

theorem statesOwn_iff_tag_and_body {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (hbnd : ptr.toNat + 0x3a0 ≤ 2 ^ 64) :
    (StatesOwn block ptr dq st ⊢
      ptsToU64 ptr dq (statesTagWord st) ∗ StatesBodyOwn block (ptr + 8#64) dq st) ∧
    ((ptsToU64 ptr dq (statesTagWord st) ∗ StatesBodyOwn block (ptr + 8#64) dq st) ⊢
      StatesOwn block ptr dq st) := by
  have hb8 : (ptr + 8#64).toNat + 0x398 ≤ 2 ^ 64 :=
    SpqrSendReloc.add_ofNat_bound (n1 := 8) (n2 := 0x398) hbnd
  cases st with
  | keysUnsampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _ | ekReceivedCt1Sampled _
  | ct2Sampled _ | keysSampled _ | noHeaderReceived _ | headerReceived _ | ct1Acknowledged _ =>
    constructor
    · unfold StatesOwn StatesBodyOwn statesTagWord; dsimp only
      refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      refine sepConj_mono Entails.rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hb8, ht⟩ (by try simp only [BitVec.add_assoc]; sep_perm)
    · unfold StatesOwn StatesBodyOwn statesTagWord; dsimp only
      rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun tail => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hbnd, ht⟩ (by try simp only [BitVec.add_assoc]; sep_perm)
  | ct1Sampled s =>
    have hiff := polyEncoderTag64Own_iff block ptr dq s.sending_ct1 (by omega) (by omega)
    constructor
    · unfold StatesOwn StatesBodyOwn statesTagWord; dsimp only
      refine pure_sepConj_elim_left fun _ => Entails.trans (sepConj_mono hiff.1 Entails.rfl) ?_
      rw [AtomSep.sepConj_assoc]
      refine sepConj_mono Entails.rfl ?_
      simp only [BitVec.add_assoc]; exact pure_sepConj_intro_left hb8 Entails.rfl
    · unfold StatesOwn StatesBodyOwn statesTagWord; dsimp only
      rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun _ => pure_sepConj_intro_left hbnd ?_
      simp only [BitVec.add_assoc]
      exact Entails.trans (by sep_perm) (sepConj_mono hiff.2 Entails.rfl)

/-! ## 3. Protobuf `V1StatePBOwn` & `OptPqRatchetInnerPBOwn` Relocation (`0xe0` B) -/

section PbReloc
variable (block : BitVec 64 → Nat → SepProp)

theorem relocatable_spqrNestedByteVecOwn (vecs : List (List (BitVec 8))) :
    Relocatable 24 (fun p => SpqrNestedByteVecOwn block p .full vecs) :=
  Relocatable.sepExists fun _ => Relocatable.sepExists fun _ =>
    SpqrSendReloc.relocatable_vecHdr24_framed _ _ _ _

theorem relocatable_optProtoAuthenticatorOwn (opt : Option ProtoAuthenticator) :
    Relocatable 0x30 (fun p => OptProtoAuthenticatorOwn block p .full opt) :=
  match opt with
  | none => relocatable_niche_none vecNoneNicheWord 40
  | some a => reloc_seq2 (relocatable_spqrByteVecOwn block a.rootKey)
      (relocatable_spqrByteVecOwn block a.macKey)

theorem relocatable_optPolyEncoderPBOwn (opt : Option PolynomialEncoder) :
    Relocatable 0x38 (fun p => OptPolyEncoderPBOwn block p .full opt) :=
  match opt with
  | none => relocatable_niche_none vecNoneNicheWord 48
  | some pb => by
    unfold OptPolyEncoderPBOwn PolynomialEncoderPBOwn ProtoPolyEncoderOwn
    let q := pbToProtoPolyEncoder pb
    exact Relocatable.sepExists fun pad => relocatable_bound_pure_frame (R := emp)
      (fun hp => Relocatable.seq (Relocatable.seq (Relocatable.seq
        (relocatable_spqrNestedByteVecOwn block q.pts)
        (relocatable_spqrNestedByteVecOwn block q.polys))
        (relocatable_ptsToU32 q.idx)) (relocatable_ptsTo pad hp))
      (fun _ => ⟨by sep_perm, by sep_perm⟩)

theorem relocatable_optPolyDecoderPBOwn (opt : Option PolynomialDecoder) :
    Relocatable 0x28 (fun p => OptPolyDecoderPBOwn block p .full opt) :=
  match opt with
  | none => relocatable_niche_none vecNoneNicheWord 32
  | some pb => by
    unfold OptPolyDecoderPBOwn PolynomialDecoderPBOwn ProtoPolyDecoderOwn
    let q := pbToProtoPolyDecoder pb
    exact Relocatable.sepExists fun pad => relocatable_bound_pure_frame (R := emp)
      (fun hp => Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
        (relocatable_spqrNestedByteVecOwn block q.pts) (relocatable_ptsToU32 q.ptsNeeded))
        (relocatable_ptsToU32 q.polys)) (relocatable_ptsToU8 (if q.isComplete then 1#8 else 0#8)))
        (relocatable_ptsTo pad hp))
      (fun _ => ⟨by sep_perm, by sep_perm⟩)

private theorem reloc_ucAuth (auth : Option ProtoAuthenticator) (ep : BitVec 64) :
    Relocatable 0x38 (fun p => ⌜p.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
      OptProtoAuthenticatorOwn block p .full auth ∗ ptsToU64 (p + 0x30#64) .full ep) :=
  reloc_seq2 (relocatable_optProtoAuthenticatorOwn block auth) (relocatable_ptsToU64 ep)

private theorem reloc_uc1 (b1 : List (BitVec 8)) (auth : Option ProtoAuthenticator) (ep : BitVec 64) :
    Relocatable 0x50 (fun p => ⌜p.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block p .full b1 ∗
      OptProtoAuthenticatorOwn block (p + 0x18#64) .full auth ∗ ptsToU64 (p + 0x48#64) .full ep) :=
  relocatable_seq3 (relocatable_spqrByteVecOwn block b1)
    (relocatable_optProtoAuthenticatorOwn block auth) (relocatable_ptsToU64 ep)

private theorem reloc_uc2 (b1 b2 : List (BitVec 8)) (auth : Option ProtoAuthenticator) (ep : BitVec 64) :
    Relocatable 0x68 (fun p => ⌜p.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block p .full b1 ∗
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block (p + 0x18#64) .full b2 ∗
      OptProtoAuthenticatorOwn block (p + 0x30#64) .full auth ∗ ptsToU64 (p + 0x60#64) .full ep) :=
  relocatable_seq4 (relocatable_spqrByteVecOwn block b1) (relocatable_spqrByteVecOwn block b2)
    (relocatable_optProtoAuthenticatorOwn block auth) (relocatable_ptsToU64 ep)

private theorem reloc_uc3 (b1 b2 b3 : List (BitVec 8)) (auth : Option ProtoAuthenticator) (ep : BitVec 64) :
    Relocatable 0x80 (fun p => ⌜p.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block p .full b1 ∗
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block (p + 0x18#64) .full b2 ∗
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block (p + 0x30#64) .full b3 ∗
      OptProtoAuthenticatorOwn block (p + 0x48#64) .full auth ∗ ptsToU64 (p + 0x78#64) .full ep) :=
  relocatable_seq5 (relocatable_spqrByteVecOwn block b1) (relocatable_spqrByteVecOwn block b2)
    (relocatable_spqrByteVecOwn block b3)
    (relocatable_optProtoAuthenticatorOwn block auth) (relocatable_ptsToU64 ep)

theorem relocatable_v1StatePBOwn (pb : V1State) :
    Relocatable 0xe0 (fun p => V1StatePBOwn block p .full pb) := by
  unfold V1StatePBOwn
  cases pb.innerState with
  | none => exact relocatable_niche_none nicheMinus2Word 216
  | some inner =>
    cases inner with
    | keysUnsampled v =>
      dsimp only [SpqrSendOwn.ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn,
        SpqrSendOwn.UnchunkedKeysUnsampledPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000000#64 0x40#64 (tlen := 160) (sz := 0xe0)
          (relocatable_niche_none nicheMinus2Word 48)
      · exact relocatable_tagged_padded 0x8000000000000000#64 0x40#64 (tlen := 160) (sz := 0xe0)
          (reloc_ucAuth block u.auth u.epoch)
    | keysSampled v =>
      dsimp only [SpqrSendOwn.ChunkedKeysSampledPBOwn, OptUnchunkedHeaderSentPBOwn,
        SpqrSendOwn.UnchunkedHeaderSentPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000001#64 0xa8#64 (tlen := 56) (sz := 0xe0)
          (reloc_seq2 (sz := 0xa0) (relocatable_niche_none vecNoneNicheWord 96)
            (relocatable_optPolyEncoderPBOwn block v.sendingHdr))
      · exact relocatable_tagged_padded 0x8000000000000001#64 0xa8#64 (tlen := 56) (sz := 0xe0)
          (reloc_seq2 (sz := 0xa0) (reloc_uc2 block u.ek u.dk u.auth u.epoch)
            (relocatable_optPolyEncoderPBOwn block v.sendingHdr))
    | headerSent v =>
      dsimp only [SpqrSendOwn.ChunkedHeaderSentPBOwn, OptUnchunkedEkSentPBOwn,
        SpqrSendOwn.UnchunkedEkSentPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000002#64 0xb8#64 (tlen := 40) (sz := 0xe0)
          (reloc_seq3 0x50#64 0x88#64 (sz := 0xb0) (relocatable_niche_none vecNoneNicheWord 72)
            (relocatable_optPolyEncoderPBOwn block v.sendingEk)
            (relocatable_optPolyDecoderPBOwn block v.receivingCt1))
      · exact relocatable_tagged_padded 0x8000000000000002#64 0xb8#64 (tlen := 40) (sz := 0xe0)
          (reloc_seq3 0x50#64 0x88#64 (sz := 0xb0) (reloc_uc1 block u.dk u.auth u.epoch)
            (relocatable_optPolyEncoderPBOwn block v.sendingEk)
            (relocatable_optPolyDecoderPBOwn block v.receivingCt1))
    | ct1Received v =>
      dsimp only [SpqrSendOwn.ChunkedCt1ReceivedPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn,
        SpqrSendOwn.UnchunkedEkSentCt1ReceivedPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000003#64 0xa8#64 (tlen := 56) (sz := 0xe0)
          (reloc_seq2 (sz := 0xa0) (relocatable_niche_none vecNoneNicheWord 96)
            (relocatable_optPolyEncoderPBOwn block v.sendingEk))
      · exact relocatable_tagged_padded 0x8000000000000003#64 0xa8#64 (tlen := 56) (sz := 0xe0)
          (reloc_seq2 (sz := 0xa0) (reloc_uc2 block u.dk u.ct1 u.auth u.epoch)
            (relocatable_optPolyEncoderPBOwn block v.sendingEk))
    | ekSentCt1Received v =>
      dsimp only [SpqrSendOwn.ChunkedEkSentCt1ReceivedPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn,
        SpqrSendOwn.UnchunkedEkSentCt1ReceivedPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000004#64 0x98#64 (tlen := 72) (sz := 0xe0)
          (reloc_seq2 (sz := 0x90) (relocatable_niche_none vecNoneNicheWord 96)
            (relocatable_optPolyDecoderPBOwn block v.receivingCt2))
      · exact relocatable_tagged_padded 0x8000000000000004#64 0x98#64 (tlen := 72) (sz := 0xe0)
          (reloc_seq2 (sz := 0x90) (reloc_uc2 block u.dk u.ct1 u.auth u.epoch)
            (relocatable_optPolyDecoderPBOwn block v.receivingCt2))
    | noHeaderReceived v =>
      dsimp only [SpqrSendOwn.ChunkedNoHeaderReceivedPBOwn, OptUnchunkedNoHeaderReceivedPBOwn,
        SpqrSendOwn.UnchunkedNoHeaderReceivedPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000005#64 0x68#64 (tlen := 120) (sz := 0xe0)
          (reloc_seq2 (sz := 0x60) (relocatable_optPolyDecoderPBOwn block v.receivingHdr)
            (relocatable_niche_none nicheMinus2Word 48))
      · exact relocatable_tagged_padded 0x8000000000000005#64 0x68#64 (tlen := 120) (sz := 0xe0)
          (reloc_seq2 (sz := 0x60) (relocatable_optPolyDecoderPBOwn block v.receivingHdr)
            (reloc_ucAuth block u.auth u.epoch))
    | headerReceived v =>
      dsimp only [SpqrSendOwn.ChunkedHeaderReceivedPBOwn, OptUnchunkedHeaderReceivedPBOwn,
        SpqrSendOwn.UnchunkedHeaderReceivedPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000006#64 0x80#64 (tlen := 96) (sz := 0xe0)
          (reloc_seq2 (sz := 0x78) (relocatable_niche_none vecNoneNicheWord 72)
            (relocatable_optPolyDecoderPBOwn block v.receivingEk))
      · exact relocatable_tagged_padded 0x8000000000000006#64 0x80#64 (tlen := 96) (sz := 0xe0)
          (reloc_seq2 (sz := 0x78) (reloc_uc1 block u.hdr u.auth u.epoch)
            (relocatable_optPolyDecoderPBOwn block v.receivingEk))
    | ct1Sampled v =>
      dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn,
        SpqrSendOwn.UnchunkedCt1SentPBOwn]
      rcases v.uc with _ | u
      · exact reloc_seq3 0x80#64 0xb8#64 (sz := 0xe0) (relocatable_niche_none vecNoneNicheWord 120)
          (relocatable_optPolyEncoderPBOwn block v.sendingCt1)
          (relocatable_optPolyDecoderPBOwn block v.receivingEk)
      · exact reloc_seq3 0x80#64 0xb8#64 (sz := 0xe0) (reloc_uc3 block u.hdr u.es u.ct1 u.auth u.epoch)
          (relocatable_optPolyEncoderPBOwn block v.sendingCt1)
          (relocatable_optPolyDecoderPBOwn block v.receivingEk)
    | ekReceivedCt1Sampled v =>
      dsimp only [SpqrSendOwn.ChunkedEkReceivedCt1SampledPBOwn, OptUnchunkedCt1SentEkReceivedPBOwn,
        SpqrSendOwn.UnchunkedCt1SentEkReceivedPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000008#64 0xc0#64 (tlen := 32) (sz := 0xe0)
          (reloc_seq2 (sz := 0xb8) (relocatable_niche_none vecNoneNicheWord 120)
            (relocatable_optPolyEncoderPBOwn block v.sendingCt1))
      · exact relocatable_tagged_padded 0x8000000000000008#64 0xc0#64 (tlen := 32) (sz := 0xe0)
          (reloc_seq2 (sz := 0xb8) (reloc_uc3 block u.es u.ek u.ct1 u.auth u.epoch)
            (relocatable_optPolyEncoderPBOwn block v.sendingCt1))
    | ct1Acknowledged v =>
      dsimp only [SpqrSendOwn.ChunkedCt1AcknowledgedPBOwn, OptUnchunkedCt1SentPBOwn,
        SpqrSendOwn.UnchunkedCt1SentPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x8000000000000009#64 0xb0#64 (tlen := 48) (sz := 0xe0)
          (reloc_seq2 (sz := 0xa8) (relocatable_niche_none vecNoneNicheWord 120)
            (relocatable_optPolyDecoderPBOwn block v.receivingEk))
      · exact relocatable_tagged_padded 0x8000000000000009#64 0xb0#64 (tlen := 48) (sz := 0xe0)
          (reloc_seq2 (sz := 0xa8) (reloc_uc3 block u.hdr u.es u.ct1 u.auth u.epoch)
            (relocatable_optPolyDecoderPBOwn block v.receivingEk))
    | ct2Sampled v =>
      dsimp only [SpqrSendOwn.ChunkedCt2SampledPBOwn, OptUnchunkedCt2SentPBOwn,
        SpqrSendOwn.UnchunkedCt2SentPBOwn]
      rcases v.uc with _ | u
      · exact relocatable_tagged_padded 0x800000000000000a#64 0x78#64 (tlen := 104) (sz := 0xe0)
          (reloc_seq2 (sz := 0x70) (relocatable_optPolyEncoderPBOwn block v.sendingCt2)
            (relocatable_niche_none nicheMinus2Word 48))
      · exact relocatable_tagged_padded 0x800000000000000a#64 0x78#64 (tlen := 104) (sz := 0xe0)
          (reloc_seq2 (sz := 0x70) (relocatable_optPolyEncoderPBOwn block v.sendingCt2)
            (reloc_ucAuth block u.auth u.epoch))

theorem relocatable_optPqRatchetInnerPBOwn (opt : Option PqRatchetState.Inner) :
    Relocatable 0xe0 (fun p => OptPqRatchetInnerPBOwn block p .full opt) :=
  match opt with
  | none => relocatable_niche_none nicheMinus3Word 216
  | some (.v1 v) => relocatable_v1StatePBOwn block v

end PbReloc

end LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
