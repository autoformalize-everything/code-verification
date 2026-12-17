/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase

/-!
# SPQR v1.6.0 `States::from_pb` Well-Formedness (`LibsignalBinary.Proofs.Spqr.StatesFromPbWf`)

Proves `states_from_pb_wf`: every `States` decoded via `States.from_pb spqrPolyApi (spqrAuthApi F)`
satisfies `StatesWf` (`PolyDecoderWf` sorted `SortedSet<Pt>` buckets and
`2 * ptsNeeded ≤ MAX_MALLOC_REQ`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbWf

open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolynomialDecoder PolyDecoder V1State States StatesResult
  decoderFromPbStateDecode pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (DecoderRecvWf StatesWf)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  decodeDecoderPbPtsVal polyDecoderFromPbVal polyDecoder_fromPb_eq_ok polyDecoderFromPbVal_wf
)

private theorem except_map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {y : β}
    (h : f <$> x = .ok y) : ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

/-- Every `PolyDecoder` decoded by `decoderFromPbStateDecode spqrPolyApi` satisfies
`DecoderRecvWf` (`PolyDecoderWf` and `2 * ptsNeeded ≤ MAX_MALLOC_REQ`). -/
theorem decoderFromPbStateDecode_wf {pb? : Option PolynomialDecoder} {dec : PolyDecoder}
    (h : decoderFromPbStateDecode spqrPolyApi pb? = .ok dec) :
    DecoderRecvWf dec := by
  cases pb? with
  | none => cases h
  | some pb =>
    dsimp only [decoderFromPbStateDecode, spqrPolyApi, pbToProtoPolyDecoder] at h
    rw [polyDecoder_fromPb_eq_ok] at h
    dsimp only [Except.mapError, StatesResult.ofPanic, Bind.bind, Except.bind] at h
    cases hval : polyDecoderFromPbVal
        { ptsNeeded := pb.ptsNeeded, polys := pb.polys, pts := pb.pts,
          isComplete := pb.isComplete } with
    | error _ => rw [hval] at h; cases h
    | ok d =>
      rw [hval] at h
      cases h
      refine ⟨polyDecoderFromPbVal_wf hval, ?_⟩
      unfold polyDecoderFromPbVal at hval
      split at hval
      · cases hval
      · cases hpts : decodeDecoderPbPtsVal pb.pts with
        | error _ => rw [hpts] at hval; cases hval
        | ok _ =>
          rw [hpts] at hval
          cases hval
          dsimp only
          have hlt : pb.ptsNeeded.toNat < 2 ^ 32 := pb.ptsNeeded.isLt
          unfold MAX_MALLOC_REQ
          omega

/-- Every `States` decoded by `States.from_pb spqrPolyApi (spqrAuthApi F)` satisfies `StatesWf`. -/
theorem states_from_pb_wf {F : ShaCompress} {pb : V1State}
    {st : States spqrPolyApi (spqrAuthApi F)}
    (h : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st) :
    StatesWf st := by
  unfold States.from_pb at h
  rcases hpb : pb.innerState with _ | inner <;> rw [hpb] at h
  · cases h
  · cases inner with
    | keysUnsampled _ | keysSampled _ | ct1Received _ | ekReceivedCt1Sampled _ | ct2Sampled _ =>
      rcases except_map_ok h with ⟨_, _, rfl⟩; trivial
    | headerSent s | ekSentCt1Received s | noHeaderReceived s
    | headerReceived s | ct1Sampled s | ct1Acknowledged s =>
      rcases except_map_ok h with ⟨out, hs, rfl⟩
      dsimp +zetaDelta only [StatesWf,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        Bind.bind, Except.bind, pure, Except.pure
      ] at hs ⊢
      repeat (any_goals first | split at hs | cases hs)
      all_goals exact decoderFromPbStateDecode_wf (by assumption)

end LibsignalBinary.Proofs.Spqr.StatesFromPbWf
