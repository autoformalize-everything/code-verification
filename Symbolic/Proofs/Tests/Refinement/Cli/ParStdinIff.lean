/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.Statement

/-!
# Equivalence of `StdinBounded` and its Pre-Key-Only Variant

Compares `StdinBounded` with the variant omitting the raw `c.stdin.length < 2 ^ 32` guard on
`.recv`: proves the unconditional forward implication (`stdinBounded_imp_p3`), definitional
equivalence on `.init` and `.send`, and equivalence across all whisper and canonical pre-key
`.recv` inputs (`stdinBounded_iff_p3`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Refinement.Cli.ParStdinIff

open DY DY.Comparse
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyProto)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoVerification.SignalSession (Address)
open CryptoVerification.LibsignalProtoCodec (WireType encodeBytesField encodeKey encodeUint32Field
  encodeVarint encodeVarintAux)

private theorem encodeVarintAux_length_le : ∀ (n : Nat) (v : BitVec 64), (encodeVarintAux n v).length ≤ n
  | 0, _ => by simp [encodeVarintAux]
  | k + 1, v => by
    unfold encodeVarintAux; split
    · simp
    · simp only [List.length_cons]; have := encodeVarintAux_length_le k (v >>> 7); omega

private theorem preKeyWire_typed_length_le (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes)
    (hik : ik.length = 32) (hek : ek.length = 32) (hct : ct.length = 1568) :
    (preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg).length ≤ msg.length + 1797 := by
  have hu : ∀ tag opt, (encodeUint32Field tag opt).length ≤ 20 := fun tag opt => by
    cases opt with
    | none => simp [encodeUint32Field]
    | some v =>
      unfold encodeUint32Field encodeKey encodeVarint; simp only [List.length_append]
      have := encodeVarintAux_length_le 10 (BitVec.ofNat 64 (tag * 8 + WireType.varint.toNat))
      have := encodeVarintAux_length_le 10 (v.zeroExtend 64); omega
  have hb : ∀ tag (bs : List (BitVec 8)), (encodeBytesField tag (some bs)).length ≤ 20 + bs.length :=
    fun tag bs => by
      unfold encodeBytesField encodeKey encodeVarint; simp only [List.length_append]
      have := encodeVarintAux_length_le 10 (BitVec.ofNat 64 (tag * 8 + WireType.lengthDelimited.toNat))
      have := encodeVarintAux_length_le 10 (BitVec.ofNat 64 bs.length); omega
  unfold preKeyWire PreKeyProto.encode; simp only [List.length_cons, List.length_append]
  have := hu 1 preKeyId; have := hb 2 (ecKey ek); have := hb 3 (ecKey ik); have := hb 4 msg
  have := hu 5 (some regId); have := hu 6 (some spkId); have := hu 7 (some kpkId); have := hb 8 (kyberKey ct)
  simp only [ecKey, kyberKey, List.length_cons] at *; omega

abbrev StdinBoundedP3 (c : CliCall) : Prop :=
  match c.cmd with
  | .keygen _ _ | .init _ _ => True
  | .send _ => c.stdin.length < 2 ^ 32
  | .recv _ =>
    (∀ body, c.stdin = wireWhisperTag :: body → body.length < 2 ^ 32) ∧
    (∀ q, parsePreKeyWire c.stdin = some q → q.message.length + 2048 < 2 ^ 32) ∧
    (∀ (preKeyId : Option (BitVec 32)) (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes),
      ik.length = 32 → ek.length = 32 → ct.length = 1568 →
      c.stdin = preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg → msg.length + 2048 < 2 ^ 32)

/-- `StdinBounded` unconditionally implies the `.recv` payload-only bound predicate. -/
theorem stdinBounded_imp_p3 : ∀ c, StdinBounded c → StdinBoundedP3 c := fun c h => by
  unfold StdinBounded at h; unfold StdinBoundedP3; cases hc : c.cmd <;> simp only [hc] at h ⊢
  · exact h
  · exact ⟨h.1, h.2.2.1, h.2.2.2⟩

theorem stdinBounded_iff_p3_init (c : CliCall) (peer : Address) (dir : String)
    (hc : c.cmd = .init peer dir) : StdinBounded c ↔ StdinBoundedP3 c := by
  simp [StdinBounded, StdinBoundedP3, hc]

theorem stdinBounded_iff_p3_send (c : CliCall) (peer : Address)
    (hc : c.cmd = .send peer) : StdinBounded c ↔ StdinBoundedP3 c := by
  simp [StdinBounded, StdinBoundedP3, hc]

/-- Equivalence of `StdinBounded` and the payload-only bound predicate on `.init`, `.send`,
and whisper or canonical pre-key `.recv` calls. -/
theorem stdinBounded_iff_p3 : ∀ c,
    (match c.cmd with
    | .keygen _ _ | .init _ _ | .send _ => True
    | .recv _ =>
      (∃ body, c.stdin = wireWhisperTag :: body) ∨
      (∃ (preKeyId : Option (BitVec 32)) (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes),
        ik.length = 32 ∧ ek.length = 32 ∧ ct.length = 1568 ∧
        c.stdin = preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg)) →
    (StdinBounded c ↔ StdinBoundedP3 c) := fun c => by
  unfold StdinBounded StdinBoundedP3; cases c.cmd with
  | keygen _ _ | init _ _ | send _ => intro _; exact Iff.rfl
  | recv _ =>
    dsimp only; intro hdom
    refine ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩, fun hp3 => ⟨hp3.1, fun hnotw => ?_, hp3.2.1, hp3.2.2⟩⟩
    rcases hdom with ⟨body, hst⟩ | ⟨preKeyId, spkId, kpkId, regId, ik, ek, ct, msg, hik, hek, hct, hst⟩
    · exact absurd (by simp [hst]) hnotw
    · have := hp3.2.2 preKeyId spkId kpkId regId ik ek ct msg hik hek hct hst
      have := preKeyWire_typed_length_le preKeyId spkId kpkId regId ik ek ct msg hik hek hct
      rw [hst]; omega

end Symbolic.Proofs.Tests.Refinement.Cli.ParStdinIff
