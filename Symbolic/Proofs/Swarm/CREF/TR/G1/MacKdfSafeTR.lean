/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
public import Mathlib.Tactic.Basic
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.AttackerKnowledge

/-!
# MAC and KDF Safety Invariant

Defines `TruncInputValidTR`, `KdfInputValidTR`, and `MacKdfSafeTR` by instantiating `SafeCoreBase`,
and derives symbolic MAC and KDF inversion lemmas (`macKdfSafe_tr_trunc8_inv`,
`macKdfSafe_tr_kdfExtract_inv`) together with `parseTrSignalMsg_unpack`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (hmac lit litByte)
open DY.Libsignal.PQXDH (pqxdhLabel)
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

abbrev ReachableTrace (T : ExecTrace) : Prop := T.Reachable DY.Libsignal.Composed.reachability

/-! ## Input validity and `MacKdfSafeTR` -/

@[expose] def TruncInputValidTR (T : ExecTrace) (inp : DY.Bytes) : Prop :=
  inp.AttackerKnows T ∨
  ∃ pqSalt seed myIk peerIk a ns pn m pqMsg, inp = hmac (trMsgKeys pqSalt seed).macKey
    (Concat.concat myIk (Concat.concat peerIk (trHonestWireMsg (dhPk a) ns pn
      (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m) pqMsg)))

@[expose] def IsRatchetOrPqxdhBlock23 (b1 i : DY.Bytes) : Prop :=
  i = Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)) ∨
  i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 2)) ∨
  i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3))

@[expose] def KdfInputValidTR (T : ExecTrace) (s i : DY.Bytes) : Prop :=
  (s.AttackerKnows T ∧ i.AttackerKnows T) ∨
  (i = litByte 0x01 ∧ ∃ j ses pk n rIdx src,
    T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (KdfExtract.kdfExtract s i) rIdx src) j) ∨
  i = litByte 0x02 ∨
  i = Concat.concat (lit "WhisperRatchet") (litByte 1) ∨
  ∃ b1, IsRatchetOrPqxdhBlock23 b1 i

theorem KdfInputValidTR.mono {T T' : ExecTrace} (hle : T ≤ T') {s i : DY.Bytes}
    (h : KdfInputValidTR T s i) : KdfInputValidTR T' s i := by
  rcases h with ⟨hs, hi⟩ | ⟨h01, j, ses, pk, n, rIdx, src, hev⟩ | h02 | hwr1 | hwr2
  · exact .inl ⟨DY.Bytes.AttackerKnows_le _ _ _ hle hs, DY.Bytes.AttackerKnows_le _ _ _ hle hi⟩
  · exact .inr (.inl ⟨h01, j, ses, pk, n, rIdx, src, CompInv.evAt_mono hle hev⟩)
  · exact .inr (.inr (.inl h02))
  · exact .inr (.inr (.inr (.inl hwr1)))
  · exact .inr (.inr (.inr (.inr hwr2)))

theorem TruncInputValidTR.mono {T T' : ExecTrace} (hle : T ≤ T') {inp : DY.Bytes}
    (h : TruncInputValidTR T inp) : TruncInputValidTR T' inp :=
  h.imp (DY.Bytes.AttackerKnows_le inp T T' hle) id

abbrev macKdfSafeTRSpec : SafeSpec where
  PKdf := KdfInputValidTR
  PTrunc := TruncInputValidTR
  kdf_mono hle h := h.mono hle
  trunc_mono hle h := h.mono hle
  kdf_ak hs hi := .inl ⟨hs, hi⟩
  trunc_ak hm := .inl hm

abbrev MacKdfSafeTR : ExecTrace → DY.Bytes → Prop := SafeTerm macKdfSafeTRSpec

theorem macKdfSafeTR_kdfExtract_iff {T : ExecTrace} (s i : DY.Bytes) :
    MacKdfSafeTR T (KdfExtract.kdfExtract s i) ↔ KdfInputValidTR T s i :=
  safeTerm_kdfExtract_iff s i

theorem MacKdfSafeTR.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes}
    (h : MacKdfSafeTR T b) : MacKdfSafeTR T' b :=
  SafeTerm.mono h hle

/-- Construct a `SafeReachSpec` for any `SafeSpec` whose `PKdf` is `KdfInputValidTR`. -/
theorem kdfInputValidTR_reachSpec (S : SafeSpec) (hKdf : S.PKdf = KdfInputValidTR)
    (hDh : S.PDhPk = fun _ _ => True) (hEnc : S.PEncap = fun _ _ => True)
    (hencrypt_mac : EncryptMacObl S) : SafeReachSpec S := by
  have hk : ∀ {T s i}, KdfInputValidTR T s i → SafeTerm S T (KdfExtract.kdfExtract s i) :=
    fun h => .kdfExtract (hKdf ▸ h)
  exact SafeReachSpec.ofKdfRules
    (fun _ _ => hk (.inr (.inr (.inr (.inr ⟨_, .inr (.inr rfl)⟩)))))
    (fun _ _ => hk (.inr (.inr (.inr (.inl rfl)))))
    (fun _ _ => hk (.inr (.inr (.inr (.inr ⟨_, .inl rfl⟩)))))
    (fun _ _ => hk (.inr (.inr (.inr (.inr ⟨_, .inr (.inl rfl)⟩)))))
    (fun _ _ => hk (.inr (.inr (.inl rfl))))
    (fun hev => hk (.inr (.inl ⟨rfl, _, _, _, _, _, _, hev⟩)))
    hencrypt_mac (fun _ _ => hDh ▸ trivial) (fun _ hct => hct ▸ .encap _ (hEnc ▸ trivial))

private theorem macKdfReachSpec : SafeReachSpec macKdfSafeTRSpec :=
  kdfInputValidTR_reachSpec macKdfSafeTRSpec rfl rfl rfl fun _ _ _ _ _ _ _ hwire hmac _ => by
    rw [hmac, hwire]; exact .trunc8 (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)

theorem macKdfSafeTR_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : MacKdfSafeTR T b :=
  safeTerm_of_attackerKnows_reachable macKdfReachSpec hT hAK

theorem kdfInputValidTR_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {s i : DY.Bytes} (h : (KdfExtract.kdfExtract s i).AttackerKnows T) : KdfInputValidTR T s i :=
  (safeTerm_kdfExtract_iff s i).mp (macKdfSafeTR_of_attackerKnows_reachable hT h)

/-! ## Symbolic MAC inversion -/

theorem IsRatchetOrPqxdhBlock23.ne_kdfExtract {b1 s m : DY.Bytes}
    (h : IsRatchetOrPqxdhBlock23 b1 (KdfExtract.kdfExtract s m)) : False := by
  rcases h with h | h | h <;> exact kdfExtract_ne_concat s m _ _ h

theorem IsRatchetOrPqxdhBlock23.ne_literal {b1 : DY.Bytes} {bs : ByteArray}
    (h : IsRatchetOrPqxdhBlock23 b1 (Literal.literalToBytes bs)) : False := by
  rcases h with h | h | h <;> exact concat_ne_literal _ _ bs h.symm

theorem IsRatchetOrPqxdhBlock23.ne_whisperMessageKeys {b1 b1' : DY.Bytes} {n : UInt8}
    (h : IsRatchetOrPqxdhBlock23 b1
      (Concat.concat b1' (Concat.concat (lit "WhisperMessageKeys") (litByte n)))) : False := by
  rcases h with h | h | h
  · exact Ne.symm CompTermAlgebra.lit_whisperRatchet_ne_whisperMessageKeys
      (concat_inj (concat_inj h).2).1
  · exact Ne.symm CompTermAlgebra.pqxdhLabel_ne_whisperMessageKeys (concat_inj (concat_inj h).2).1
  · exact Ne.symm CompTermAlgebra.pqxdhLabel_ne_whisperMessageKeys (concat_inj (concat_inj h).2).1

theorem IsRatchetOrPqxdhBlock23.ne_trWireMsg {b1 l1 l2 : DY.Bytes}
    {x : TrWire.TrWireMsg.SubF DY.Bytes}
    (h : IsRatchetOrPqxdhBlock23 b1 (Concat.concat l1 (Concat.concat l2 x.pack))) : False := by
  rcases h with h | h | h <;> exact trWireMsg_pack_ne_literal x _ (concat_inj (concat_inj h).2).2

theorem parseTrSignalMsg_unpack {t : DY.Bytes} {msg : TRSignalMsg}
    (h : parseTrSignalMsg t = some msg) :
    ∃ x : TrWire.TrWireMsg.SubF DY.Bytes,
      Concat.split t (t.length - Trunc.trunc8Length) = some (msg.wire, msg.mac) ∧
      TrWire.trWireMsgFields? msg.wire = some x ∧ msg.wire = x.pack ∧
      msg.ratchetKey = x.senderRatchetKey ∧ msg.ciphertext = x.ciphertext ∧
      msg.pqRatchet = x.pqRatchet := by
  unfold parseTrSignalMsg at h
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
  rcases h with ⟨⟨wire, mac⟩, hsplit, x, hx, rfl⟩; dsimp only at hx ⊢
  exact ⟨x, hsplit, hx, TrWire.trWireMsg_of_fields? hx, rfl, rfl, rfl⟩

theorem macKdfSafe_tr_trunc8_inv (r₀ : ProtocolSetup) (ms : List Move) (inp₀ : DY.Bytes)
    (hreach : (runTraceMoves r₀ ms).Reachable DY.Libsignal.Composed.reachability)
    (hknows : (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms)) :
    TruncInputValidTR (runTraceMoves r₀ ms) inp₀ :=
  (safeTerm_trunc8_iff inp₀).mp (macKdfSafeTR_of_attackerKnows_reachable hreach hknows)

theorem macKdfSafe_tr_kdfExtract_inv (r₀ : ProtocolSetup) (ms : List Move) (s i : DY.Bytes)
    (hreach : (runTraceMoves r₀ ms).Reachable DY.Libsignal.Composed.reachability)
    (hknows : (KdfExtract.kdfExtract s i).AttackerKnows (runTraceMoves r₀ ms)) :
    KdfInputValidTR (runTraceMoves r₀ ms) s i :=
  kdfInputValidTR_of_attackerKnows_reachable hreach hknows

end Symbolic.Swarm.CREF.TR.G1
