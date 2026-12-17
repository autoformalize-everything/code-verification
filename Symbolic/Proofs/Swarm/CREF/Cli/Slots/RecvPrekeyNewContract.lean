/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
import Symbolic.Proofs.Refinement.LemmasPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateShaHmac
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewModel
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# PQXDH Handshake `acceptKeys` Bridges

Connects an accepting `SignalPqxdh.Model.acceptKeys` evaluation under `ModelAgree` and
`ExternContractsHoldCli` to X25519 base-key canonicality, non-low-order and torsion-free guards,
and byte-level `TR.pqxdhKdfBytes` key derivation.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli.Slots

open DY.Libsignal.TripleRatchet.Refinement (clamp)
open SignalPqxdh.Model (acceptKeys)

cref_open
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalSessionRepr
open CryptoVerification.LibsignalTripleRatchetRepr CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.E2E CryptoVerification.SignalSession
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF PreKeyFields pubBytes secretBytes kyberDecapsBytes)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli ModelAgree)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.Cli

/-! ## Handshake Guards and Base-Key Validity -/

private theorem option_bind_guard (c : Prop) [Decidable c] {α : Type} (f : Unit → Option α) :
    Option.bind (_root_.guard c) f = if c then f () else none := by
  by_cases hc : c <;> simp [_root_.guard, Pure.pure, Alternative.failure, Option.bind, hc]

private theorem ite_none_eq_some_iff {c : Prop} [Decidable c] {α : Type} {x : Option α} {v : α} :
    (if c then x else none) = some v ↔ c ∧ x = some v := by
  by_cases hc : c <;> simp [hc]

theorem rpkNew_acceptKeys_some_guards {P : SignalPqxdh.Primitives}
    {inp : SignalPqxdh.AcceptKeysInput} {dk : SignalPqxdh.DRKey}
    (hacc : acceptKeys P inp = some dk) :
    P.isCanonical inp.hdr.ekAPk = true ∧
      P.x25519 inp.ikBSk inp.hdr.ekAPk ≠ List.replicate 32 0 := by
  unfold acceptKeys at hacc
  simp only [bind, option_bind_guard, ite_none_eq_some_iff] at hacc
  rcases hacc with ⟨_, _, _, _, hcanon, _, hdh2, _⟩
  exact ⟨hcanon, bne_iff_ne.mp hdh2⟩

theorem rpkNew_acceptKeys_baseKey_ok_of_idPriv
    {interp : ExternInterpretation} {P : PEParams} {X : UnreachedPqxdhPrimitives} {r : ProtocolSetup}
    (hhooks : ModelAgree interp P) (hExt : ExternContractsHoldCli interp) (hwf : ProtocolSetupWF r)
    {me : LocalIdentity} {k : ResponderPreKeySecrets} {m : PreKeyMessageFields}
    {dk : SignalPqxdh.DRKey} {p : PreKeyFields}
    (hid : me.idPriv = Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 (secretBytes r 1))
    (hbk_take : p.baseKey.take 33 = djbKey m.baseKey)
    (hacc : acceptKeys (modelPrims X P) (acceptInput P me k m) = some dk) :
    ((p.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((p.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((p.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree ((p.baseKey.take 33).drop 1) := by
  have hsk1_len : (secretBytes r 1).length = 32 := (secretBytes_length_bob hwf).2.1
  have hdh2 : ofU8 ((modelPrims X P).x25519 (acceptInput P me k m).ikBSk
      (acceptInput P me k m).hdr.ekAPk) =
      TR.dhAgreeBytes interp (secretBytes r 1) m.baseKey.toList := by
    change ofU8 ((modelPrims X P).x25519 (vecU8 (keyPairOf P.C me.idPriv).privateKey.bytes)
      (vecU8 m.baseKey)) = _
    rw [hid]; exact x25519_modelPrims_keyPairOf_bytesToVec hhooks X hsk1_len m.baseKey
  obtain ⟨hcanon, hdh2_ne⟩ := rpkNew_acceptKeys_some_guards hacc
  rw [hbk_take]; dsimp only [djbKey, List.drop]
  obtain ⟨hlt, htf⟩ := isCanonical_modelPrims_inv hhooks X m.baseKey hcanon
  have hclamp_len : (clamp (secretBytes r 1)).length = 32 := by simp [clamp, hsk1_len]
  have hlow : DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat) = false := by
    cases hl : DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat)
    · rfl
    · exfalso
      have hz := (hExt.1.x25519_agreement_zero_iff_low_order (clamp (secretBytes r 1))
        m.baseKey.toList hclamp_len m.baseKey.toList_length).mpr hl
      have h := congrArg toU8 (hdh2.trans (by simpa [TR.dhAgreeBytes] using hz))
      rw [toU8_ofU8_id] at h
      exact hdh2_ne (by simpa [toU8] using h)
  exact ⟨m.baseKey.toList_length, hlt, hlow, htf⟩

/-! ## HMAC Length and HKDF Key Derivation Equivalence -/

theorem hmacWith_length_32 (F : HMAC.ShaState → HwBytes → HMAC.ShaState) (k msg : HwBytes) :
    (ByteSpecs.hmacWith F k msg).length = 32 :=
  TR.length_hmacWith F k msg

/-- Byte-level agreement between the root, chain, and PQR keys derived by
`SignalPqxdh.Model.acceptKeys` and `TR.pqxdhKdfBytes`. -/
theorem rpkNew_acceptKeys_eq_pqxdhKdfBytes
    {interp : ExternInterpretation} {P : PEParams} {X : UnreachedPqxdhPrimitives}
    (hhooks : ModelAgree interp P) {inp : SignalPqxdh.AcceptKeysInput} {dk : SignalPqxdh.DRKey}
    {r : ProtocolSetup} {p : PreKeyFields} {ct_wire : HwBytes}
    (hdh1 : ofU8 ((modelPrims X P).x25519 inp.spkBSk inp.hdr.ikAPk) =
      TR.dhAgreeBytes interp (secretBytes r 2) (pubBytes interp (secretBytes r 0)))
    (hdh2 : ofU8 ((modelPrims X P).x25519 inp.ikBSk inp.hdr.ekAPk) =
      TR.dhAgreeBytes interp (secretBytes r 1) (TR.ekBytes p))
    (hdh3 : ofU8 ((modelPrims X P).x25519 inp.spkBSk inp.hdr.ekAPk) =
      TR.dhAgreeBytes interp (secretBytes r 2) (TR.ekBytes p))
    (hopk : (p.preKeyId = none ∧ inp.hdr.opkId? = none ∧ inp.opkBSk? = none) ∨
      (∃ id1 id2 opkSk, p.preKeyId = some id1 ∧ inp.hdr.opkId? = some id2 ∧
        inp.opkBSk? = some opkSk ∧
        ofU8 ((modelPrims X P).x25519 opkSk inp.hdr.ekAPk) =
          TR.dhAgreeBytes interp (secretBytes r 6) (TR.ekBytes p)))
    (hkem : ((modelPrims X P).kemDecaps inp.pqspkBSk inp.hdr.kemCt).map ofU8 =
      some ((kyberDecapsBytes interp r ct_wire).getD []))
    (hacc : acceptKeys (modelPrims X P) inp = some dk) :
    let F := sha256CompressFunction interp
    let ikABytes := pubBytes interp (secretBytes r 0)
    let ikBskBytes := secretBytes r 1
    let spkBytes := secretBytes r 2
    let ek := TR.ekBytes p
    let dh1 := TR.dhAgreeBytes interp spkBytes ikABytes
    let dh2 := TR.dhAgreeBytes interp ikBskBytes ek
    let dh3 := TR.dhAgreeBytes interp spkBytes ek
    let dh4 := p.preKeyId.map (fun _ => TR.dhAgreeBytes interp (secretBytes r 6) ek)
    let ss := (kyberDecapsBytes interp r ct_wire).getD []
    let (rk, ck, pqr) := TR.pqxdhKdfBytes F (TR.pqxdhIkmBytes dh1 dh2 dh3 dh4 ss)
    ofU8 dk.rootKey = rk ∧ ofU8 dk.chainKey = ck ∧ ofU8 dk.pqrKey = pqr ∧
      rk.length = 32 ∧ ck.length = 32 ∧ pqr.length = 32 := by
  intro F ikABytes ikBskBytes spkBytes ek dh1 dh2 dh3 dh4 ss
  let MP := modelPrims X P
  change acceptKeys MP inp = some dk at hacc
  unfold acceptKeys at hacc
  simp only [bind, option_bind_guard, ite_none_eq_some_iff] at hacc
  rcases hacc with ⟨_, _, _, _, _, _, _, _, hacc⟩
  cases hkem_raw : MP.kemDecaps inp.pqspkBSk inp.hdr.kemCt with
  | none =>
    change (MP.kemDecaps inp.pqspkBSk inp.hdr.kemCt).map ofU8 = _ at hkem
    rw [hkem_raw] at hkem; simp at hkem
  | some ssRaw =>
    change (MP.kemDecaps inp.pqspkBSk inp.hdr.kemCt).map ofU8 = _ at hkem
    rw [hkem_raw] at hkem; simp only [Option.map_some, Option.some.injEq] at hkem
    have hsecrets : ∃ dh4?,
        dk = MP.hkdfDerive96 (SignalPqxdh.buildSecrets (MP.x25519 inp.spkBSk inp.hdr.ikAPk)
          (MP.x25519 inp.ikBSk inp.hdr.ekAPk) (MP.x25519 inp.spkBSk inp.hdr.ekAPk) dh4? ssRaw) ∧
        ofU8 (SignalPqxdh.buildSecrets (MP.x25519 inp.spkBSk inp.hdr.ikAPk)
          (MP.x25519 inp.ikBSk inp.hdr.ekAPk) (MP.x25519 inp.spkBSk inp.hdr.ekAPk) dh4? ssRaw) =
          TR.pqxdhIkmBytes dh1 dh2 dh3 dh4 ss := by
      rcases hopk with ⟨hp0, hi0, hs0⟩ | ⟨_, _, opkSk, hp1, hi1, hs1, hdh4_eq⟩
      · simp only [hi0, hs0, hkem_raw, Option.bind, ite_none_eq_some_iff, Option.some.injEq] at hacc
        refine ⟨none, hacc.2.2.symm, ?_⟩
        dsimp only [SignalPqxdh.buildSecrets, TR.pqxdhIkmBytes, dh4, dh1, dh2, dh3, ss,
          ikABytes, ikBskBytes, spkBytes, ek, MP]
        rw [hp0]
        simp only [Option.map_none, ofU8_append, ofU8_f_x25519_eq, hdh1, hdh2, hdh3, hkem,
          List.append_assoc]
      · simp only [hi1, hs1, hkem_raw, Option.bind, ite_none_eq_some_iff, Option.some.injEq] at hacc
        refine ⟨some (MP.x25519 opkSk inp.hdr.ekAPk), hacc.2.2.symm, ?_⟩
        dsimp only [SignalPqxdh.buildSecrets, TR.pqxdhIkmBytes, dh4, dh1, dh2, dh3, ss,
          ikABytes, ikBskBytes, spkBytes, ek, MP]
        rw [hp1]
        simp only [Option.map_some, ofU8_append, ofU8_f_x25519_eq, hdh1, hdh2, hdh3, hdh4_eq, hkem,
          List.append_assoc]
    obtain ⟨dh4?, rfl, hikm⟩ := hsecrets
    obtain ⟨hkdf, hrk, hck, hpqr⟩ := ofU8_hkdfDerive96_modelPrims X P
      (SignalPqxdh.buildSecrets (MP.x25519 inp.spkBSk inp.hdr.ikAPk)
        (MP.x25519 inp.ikBSk inp.hdr.ekAPk) (MP.x25519 inp.spkBSk inp.hdr.ekAPk) dh4? ssRaw)
    rw [hikm, hhooks.1] at hkdf
    have h1 := congrArg Prod.fst hkdf
    have h2 := congrArg (fun t => t.2.1) hkdf
    have h3 := congrArg (fun t => t.2.2) hkdf
    exact ⟨h1, h2, h3, TR.length_hmacWith F _ _, TR.length_hmacWith F _ _, TR.length_hmacWith F _ _⟩

end Symbolic.Swarm.CREF.Cli.Slots
