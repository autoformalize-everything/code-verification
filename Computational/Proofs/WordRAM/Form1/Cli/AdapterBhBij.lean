/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM -- proof-setup: allow-public-import (BhG in API)
public import Computational.Proofs.LegacySpec.Game.StatementBinaryHarnessCore -- proof-setup: allow-public-import (e2eBhAdapterIface in API)
public import Computational.Proofs.ReductionDsl.OpQueryWire -- proof-setup: allow-public-import (WireBij in API)

/-!
# Concrete `WireBij` for `e2eBhAdapterIface` onto `BhG` (SC6)
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open CryptoVerification.E2E (BHDRCtlQuery bhCtlUnStart e2eBhAdapterIface)
open CryptoVerification.E2E.RAM (BhG)
open CryptoGames (Party)
open CryptoGames.SM (RecvResult)
open CryptoGames.CBC (Plain)
open _root_.ReductionDsl (E2EAdapterTag atomicSig bundleT bundleV bundleOfV hdrT hdrV hdrOfV
  drKeyT drKeyV drKeyOfV sidT sidV sidOfV keyIndQT keyIndQenc keyIndQdec keyIndRT keyIndRenc
  keyIndRdec boolToParty partyToBool recvResultT recvResultEnc recvResultDec)

namespace Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij

section RoundTrips
variable {ℓ : ℕ} {Pt : Type} {S : SignalPqxdh.Setup}

theorem bundleV_bundleOfV (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote) :
    bundleV (ℓ := ℓ) (Pt := Pt) (bundleOfV (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨_, _, _, _, _, _, _, _⟩; rfl

theorem bundleOfV_bundleV (b : SignalPqxdh.PreKeyBundleInput) :
    bundleOfV (ℓ := ℓ) (Pt := Pt) (bundleV (ℓ := ℓ) (Pt := Pt) b) = b := by cases b; rfl

theorem hdrV_hdrOfV (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    hdrV (ℓ := ℓ) (Pt := Pt) (hdrOfV (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨_, _, _, _, _, _⟩; rfl

theorem hdrOfV_hdrV (h : SignalPqxdh.HandshakeHdr) :
    hdrOfV (ℓ := ℓ) (Pt := Pt) (hdrV (ℓ := ℓ) (Pt := Pt) h) = h := by cases h; rfl

theorem drKeyV_drKeyOfV (v : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) :
    drKeyV (ℓ := ℓ) (Pt := Pt) (drKeyOfV (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨_, _, _⟩; rfl

theorem drKeyOfV_drKeyV (k : SignalPqxdh.DRKey) :
    drKeyOfV (ℓ := ℓ) (Pt := Pt) (drKeyV (ℓ := ℓ) (Pt := Pt) k) = k := by cases k; rfl

theorem sidV_sidOfV (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    sidV (ℓ := ℓ) (Pt := Pt) (sidOfV (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

theorem sidOfV_sidV (s : SignalPqxdh.SessionId S) :
    sidOfV (ℓ := ℓ) (Pt := Pt) (sidV (ℓ := ℓ) (Pt := Pt) s) = s := by cases s <;> rfl

theorem keyIndQenc_keyIndQdec (v : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    keyIndQenc (ℓ := ℓ) (Pt := Pt) (keyIndQdec (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ | ⟨k, j, o, h⟩ |
      ⟨k, j, l, h⟩ | sid | sec | ⟨⟩ | sid | sk | ⟨u, j⟩ <;>
    simp only [keyIndQdec, keyIndQenc, bundleV_bundleOfV, hdrV_hdrOfV, sidV_sidOfV]

theorem keyIndQdec_keyIndQenc (q : SignalPqxdh.KeyIndQuery S) :
    keyIndQdec (ℓ := ℓ) (Pt := Pt) (keyIndQenc (ℓ := ℓ) (Pt := Pt) q) = q := by
  cases q <;> simp only [keyIndQenc, keyIndQdec, bundleOfV_bundleV, hdrOfV_hdrV, sidOfV_sidV]

theorem keyIndRenc_keyIndRdec (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    keyIndRenc (ℓ := ℓ) (Pt := Pt) (keyIndRdec (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨⟩ | ⟨ik, s⟩ | pk | ⟨ik, s⟩ | b | h | ⟨dk, h⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk <;>
    simp only [keyIndRdec, keyIndRenc, bundleV_bundleOfV, hdrV_hdrOfV, drKeyV_drKeyOfV]

theorem keyIndRdec_keyIndRenc (r : SignalPqxdh.KeyIndResponse) :
    keyIndRdec (ℓ := ℓ) (Pt := Pt) (keyIndRenc (ℓ := ℓ) (Pt := Pt) r) = r := by
  cases r <;> simp only [keyIndRenc, keyIndRdec, bundleOfV_bundleV, hdrOfV_hdrV, drKeyOfV_drKeyV]

theorem partyToBool_boolToParty (b : Bool) : partyToBool (boolToParty b) = b := by cases b <;> rfl
theorem boolToParty_partyToBool (p : Party) : boolToParty (partyToBool p) = p := by cases p <;> rfl

theorem recvResultEnc_recvResultDec (v : (recvResultT (ℓ := ℓ) (Pt := Pt)).denote) :
    recvResultEnc (Pt := Pt) (recvResultDec (Pt := Pt) v) = v := by
  rcases v with ⟨⟩ | ⟨t, i, m⟩ <;> rfl

theorem recvResultDec_recvResultEnc (r : RecvResult (Plain ℓ)) :
    recvResultDec (Pt := Pt) (recvResultEnc (Pt := Pt) r) = r := by cases r <;> rfl

end RoundTrips

section Bij
variable (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)

/-- Query renaming of `e2eBhAdapterIface` into `BhG S ℓ`. -/
@[expose] def bhAdapterToQ :
    (g : (e2eBhAdapterIface S ℓ Pt).Tag) → ((e2eBhAdapterIface S ℓ Pt).dom g).denote →
      (BhG S ℓ).Domain
  | .ki, kq => .inl (.inl (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq))
  | .ctl, sid => .inl (.inr (BHDRCtlQuery.startDR (sidOfV (ℓ := ℓ) (Pt := Pt) sid)))
  | .tr, (i, (p, (m, r))) => .inr ⟨i, .inl (.inl (.inl (.inl (boolToParty p, m, r))))⟩
  | .ch, (i, (p, (m0, (m1, r)))) => .inr ⟨i, .inl (.inl (.inl (.inr (boolToParty p, m0, m1, r))))⟩
  | .dl, (i, (p, c)) => .inr ⟨i, .inl (.inl (.inr (boolToParty p, c)))⟩
  | .ij, (i, (p, c)) => .inr ⟨i, .inl (.inr (boolToParty p, c))⟩
  | .cr, (i, p) => .inr ⟨i, .inr (boolToParty p)⟩

/-- Inverse query renaming from `BhG S ℓ` to `e2eBhAdapterIface`. -/
@[expose] def bhAdapterOfQ :
    (BhG S ℓ).Domain →
      Σ g : (e2eBhAdapterIface S ℓ Pt).Tag, ((e2eBhAdapterIface S ℓ Pt).dom g).denote
  | .inl (.inl kq) => ⟨.ki, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq⟩
  | .inl (.inr (.startDR sid)) => ⟨.ctl, sidV (ℓ := ℓ) (Pt := Pt) sid⟩
  | .inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩ => ⟨.tr, (i, (partyToBool p, (m, r)))⟩
  | .inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩ =>
      ⟨.ch, (i, (partyToBool p, (m0, (m1, r))))⟩
  | .inr ⟨i, .inl (.inl (.inr (p, c)))⟩ => ⟨.dl, (i, (partyToBool p, c))⟩
  | .inr ⟨i, .inl (.inr (p, c))⟩ => ⟨.ij, (i, (partyToBool p, c))⟩
  | .inr ⟨i, .inr p⟩ => ⟨.cr, (i, partyToBool p)⟩

/-- Answer decoding of `e2eBhAdapterIface`. -/
@[expose] def bhAdapterAnsBack :
    (g : (e2eBhAdapterIface S ℓ Pt).Tag) → (x : ((e2eBhAdapterIface S ℓ Pt).dom g).denote) →
      (BhG S ℓ) (bhAdapterToQ S ℓ Pt g x) → ((e2eBhAdapterIface S ℓ Pt).cod g).denote
  | .ki, _, r => keyIndRenc (ℓ := ℓ) (Pt := Pt) r
  | .dl, _, r | .ij, _, r => r.map (recvResultEnc (Pt := Pt))
  | .ctl, _, r | .tr, _, r | .ch, _, r | .cr, _, r => r

/-- Answer encoding of `e2eBhAdapterIface`. -/
@[expose] def bhAdapterAnsFwd :
    (g : (e2eBhAdapterIface S ℓ Pt).Tag) → (x : ((e2eBhAdapterIface S ℓ Pt).dom g).denote) →
      ((e2eBhAdapterIface S ℓ Pt).cod g).denote → (BhG S ℓ) (bhAdapterToQ S ℓ Pt g x)
  | .ki, _, r => keyIndRdec (ℓ := ℓ) (Pt := Pt) r
  | .dl, _, r | .ij, _, r => r.map (recvResultDec (Pt := Pt))
  | .ctl, _, r | .tr, _, r | .ch, _, r | .cr, _, r => r

/-- **Two-sided `WireBij` of `e2eBhAdapterIface` onto `BhG S ℓ`.** -/
@[expose] def bhAdapterWireBij : WireBij (BhG S ℓ) (e2eBhAdapterIface S ℓ Pt) where
  toQ := bhAdapterToQ S ℓ Pt
  enc_eq := by rintro (_ | _ | _ | _ | _ | _ | _) x <;> rfl
  ofQ := bhAdapterOfQ S ℓ Pt
  ofQ_toQ := by
    rintro (_ | _ | _ | _ | _ | _ | _) x
    · exact congrArg (Sigma.mk _) (keyIndQenc_keyIndQdec x)
    · exact congrArg (Sigma.mk _) (sidV_sidOfV x)
    · rcases x with ⟨i, p, m, r⟩; simp only [bhAdapterToQ, bhAdapterOfQ, partyToBool_boolToParty]
    · rcases x with ⟨i, p, m0, m1, r⟩; simp only [bhAdapterToQ, bhAdapterOfQ, partyToBool_boolToParty]
    · rcases x with ⟨i, p, c⟩; simp only [bhAdapterToQ, bhAdapterOfQ, partyToBool_boolToParty]
    · rcases x with ⟨i, p, c⟩; simp only [bhAdapterToQ, bhAdapterOfQ, partyToBool_boolToParty]
    · rcases x with ⟨i, p⟩; simp only [bhAdapterToQ, bhAdapterOfQ, partyToBool_boolToParty]
  toQ_ofQ := by
    rintro ((kq | ⟨sid⟩) | ⟨i, sq⟩)
    · simp only [bhAdapterOfQ, bhAdapterToQ, keyIndQdec_keyIndQenc]
    · simp only [bhAdapterOfQ, bhAdapterToQ, sidOfV_sidV]
    · rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p <;>
        simp only [bhAdapterOfQ, bhAdapterToQ, boolToParty_partyToBool]
  ansBack := bhAdapterAnsBack S ℓ Pt
  dec_heq := by rintro (_ | _ | _ | _ | _ | _ | _) x <;> exact HEq.rfl
  ansFwd := bhAdapterAnsFwd S ℓ Pt
  back_fwd := by
    rintro (_ | _ | _ | _ | _ | _ | _) x b <;>
      first | exact keyIndRenc_keyIndRdec b | rfl
            | (cases b with | none => rfl | some v => exact congrArg some (recvResultEnc_recvResultDec v))
  fwd_back := by
    rintro (_ | _ | _ | _ | _ | _ | _) x a <;>
      first | exact keyIndRdec_keyIndRenc a | rfl
            | (cases a with | none => rfl | some v => exact congrArg some (recvResultDec_recvResultEnc v))

/-- `e2eBhAdapterIface` forwards uniform coins verbatim. -/
theorem bhAdapter_fwdU (u : ℕ) :
    (e2eBhAdapterIface S ℓ Pt).fwdU u =
      (liftM ((unifSpec + BhG S ℓ).query (.inl u)) :
        OracleComp (unifSpec + BhG S ℓ) (unifSpec.Range u)) := rfl

end Bij
end Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij
