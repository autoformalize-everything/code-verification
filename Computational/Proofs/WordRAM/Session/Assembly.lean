/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AdvTransfer  -- proof-setup: allow-public-import re-exports MapsCongr/DslMaps/v1SessionRedsHaltedClamped for SessionRAMLink
public import Computational.Proofs.WordRAM.Form1.SessionMapsCaps  -- proof-setup: allow-public-import SessionMapsCaps proof for sessionSecureRAM_of_link
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import SessionRAMFamily/SessionRAMRedsOK/SessionSecureRAM appear in public signatures
import Computational.Proofs.WordRAM.Session.ToMapsCongr

/-!
# Named link bundles for word-RAM Session assembly (`SessionRAMLink` / `SessionRAMLinkW`)

Packages the resource, congruence, agreement, class-preservation, `refuseCorrB0`-closure, and
adversary-membership link obligations between a compiled `SessionRAMFamily` and
`v1SessionRedsHaltedClamped`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (Bytes SessAdv v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (SessionRAMFamily SessionRAMRedsOK sessionRAMTimeMax)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (AllGameQueriesFit BitCodec RAMWidthOK)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes SessAgree SessAgreeW SessCongrW
  SessPres WFits wireGameFit)

namespace Computational.Proofs.WordRAM.Session.Assembly

/-- Named link obligations between a word-RAM Session family `D` and `v1SessionRedsHaltedClamped`
relative to adversary classes `Kc qep q`. -/
structure SessionRAMLink {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (ℓ w n : ℕ) (D : SessionRAMFamily Pt)
    (Kc : ℕ → ℕ → Classes Pt ℓ) : Prop where
  ok : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ), RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionRAMRedsOK Pt ℓ w n qep q (D C K idA idB Dh encPt encT decT lam qep q)
  agree : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessAgree (Kc qep q) qep q
        ((D C K idA idB Dh encPt encT decT 0 qep q).toMaps (Pt := Pt) (ℓ := ℓ)
          ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  pres : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    SessPres (Kc qep q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  refuse : ∀ (qep q : ℕ) X, (Kc qep q).sess X → (Kc qep q).sess (refuseCorrB0 X)
  adv : ∀ (qep q : ℕ) (X : SessAdv ℓ),
    MakesAtMostQueries X q → AllGameQueriesFit n X → (Kc qep q).sess X

/-- `WF`-indexed named link obligations (`w = 64` compatible) relative to answer-fit invariants
`WF C qep q : WFits Pt ℓ` and adversary classes `Kc qep q`. -/
structure SessionRAMLinkW {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (ℓ w n : ℕ) (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (D : SessionRAMFamily Pt)
    (Kc : ℕ → ℕ → Classes Pt ℓ) : Prop where
  ok : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ), RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionRAMRedsOK Pt ℓ w n qep q (D C K idA idB Dh encPt encT decT lam qep q)
  wire : ∀ (C : Crypto) (qep q : ℕ) t y,
    wireGameFit (lWire C protoSignalCodec ℓ) t y → (WF C qep q).wire t y
  congr : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessCongrW (WF C qep q) (Kc qep q) qep q
        ((D C K idA idB Dh encPt encT decT 0 qep q).toMaps (Pt := Pt) (ℓ := ℓ)
          ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
  agree : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessAgreeW (WF C qep q) (Kc qep q) qep q
        ((D C K idA idB Dh encPt encT decT 0 qep q).toMaps (Pt := Pt) (ℓ := ℓ)
          ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  pres : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    SessPres (Kc qep q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  refuse : ∀ (qep q : ℕ) X, (Kc qep q).sess X → (Kc qep q).sess (refuseCorrB0 X)
  adv : ∀ (qep q : ℕ) (X : SessAdv ℓ),
    MakesAtMostQueries X q → AllGameQueriesFit n X → (Kc qep q).sess X

end Computational.Proofs.WordRAM.Session.Assembly
