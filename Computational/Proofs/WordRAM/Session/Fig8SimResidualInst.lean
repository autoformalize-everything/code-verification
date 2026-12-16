/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8RedParamsInst and concrete QC parameters appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessionClassesAbs, sharedWF_f8, and sharedWF_fs appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsSimCertOfPkg and fsCertAns appear in exposed bodies and signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka  -- proof-setup: allow-public-import ckaCertAns, prngCertAns, ckaSimCertOfPkg, prngSimCertOfPkg appear in signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import SessAdvUnliftSimHoles and Fig8UnliftSimHoles appear in signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap and sessOpAnsCap appear in the signature of fig8CertAns
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fig8SmWireBij and friends appear in signatures
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs

/-!
# `Fig8G` / `fig8SmIface` certificate answer predicate & default well-formedness (`Session/Fig8SimResidualInst`)

**Not trusted.** Exports `sharedWF_f8_default` and `fig8CertAns` (along with the transitive
`public import` re-exports used by downstream Figure-8 simulation modules).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec OracleRangeCodec)
open ReductionDsl (fig8SmIface)

namespace Computational.Proofs.WordRAM.Session.Fig8SimResidualInst

open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8ChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap sharedWF_f8 sharedWF_f8_dflt)

/-- `default` (`none`) on `Fig8G Pt ℓ` coincides with `OracleRangeCodec.dflt t` and satisfies
`sharedWF_f8`. -/
theorem sharedWF_f8_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    sharedWF_f8 Pt ℓ w n q t default := by
  have heq : (default : (Fig8G Pt ℓ).Range t) = OracleRangeCodec.dflt (G := Fig8G Pt ℓ) t := by
    rcases t with ((((_ | _) | _) | _) | _) <;> rfl
  rw [heq]
  exact sharedWF_f8_dflt ℓ w n q t

/-- The `Fig8G` answer predicate used by the `challSim` / `privRedB` certificates
(`fig8ChalAnsA_opCap` at `sessOpAnsCap ℓ`). -/
@[expose] def fig8CertAns {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w n q : ℕ) :
    AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat

end Computational.Proofs.WordRAM.Session.Fig8SimResidualInst
