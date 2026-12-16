/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
import Computational.Proofs.ReductionDsl.AtomicTablesHonest

/-!
# Honesty Verification for `AtomicOps`

Re-exports `SampSizeHonest` and unit-domain properties for `atomicBaseSamplers` and
`atomicSamplers`, plus `OpsSizeHonest` for all `atomic*Ops` sub-tables and composed bundles.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open ReductionDsl (B OpsSizeHonest PB SampSizeHonest atomicAdapterOps atomicBaseSamplers
  atomicCurveCheckOps atomicE2EOps atomicFig8Ops atomicFsOps atomicGroupOps atomicPqxdhOps
  atomicPtDecOps atomicPtEncOps atomicPureOps atomicSamplers atomicSessionOps
  atomicSpqrKemOps atomicSymOps bits joinSpqrPrev splitSpqrPrev)

namespace Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest

/-! ## Re-exported size-honesty lemmas (canonical proofs in `AtomicTablesHonest`) -/

theorem blocks_pbytes_le_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (x : SignalPqxdh.Bytes) (M : ℕ) :
    ReductionDsl.AtomicSort.blocks ℓ Pt (.pbytes w) x ≤ M ↔ x.length ≤ M * w :=
  ReductionDsl.blocks_pbytes_le_iff ℓ Pt w x M

theorem fits_pbytes_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (M : ℕ) (x : SignalPqxdh.Bytes) :
    (PB (ℓ := ℓ) (Pt := Pt) w).Fits M x ↔ x.length ≤ M * w :=
  ReductionDsl.fits_pbytes_iff ℓ Pt w M x

theorem blocks_bytes_le_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (x : Bytes) (M : ℕ) :
    ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes w) x ≤ M ↔ x.length ≤ M * w :=
  ReductionDsl.blocks_bytes_le_iff ℓ Pt w x M

theorem fits_bytes_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (M : ℕ) (x : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) w).Fits M x ↔ x.length ≤ M * w :=
  ReductionDsl.fits_bytes_iff ℓ Pt w M x

theorem pbVarint_length_le_bits (n : ℕ) : (SignalPqxdh.pbVarint n).length ≤ bits n + 1 :=
  ReductionDsl.pbVarint_length_le_bits n

theorem splitSpqrPrev_fst_length_le :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).1.length ≤ fuel :=
  ReductionDsl.splitSpqrPrev_fst_length_le

theorem splitSpqrPrev_snd_length_le :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).2.length ≤ 35 :=
  ReductionDsl.splitSpqrPrev_snd_length_le

theorem splitSpqrPrev_fst_length_le_div36 :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).1.length ≤ bs.length / 36 :=
  ReductionDsl.splitSpqrPrev_fst_length_le_div36

theorem joinSpqrPrev_length_le (entries : List (BitVec 32 × BitVec 256)) (tail : Bytes) :
    (joinSpqrPrev entries tail).length ≤ 36 * entries.length + 35 :=
  ReductionDsl.joinSpqrPrev_length_le entries tail

@[simp] theorem atomicBaseSamplers_sDom_eq_unit (ℓ : ℕ) (Pt : Type)
    (s : (atomicBaseSamplers ℓ Pt).Samp) :
    (atomicBaseSamplers ℓ Pt).sDom s = .unit := rfl

theorem atomicBaseSamplers_sizeHonest (ℓ : ℕ) (Pt : Type) :
    SampSizeHonest (atomicBaseSamplers ℓ Pt) :=
  ReductionDsl.atomicBaseSamplers_sizeHonest ℓ Pt

@[simp] theorem atomicSamplers_sDom_eq_unit (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    (s : (atomicSamplers ℓ Pt).Samp) :
    (atomicSamplers ℓ Pt).sDom s = .unit := rfl

theorem atomicSamplers_sizeHonest (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    SampSizeHonest (atomicSamplers ℓ Pt) :=
  ReductionDsl.atomicSamplers_sizeHonest ℓ Pt

theorem atomicPureOps_sizeHonest (ℓ : ℕ) (Pt : Type) : OpsSizeHonest (atomicPureOps ℓ Pt) :=
  ReductionDsl.atomicPureOps_sizeHonest ℓ Pt

theorem atomicCurveCheckOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicCurveCheckOps ℓ decT encT) :=
  ReductionDsl.atomicCurveCheckOps_sizeHonest ℓ decT encT

theorem atomicPtEncOps_sizeHonest (ℓ : ℕ) {Pt : Type} (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicPtEncOps ℓ encT) :=
  ReductionDsl.atomicPtEncOps_sizeHonest ℓ encT

theorem atomicPtDecOps_sizeHonest (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) :
    OpsSizeHonest (atomicPtDecOps ℓ decT) :=
  ReductionDsl.atomicPtDecOps_sizeHonest ℓ decT

theorem atomicSymOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto) :
    OpsSizeHonest (atomicSymOps ℓ Pt C) :=
  ReductionDsl.atomicSymOps_sizeHonest ℓ Pt C

theorem atomicGroupOps_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt := 0) :
    OpsSizeHonest (atomicGroupOps ℓ Pt C Dh encPt lam) :=
  ReductionDsl.atomicGroupOps_sizeHonest ℓ Pt C Dh encPt lam

theorem atomicSpqrKemOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) :
    OpsSizeHonest (atomicSpqrKemOps ℓ Pt C K) :=
  ReductionDsl.atomicSpqrKemOps_sizeHonest ℓ Pt C K

theorem atomicPqxdhOps_sizeHonest (ℓ : ℕ) (Pt : Type) (P : SignalPqxdh.Primitives) :
    OpsSizeHonest (atomicPqxdhOps ℓ Pt P) :=
  ReductionDsl.atomicPqxdhOps_sizeHonest ℓ Pt P

theorem atomicAdapterOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicAdapterOps ℓ decT encT) :=
  ReductionDsl.atomicAdapterOps_sizeHonest ℓ decT encT

theorem atomicFsOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicFsOps ℓ Pt C encT) :=
  ReductionDsl.atomicFsOps_sizeHonest ℓ Pt C encT

theorem atomicFig8Ops_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt := 0) :
    OpsSizeHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) :=
  ReductionDsl.atomicFig8Ops_sizeHonest ℓ Pt C Dh encPt encT lam

/-- Size honesty of the session-layer operation bundle `atomicSessionOps`. -/
theorem atomicSessionOps_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt := 0) :
    OpsSizeHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  ReductionDsl.atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam

/-- Size honesty of the end-to-end operation bundle `atomicE2EOps`. -/
theorem atomicE2EOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicE2EOps ℓ P C K decT encT) :=
  ReductionDsl.atomicE2EOps_sizeHonest ℓ P C K decT encT

end Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
