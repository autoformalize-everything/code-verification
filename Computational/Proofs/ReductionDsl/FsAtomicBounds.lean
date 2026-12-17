/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicBoundsSaltWire
public import Computational.Proofs.ReductionDsl.FsAtomicBundles -- proof-setup: allow-public-import

/-!
# Cost, query, and `fsCostedBounds` certificates

Re-exports `FsAtomicBoundsBase`, `FsAtomicBoundsStage`, and `FsAtomicBoundsSaltWire`, and
assembles `fsCostedRedsInst_bounds`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.FsAtomicBounds

open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey SignalMessageProtoCodec
  maxForwardJumps)
open _root_.CryptoVerification.LibsignalSession (fsCostedBounds)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)

section WireAndInstBounds

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

theorem fsCostedRedsInst_bounds (qR qep : ℕ) :
    fsCostedBounds qR qep (fsCostedRedsInst (Pt := Pt) C codec ℓ encT idOf qR) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ :=
    fsCostedRedsBoundedWitness_bounds (Pt := Pt) C codec ℓ encT idOf qR qep
  refine ⟨?_, fun j hj => ?_, fun la => ?_, fun j hj => ?_, ?_, fun j hj => ?_, ?_,
    fun j hj => ?_, fun la => ?_⟩
  · dsimp only [fsCostedRedsInst]; by_cases h : ℓ < 10 ^ 6
    · simp only [h, ↓reduceIte]; exact fsPubRedAtomic_bounds C ℓ encT h qR qep
    · simp only [h, ↓reduceIte]; exact hb1
  · dsimp only [fsCostedRedsInst, guardTwoStageRed]
    by_cases h : ℓ < 10 ^ 6 ∧ CryptoGames.FSAEAD.Thm5.slotToHybridHopIndex qR j ≤ 2 * (qR + maxForwardJumps + 1)
    · simp only [h, and_self, ↓reduceIte]; exact fsPrgRedZeroAtomic_bounds C ℓ encT idOf h.1 qR qep _ h.2
    · simp only [h, ↓reduceIte]; exact hb2 j hj
  · dsimp only [fsCostedRedsInst, guardTwoStageRed]; by_cases h : ℓ < 10 ^ 6
    · simp only [h, ↓reduceIte]; exact fsMultiRedAtomic_bounds C ℓ encT idOf h qR qep la
    · simp only [h, ↓reduceIte]; exact hb3 la
  · dsimp only [fsCostedRedsInst]
    by_cases h : ℓ < 10 ^ 6 ∧ CryptoGames.FSAEAD.Thm5.slotToHybridHopIndex qR j ≤ 2 * (qR + maxForwardJumps + 1)
    · simp only [h, and_self, ↓reduceIte]; exact fsSlotSaltRedAtomic_bounds C ℓ encT idOf h.1 qR qep _ h.2
    · simp only [h, ↓reduceIte]; exact hb4 j hj
  · dsimp only [fsCostedRedsInst]; by_cases h : ℓ < 10 ^ 6
    · simp only [h, ↓reduceIte]; exact fsLSaltRedAtomic_bounds C ℓ encT idOf h qR qep
    · simp only [h, ↓reduceIte]; exact hb5
  · dsimp only [fsCostedRedsInst]
    by_cases h : ℓ < 10 ^ 6 ∧ CryptoGames.FSAEAD.Thm5.slotToHybridHopIndex qR j ≤ 2 * (qR + maxForwardJumps + 1)
    · simp only [h, and_self, ↓reduceIte]; exact fsSlotWireRedAtomic_bounds C ℓ encT idOf h.1 qR qep _ h.2
    · simp only [h, ↓reduceIte]; exact hb6 j hj
  · dsimp only [fsCostedRedsInst]; by_cases h : ℓ < 10 ^ 6
    · simp only [h, ↓reduceIte]; exact fsLWireRedAtomic_bounds C ℓ encT idOf h qR qep
    · simp only [h, ↓reduceIte]; exact hb7
  · dsimp only [fsCostedRedsInst, guardTwoStageRed]
    by_cases h : ℓ < 10 ^ 6 ∧ CryptoGames.FSAEAD.Thm5.slotToHybridHopIndex qR j ≤ 2 * (qR + maxForwardJumps + 1)
    · simp only [h, and_self, ↓reduceIte]; exact fsPrgRedAuthAtomic_bounds C ℓ encT idOf h.1 qR qep _ h.2
    · simp only [h, ↓reduceIte]; exact hb8 j hj
  · dsimp only [fsCostedRedsInst, guardTwoStageRed]; by_cases h : ℓ < 10 ^ 6
    · simp only [h, ↓reduceIte]; exact fsMultiRedAuthAtomic_bounds C ℓ encT idOf h qR qep la
    · simp only [h, ↓reduceIte]; exact hb9 la

end WireAndInstBounds

end Computational.Proofs.ReductionDsl.FsAtomicBounds
