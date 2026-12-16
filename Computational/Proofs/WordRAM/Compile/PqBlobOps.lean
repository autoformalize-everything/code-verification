/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.BlobAIQ  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSitesBudget  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.AtomicSizeHonest  -- proof-setup: allow-public-import

/-! # Leaf-block closure of the PQ pure operators (`PqBlobOps`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqBlobOps

open CryptoVerification.E2E (Bytes)
open _root_.ReductionDsl (AtomicPureOp bits e2eDecodePreKeyMsg e2ePartneredInnerBytes
  e2eWireInnerBytes)
open PqSitesBudget (opLinB)

/-- Kernel-decidable operator filter for the leaf-block closure. -/
@[expose] def opBlobB (L : ℕ) : AtomicPureOp → Bool
  | .bytesAppend8 | .bytesAppend16 => false
  | .pbytesLit w v => decide (ReductionDsl.AtomicSort.blocks 0 Empty (.pbytes w) v ≤ L)
  | .bytesLit w v => decide (ReductionDsl.AtomicSort.blocks 0 Empty (.bytes w) v ≤ L)
  | o => opLinB o

/-- The `pbVarint` argument bit-length side condition. -/
@[expose] def VarQ (Wn : ℕ) : (o : AtomicPureOp) → (AtomicPureOp.dom 0 Empty o).denote → Prop
  | .pbVarint, n => bits n ≤ Wn
  | _, _ => True

/-- The call predicate: static filter and `pbVarint` side condition. -/
@[expose] def pqQ (L Wn : ℕ) (o : AtomicPureOp) (x : (AtomicPureOp.dom 0 Empty o).denote) : Prop :=
  opBlobB L o = true ∧ VarQ Wn o x

theorem e2eWireInnerBytes_length_le (c : Bytes) {inner : Bytes}
    (h : e2eWireInnerBytes c = some inner) : inner.length ≤ c.length := by
  unfold e2eWireInnerBytes at h
  rcases hm : e2eDecodePreKeyMsg c with _ | m <;> rw [hm] at h
  · rcases c with _ | ⟨_, _⟩
    · simp at h
    · dsimp only at h; split at h
      · injection h with h'; subst h'; simp
      · simp at h
  · injection h with h'; subst h'; exact List.length_take_le c.length m.inner

theorem e2ePartneredInnerBytes_length_le (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes) {inner : Bytes}
    (h : e2ePartneredInnerBytes bobAcc regIdA hdr c = some inner) : inner.length ≤ c.length := by
  unfold e2ePartneredInnerBytes at h; split at h <;>
    (rcases hm : e2eDecodePreKeyMsg c with _ | m <;> rw [hm] at h)
  · simp at h
  · dsimp only at h; split at h
    · injection h with h'; subst h'; exact List.length_take_le c.length m.inner
    · simp at h
  · rcases c with _ | ⟨_, _⟩
    · simp at h
    · dsimp only at h; split at h
      · injection h with h'; subst h'; simp
      · simp at h
  · dsimp only at h; split at h
    · injection h with h'; subst h'; exact List.length_take_le c.length m.inner
    · simp at h

end Computational.Proofs.WordRAM.Compile.PqBlobOps
