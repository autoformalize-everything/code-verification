/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import Fig8DFG and sessPrimSpec appear in exported theorems

/-!
# Coin-stripping query-length bounds for `Fig8DFG` (`ChallSimDFReachVal`)

**Not trusted.** Compact facade providing `encode_tr_strip_le` and `encode_ch_to_tr_strip_le`.
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoVerification.E2E.RAM (Fig8DFG)
open MainSecurity (BitCodec)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFReachVal

private theorem encode_option_none_le {α : Type} [BitCodec α] (o : Option α) :
    (BitCodec.encode (none : Option α)).length ≤ (BitCodec.encode o).length := by
  cases o with
  | none => exact le_rfl
  | some _ => simp [BitCodec.encode]

private theorem encode_inr_length {α β : Type} [BitCodec α] [BitCodec β] (b : β) :
    (BitCodec.encode (Sum.inr b : α ⊕ β)).length = (BitCodec.encode b).length + 1 := by
  simp [BitCodec.encode]

private theorem encode_inl_length {α β : Type} [BitCodec α] [BitCodec β] (a : α) :
    (BitCodec.encode (Sum.inl a : α ⊕ β)).length = (BitCodec.encode a).length + 1 := by
  simp [BitCodec.encode]

private theorem encode_prod_length {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β) :
    (BitCodec.encode (a, b)).length =
      (BitCodec.encode a).length + (BitCodec.encode b).length := by
  simp [BitCodec.encode]

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Dropping coins in a `.tr` query never increases its `BitCodec.encode` length. -/
theorem encode_tr_strip_le (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256)) :
    (BitCodec.encode (Sum.inr ((Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (p, m, (none : Option (BitVec 256))))))) : (Fig8DFG Pt ℓ).Domain)) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤
    (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (p, m, r))))) : (Fig8DFG Pt ℓ).Domain)).length + 1 := by
  have hr := encode_option_none_le r
  simp only [encode_inr_length, encode_inl_length, encode_prod_length]
  omega

/-- Stripping a `.ch` query `(p, m₀, m₁, r)` down to a `.tr` query `(p, m_b, none)` never
increases its `BitCodec.encode` length (for either `b : Bool`). -/
theorem encode_ch_to_tr_strip_le (b : Bool) (p : Party)
    (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    (BitCodec.encode (Sum.inr ((Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (p, (if b then m₁ else m₀), (none : Option (BitVec 256))))))) : (Fig8DFG Pt ℓ).Domain)) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤
    (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
      (p, m₀, m₁, r))))) : (Fig8DFG Pt ℓ).Domain)).length + 1 := by
  have hr := encode_option_none_le r
  simp only [encode_inr_length, encode_inl_length, encode_prod_length]
  cases b <;> simp <;> omega

end Computational.Proofs.WordRAM.Session.ChallSimDFReachVal
