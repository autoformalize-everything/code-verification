/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.Codec.StatesPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Encaps1Total -- proof-setup: allow-public-import

/-!
# SPQR V1 Send Totality Definitions and Reduction

Defines the single-party SPQR V1 state invariant `TopAdv` (with explicit witness record `TopAdvW`)
under `n < q < 2 ^ 32` own sends and arbitrary adversarial receives, states the component proof
obligations (`TopStmts` and braid/erasure/chain sub-obligations), and reduces bounded send totality
(`sendCorrectQ_of`) to `TopStmts` under `Encaps1Total`.

Key design choices:
- **Send budget `q < 2 ^ 32`**: without receives, a party remains in epoch `0` and its send counter
  equals `n`, overflowing `u32::MAX` on send `2 ^ 32`. Bounding `n < q < 2 ^ 32` keeps all send
  counters below `2 ^ 32 - 1` and limits the chain to at most `n + 2` links via the braid potential
  `phiB`.
- **Per-link history bound `RecvSmall`**: adversarial receives can advance an epoch's receive
  counter toward `2 ^ 32` in jumps of `25000`, but `KeyHistory.gc` trims `prev.data` at `2201 * 36`
  bytes down to `≤ 2001` entries, keeping each link's receive history below `2 ^ 20` bytes.
-/

public section

namespace CryptoVerification.SpqrV1Sync.SendTotal

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.InSync
open CryptoVerification.SpqrV1Sync.Braid
open CryptoVerification.SpqrV1Sync.ChainSync
open CryptoVerification.SpqrV1Sync.TopSync
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoGames.HKDF (Salt)

/-! ## Satisfiability of `Encaps1Total` -/

/-- Constant-output `MlKem` witness showing `Encaps1Total` is non-vacuous. -/
def kTotal : MlKem where
  keyPair := fun _ => List.Vector.replicate 2400 0#8
  encaps1 := fun _ _ =>
    some (List.Vector.replicate 960 0#8, List.Vector.replicate 2080 0#8,
      List.Vector.replicate 32 0#8)
  encaps2 := fun _ _ => List.Vector.replicate 128 0#8
  decaps := fun _ _ _ => List.Vector.replicate 32 0#8
  validPk := fun _ _ => true

/-- The active chain epoch `chainCur st` never exceeds the braid send potential `phiB st`. -/
theorem chainCur_le_phiB {F : ShaCompress} (st : St F) : chainCur st ≤ phiB st := by
  cases st <;> simp [chainCur, phiB, keyedB, freshB]

/-! ## Top-level reduction -/

/-- Whenever `(spqrV1SessionUniformCoins F K).send` returns `some`, `sendPanics` is `false`. -/
theorem sendPanics_eq_false_of_isSome (F : ShaCompress) (K : MlKem) (st : List (BitVec 8))
    (r : BitVec 512) (h : ((spqrV1SessionUniformCoins F K).send st r).isSome) :
    (spqrV1SessionUniformCoins F K).sendPanics st r = false := by
  simp only [spqrV1SessionUniformCoins, spqrV1_eq, toSpqrModel, sendPanicsPureB] at h ⊢
  cases hres : (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F) st (coinBytes r)).1 with
  | ok _ => rfl
  | error _ => simp [hres] at h

/-- Bounded send totality for `spqrV1SessionUniformCoins F K` with send budget `q < 2 ^ 32` under
`Encaps1Total K`: `Inv n bytes := n < q → TopAdv F K n bytes` is established by `init`, preserved
by `send` and `recv`, and guarantees `send` returns `some` without panicking for `n < q`. -/
theorem sendCorrectQ_of (F : ShaCompress) (K : MlKem) (h : TopStmts F K) (hK : Encaps1Total K)
    (q : ℕ) (hq : q < 2 ^ 32) :
    ∃ Inv : ℕ → Bytes → Prop,
      (∀ dir k, Inv 0 ((spqrV1SessionUniformCoins F K).init dir k)) ∧
      (∀ n st r st' salt msg, Inv n st → (spqrV1SessionUniformCoins F K).send st r = some (st', salt, msg) →
        Inv (n + 1) st') ∧
      (∀ n st msg st' salt, Inv n st → (spqrV1SessionUniformCoins F K).recv st msg = .ok (st', salt) →
        Inv n st') ∧
      (∀ n st r, n < q → Inv n st → ((spqrV1SessionUniformCoins F K).send st r).isSome) ∧
      (∀ n st r, n < q → Inv n st → (spqrV1SessionUniformCoins F K).sendPanics st r = false) := by
  refine ⟨fun n st => n < q → TopAdv F K n st, ?_, ?_, ?_, ?_, ?_⟩
  · intro dir k _
    exact h.init dir k
  · intro n st r st' salt msg hinv hsend hn1
    exact h.sendClosed n st (coinBytes r) st' salt msg (hinv (by omega)) (by omega) hsend
  · intro n st msg st' salt hinv hrecv hn
    exact h.recvClosed n st msg st' salt (hinv hn) (by omega) hrecv
  · intro n st r hn hinv
    exact h.total n st (coinBytes r) (hinv hn) (by omega) hK (by rw [coinBytes_length])
  · intro n st r hn hinv
    exact sendPanics_eq_false_of_isSome F K st r
      (h.total n st (coinBytes r) (hinv hn) (by omega) hK (by rw [coinBytes_length]))

end CryptoVerification.SpqrV1Sync.SendTotal
