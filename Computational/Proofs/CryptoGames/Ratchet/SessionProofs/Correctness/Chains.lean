/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.ACD19.Ratchet.LibsignalSim
import Computational.Proofs.CryptoGames.SM.Theorem7Proof
import ProofLib.Solvers

/-!
# Receiver-chain and symmetric-ratchet invariants

**Checked by Lean.**

Defines `storedEpochs`, symmetric chain stepping (`chainKeyValAt`, `msgSeedAt`), and the
receiver-chain invariant `RcvChainInv`.
-/

public section

open CryptoGames.Ratchet CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst
open CryptoGames.Ratchet.LibsignalSim CryptoGames.SM CryptoGames.SM.Construction

namespace CryptoGames.LibsignalSM.Proofs.Correctness

private theorem sendsIn_of_sub_mod_two {P : Party} {e t : ℕ} (hle : e ≤ t)
    (he : P.sendsIn e = false) : P.sendsIn t = decide ((t - e) % 2 = 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, t = e + d := ⟨t - e, by bound_solve⟩
  clear hle; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [he]
  | succ d ih =>
    rw [← Nat.add_assoc, Party.sendsIn_succ, ih]
    by_cases h : d % 2 = 1 <;> simp [h, show ((d + 1) % 2 = 1) ↔ ¬ (d % 2 = 1) by bound_solve]

/-- The list of ghost epochs of stored receiver chains for party `P` at party epoch `t`. -/
@[expose] def storedEpochs (P : Party) : ℕ → List ℕ
  | 0 => match P with | .A => [0] | .B => []
  | t + 1 =>
    if P.sendsIn (t + 1) then storedEpochs P t
    else
      let l := storedEpochs P t ++ [t + 1]
      l.drop (l.length - maxReceiverChains)

private theorem storedEpochs_length_le (P : Party) (t : ℕ) :
    (storedEpochs P t).length ≤ maxReceiverChains := by
  induction t with
  | zero => cases P <;> decide
  | succ t ih =>
    dsimp only [storedEpochs]; split
    · exact ih
    · simp only [List.length_drop, List.length_append, List.length_singleton, maxReceiverChains]
      bound_solve

theorem storedEpochs_getElem?_from_end (P : Party) (t : ℕ) :
    ∀ e ≤ t, P.sendsIn e = false → (t - e) / 2 < maxReceiverChains →
      (t - e) / 2 < (storedEpochs P t).length ∧
      (storedEpochs P t)[(storedEpochs P t).length - 1 - (t - e) / 2]? = some e := by
  induction t with
  | zero =>
    intro e hle hs _
    have he0 : e = 0 := by bound_solve
    subst he0
    cases P
    · decide
    · simp [Party.sendsIn] at hs
  | succ t ih =>
    intro e hle hs hlt
    rcases eq_or_ne e (t + 1) with rfl | het
    · have hlen_le := storedEpochs_length_le P t
      simp only [Nat.sub_self, Nat.zero_div, Nat.sub_zero, storedEpochs, hs, Bool.false_eq_true,
        ↓reduceIte, List.length_drop, List.length_append, List.length_singleton, List.getElem?_drop]
      dsimp only [maxReceiverChains] at hlen_le ⊢
      refine ⟨by bound_solve, ?_⟩
      rw [show (storedEpochs P t).length + 1 - 5 +
        ((storedEpochs P t).length + 1 - ((storedEpochs P t).length + 1 - 5) - 1) =
        (storedEpochs P t).length by bound_solve,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · have hpar := sendsIn_of_sub_mod_two (by bound_solve : e ≤ t + 1) hs
      dsimp only [storedEpochs]
      cases hst1 : P.sendsIn (t + 1)
      · rw [hst1, eq_comm, decide_eq_false_iff_not] at hpar
        have hdiv : (t + 1 - e) / 2 = (t - e) / 2 + 1 := by bound_solve
        rcases ih e (by bound_solve) hs (by bound_solve) with ⟨hlen_prev, hget_prev⟩
        have hlen_le := storedEpochs_length_le P t
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_drop, List.length_append,
          List.length_singleton, List.getElem?_drop]
        dsimp only [maxReceiverChains] at hlt hlen_prev hlen_le ⊢
        refine ⟨by bound_solve, ?_⟩
        rw [show (storedEpochs P t).length + 1 - 5 +
          ((storedEpochs P t).length + 1 - ((storedEpochs P t).length + 1 - 5) - 1 -
            (t + 1 - e) / 2) = (storedEpochs P t).length - 1 - (t - e) / 2 by bound_solve,
          List.getElem?_append_left (by bound_solve)]
        exact hget_prev
      · rw [hst1, eq_comm, decide_eq_true_eq] at hpar
        have hdiv : (t + 1 - e) / 2 = (t - e) / 2 := by bound_solve
        simp only [↓reduceIte, hdiv] at hlt ⊢; exact ih e (by bound_solve) hs hlt

@[expose] def chainKeyValAt (F : ShaCompress) (ck0 : BitVec 256) : ℕ → BitVec 256
  | 0 => ck0
  | n + 1 => HKDF.bytesToKey32 (Ratchet.chainHmac F (chainKeyValAt F ck0 n) Ratchet.chainKeySeed)

@[expose] def msgSeedAt (F : ShaCompress) (ck0 : BitVec 256) (n : ℕ) : List (BitVec 8) :=
  Ratchet.chainHmac F (chainKeyValAt F ck0 n) Ratchet.messageKeySeed

/-- Invariant on a stored `ReceiverChain` for an epoch with initial chain key `ck0` and max accepted index `maxAcc`. -/
structure RcvChainInv (F : ShaCompress) (ck0 : BitVec 256) (maxAcc : ℕ)
    (c : ReceiverChain) : Prop where
  maxAcc_lt : maxAcc < 2 ^ 32
  ck_eq : c.chainKey = some ⟨chainKeyValAt F ck0 maxAcc, BitVec.ofNat 32 maxAcc⟩
  keys_wf : ∀ mk ∈ c.messageKeys,
    mk.counter.toNat < maxAcc ∧
    mk = ⟨msgSeedAt F ck0 mk.counter.toNat, BitVec.ofNat 32 mk.counter.toNat⟩
  keys_desc : (c.messageKeys.map (fun mk => mk.counter.toNat)).Pairwise (· > ·)

end CryptoGames.LibsignalSM.Proofs.Correctness
