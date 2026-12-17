/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort.SimAndSM -- proof-setup: allow-public-import

/-!
# Short public-part and wire bounds for the session reductions

**Checked by Lean.**

Exposes `badSendMsg`, `SendMsgsOk`, `GuardedSMShort`, and preservation across `Thm1.challSim`
and `ThmB.privRedB`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.LibsignalSM.Proofs.SessionShort

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction CKA
  AEADScheme MACScheme WireAEAD FSAEAD

section Defs

variable {St Msg Coins C : Type}

@[expose] def badSendMsg (ok : Msg → Bool) : (unifSpec + SM.spec St Msg Coins C).Domain → Bool
  | .inr (.inl (.inl (.inl (.inl ⟨_, m, _⟩)))) => !ok m
  | .inr (.inl (.inl (.inl (.inr ⟨_, m₀, m₁, _⟩)))) => !ok m₀ || !ok m₁
  | _ => false

@[expose] def SendMsgsOk (ok : Msg → Bool) (A : SM.Adversary St Msg Coins C) : Prop :=
  A.IsQueryBoundP (fun t => badSendMsg (St := St) (Coins := Coins) (C := C) ok t = true) 0

export SimAndSM (GuardedSMShort)

end Defs

section Red

variable {St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]

theorem challSim_sendOk (Δ qep : ℕ) (ok : Msg → Bool) (A : SM.Adversary St Msg Coins C)
    (hA : SendMsgsOk ok A) : SendMsgsOk ok (Thm1.challSim Δ qep A) :=
  SimAndSM.challSim_sendOk_proof Δ qep ok A hA

theorem privRedB_sendOk (Δ qep i : ℕ) (ok : Msg → Bool) (blank : Msg → Msg)
    (hblank : ∀ m, ok (blank m) = ok m) (A : SM.Adversary St Msg Coins C)
    (hA : SendMsgsOk ok A) : SendMsgsOk ok (ThmB.privRedB Δ qep i blank A) :=
  SimAndSM.privRedB_sendOk_proof Δ qep i ok blank hblank A hA

theorem challSim_guardedSMShort {T : Type} [DecidableEq T] (Δ qep : ℕ)
    (A : SM.Adversary St Msg Coins (Header T × (ℕ × LibsignalCiphertextWithSalt32)))
    (hA : GuardedSMShort A) : GuardedSMShort (Thm1.challSim Δ qep A) :=
  SimAndSM.challSim_guardedSMShort_proof Δ qep A hA

theorem privRedB_guardedSMShort {T : Type} [DecidableEq T] (Δ qep i : ℕ) (blank : Msg → Msg)
    (A : SM.Adversary St Msg Coins (Header T × (ℕ × LibsignalCiphertextWithSalt32)))
    (hA : GuardedSMShort A) : GuardedSMShort (ThmB.privRedB Δ qep i blank A) :=
  SimAndSM.privRedB_guardedSMShort_proof Δ qep i blank A hA

end Red

end CryptoGames.LibsignalSM.Proofs.SessionShort
