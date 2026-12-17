/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD -- proof-setup: allow-public-import

/-!
# Public pub-to-AD game equality for short public parts

Exposes the pub-to-AD simulator game equality `game_pubMsg_eq_on` for short public parts so it can be lifted across prefix computations by bind congruence.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.LibsignalSM.Proofs.SignedPubToAD

open FSAEAD AEADScheme PubToAD

variable {MK CK AD Pub M C SS RS : Type}

section OnSim

variable (ae : AEADScheme MK ((ℕ × AD) × Pub) M C) (pubOf : C → Option Pub)
  (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) (ok : Pub → Bool)

variable [DecidableEq AD] [DecidableEq Pub] [DecidableEq M] [DecidableEq C]

theorem game_pubMsg_eq_on [SampleableType CK]
    (hpub : ∀ k a p m, ok p = true → pubOf (ae.enc k (a, p) m) = some p)
    (A : RatchetAdversary CK MK AD (Pub × M) C)
    (heq : EqualPubChallenges A)
    (hA : EncMsgsOk (fun m : Pub × M => ok m.1) A) :
    game (fsPubMsg ae pubOf G maxSkip) A =
      game (fsReassoc ae G maxSkip) (pubRed (pubOfPair pubOf) A) :=
  game_pubMsg_eq_on_gen ae pubOf G maxSkip ok hpub (ok_of_not_encBadMsg ok) A heq hA

end OnSim

end CryptoGames.LibsignalSM.Proofs.SignedPubToAD
