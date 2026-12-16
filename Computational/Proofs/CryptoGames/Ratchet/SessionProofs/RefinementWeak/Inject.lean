/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepBase
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Honest

/-!
# Weak refinement: the inject step

Provides `WP2A.I3.accept_epoch_eq_of_le` for the weak and decision-C receive proofs.
-/

public section

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.SM

namespace WP2A.I3

theorem accept_epoch_eq_of_le {St Msg C : Type} (s : SM.GameState St Msg C)
    (Q : Party) (st' : St) (pos : SM.Pos) (hle : pos.epoch ≤ s.epoch Q) :
    (s.accept Q st' pos).epoch = s.epoch := by
  funext R; unfold SM.GameState.accept SM.GameState.delete; dsimp only
  by_cases hR : R = Q
  · subst hR; simp [Function.update_self, Nat.max_eq_left hle]
  · simp [Function.update_of_ne hR]

end WP2A.I3

end CryptoGames.LibsignalSM.Proofs.Refinement
