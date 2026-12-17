/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Tests.ModelNonVacuity
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import DY.Trace.Basic
import DY.Actions.Network
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network

/-!
# Non-Vacuity of the Composed Protocol Security Definitions

Proves the non-vacuity and premise-satisfiability theorems (`sanityHonestSession`,
`sanityHonestWithOPK`, `sanityHonestWithoutOPK`, `fsPremiseSatisfiable`, and
`handshakeSecrecyPremiseSatisfiable`) for `Symbolic.Specifications.Security.Model` using the
concrete witness traces `wTr` and `wTrOpk`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.ComposedNonVacuity

open Symbolic.Proofs.DyWP.ComposedWP (at?_mono eventLoggedAt_mono eventLoggedAt_of_at?)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (coins1 dhsA dhsA2 dhsB1 ikA ikB key0 key3 keys1 m0 m1 m2 o1 pqm1 pqskB recv9 seedB0 seedB1 seedB3
   seedB3_eq spkB stA0 stA1 stA4 stB0' stB1 stB2 stB4' t5 t5_length t6 t6_length t7 t7_length t8
   t8_length t9 t9_length t10 t10_length t11 t13_length t14 t14_length t15 wTr wTrOpk wTrOpk_honestRun
   wTrOpk_noCompromise wTrOpk_reachable wTr_aliceDone wTr_bobDone wTr_ck_sent_at wTr_cks_sent_at
   wTr_honestRun wTr_le_facts wTr_noCompromise wTr_reachable wTr_stB1_at)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encTr encTr_le encTr_st_at knows_seed recvKey)
open DY DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open TripleRatchet (kdfCk)
open TripleRatchet.Cheval (DeliveredWithSalt DeliveredWithSpqrKey)

/-- `wTr` completes a PQXDH handshake (`AliceDone` 27, `BobDone` 47), two Alice-to-Bob messages,
and Bob's DH-ratcheted reply with no compromise events. -/
theorem sanityHonestSession : SanityHonestSession := by
  have h78 : t7 ≤ t8 := by dsimp only [t8]; dy_le
  have h7w : t7 ≤ wTr := Trace.le_trans _ _ _ h78 wTr_le_facts.2.2.2.2.2.2.1
  have h6w : t6 ≤ wTr := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) h7w
  have h10_11 : t10 ≤ t11 := by dsimp only [t11]; dy_le
  have h10w : t10 ≤ wTr := Trace.le_trans _ _ _ h10_11 wTr_le_facts.2.2.2.2.2.2.2.1
  have h9w : t9 ≤ wTr := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) h10w
  have h8w : t8 ≤ wTr := wTr_le_facts.2.2.2.2.2.2.1
  have h11w : t11 ≤ wTr := wTr_le_facts.2.2.2.2.2.2.2.1
  have hd0 : DeliveredWithSalt "alice" "bob" (dhPk dhsA) 0 m0 key0 wTr :=
    ⟨⟨⟨34, eventLoggedAt_mono h6w (eventLoggedAt_of_at?
        (by dsimp only [t6, encTr, m0]; rw [show t5.length = 31 from t5_length]; dy_at [t5_length]))⟩,
      ⟨51, eventLoggedAt_mono h8w (eventLoggedAt_of_at? (by dsimp only [t8]; dy_at [t7_length]))⟩⟩,
     ⟨stA0.sessionInfo "alice", (kdfCk stA0.cks).2, 1, 30, rfl,
      ⟨35, eventLoggedAt_mono h6w (eventLoggedAt_of_at? (by dsimp only [t6, encTr]; dy_at [t5_length]))⟩⟩,
     ⟨stB0'.sessionInfo "bob", seedB0, 2, 53, rfl,
      ⟨52, eventLoggedAt_mono h8w (eventLoggedAt_of_at? (by dsimp only [t8]; dy_at [t7_length]))⟩⟩⟩
  have hd1 : DeliveredWithSpqrKey "alice" "bob" (dhPk dhsA) 1 m1 wTr :=
    ⟨stA1, stB1, stB2, 36, 53, 57, coins1, 2, recvKey stB1.spqr pqm1,
      at?_mono h6w (encTr_st_at t5 "alice" 30 stA0 stA1 key0 (by rw [t5_length]; rfl) (by rw [t5_length])),
      wTr_stB1_at,
      at?_mono h9w (by dsimp only [t9]; dy_at [t8_length]),
      recv9,
      ⟨⟨⟨41, eventLoggedAt_mono h7w (eventLoggedAt_of_at?
          (by dsimp only [t7, encTr, m1]; rw [show t6.length = 38 from t6_length]; dy_at [t6_length]))⟩,
        ⟨55, eventLoggedAt_mono h9w (eventLoggedAt_of_at? (by dsimp only [t9]; dy_at [t8_length]))⟩⟩,
       ⟨stA1.sessionInfo "alice", (kdfCk stA1.cks).2, 1, 36, rfl,
        ⟨42, eventLoggedAt_mono h7w (eventLoggedAt_of_at? (by dsimp only [t7, encTr]; dy_at [t6_length]))⟩⟩,
       ⟨stB1.sessionInfo "bob", seedB1, 2, 53, rfl,
        ⟨56, eventLoggedAt_mono h9w (eventLoggedAt_of_at? (by dsimp only [t9]; dy_at [t8_length]))⟩⟩⟩⟩
  exact ⟨wTr, wTr_reachable, wTr_noCompromise,
    "alice", "bob", dhPk ikA, dhPk ikB, dhPk spkB, kemPk pqskB, o1.ek, o1.ct, keys1,
    dhPk dhsA, dhPk dhsB1, dhPk dhsA2, m0, m1, m2, key0, by decide, wTr_aliceDone, wTr_bobDone,
    hd0, hd1,
    ⟨⟨61, eventLoggedAt_mono h10w (eventLoggedAt_of_at?
        (by dsimp only [t10, encTr, m2]; rw [show t9.length = 58 from t9_length]; dy_at [t9_length]))⟩,
     ⟨69, eventLoggedAt_mono h11w (eventLoggedAt_of_at? (by dsimp only [t11]; dy_at [t10_length]))⟩⟩,
    ⟨67, eventLoggedAt_mono h11w (eventLoggedAt_of_at? (by dsimp only [t11]; dy_at [t10_length]))⟩⟩

/-- `wTrOpk` completes an honest handshake with a one-time prekey (`opk = some (dhPk opkB)`) and no
compromise. -/
theorem sanityHonestWithOPK : SanityHonestWithOPK :=
  ⟨wTrOpk, wTrOpk_reachable, wTrOpk_honestRun, wTrOpk_noCompromise⟩

/-- `wTr` completes an honest handshake without a one-time prekey (`opk = none`) and no
compromise. -/
theorem sanityHonestWithoutOPK : SanityHonestWithoutOPK :=
  ⟨wTr, wTr_reachable, wTr_honestRun, wTr_noCompromise⟩

/-- Both `.sender` (`MessageKey` 80) and `.receiver` (`MessageKey` 88) satisfy the forward-secrecy
premise on `wTr` via Alice's exposed sending chain key at index 75. -/
theorem fsPremiseSatisfiable : FSPremiseSatisfiable := by
  have h14w : t14 ≤ wTr := by dsimp only [wTr, t15]; dy_le
  have h80 : wTr.EventLoggedAt
      (TripleRatchet.TREvent.MessageKey (stA4.sessionInfo "alice") .sender
        (kdfCk stA4.cks).2 key3 0 3 71) 80 :=
    eventLoggedAt_mono h14w (eventLoggedAt_of_at? (by dsimp only [t14, encTr]; dy_at [t13_length]))
  have h88 : wTr.EventLoggedAt
      (TripleRatchet.TREvent.MessageKey (stB4'.sessionInfo "bob") .receiver
        seedB3 key3 0 4 63) 88 :=
    eventLoggedAt_of_at? (by dsimp only [wTr, t15]; dy_at [t14_length])
  rintro (_ | _)
  · exact ⟨wTr, wTr_reachable, stA4.sessionInfo "alice", (kdfCk stA4.cks).2, key3, 0, 3, 71,
      ⟨80, h80⟩, Or.inl (knows_seed (i := 75) wTr_cks_sent_at)⟩
  · exact ⟨wTr, wTr_reachable, stB4'.sessionInfo "bob", seedB3, key3, 0, 4, 63,
      ⟨88, h88⟩, Or.inl (seedB3_eq ▸ knows_seed (i := 75) wTr_cks_sent_at)⟩

/-- Session 1 (`AliceDone` 27, `BobDone` 47) on `wTr` has no PQXDH compromise and an attacker-known
initial chain key `HandshakeKeys.ck` via `ExposedCKr` at index 72 (`SessionStateExposed`). -/
theorem handshakeSecrecyPremiseSatisfiable : HandshakeSecrecyPremiseSatisfiable :=
  ⟨wTr, wTr_reachable, wTr_noCompromise, "alice", "bob", dhPk ikA, dhPk ikB, dhPk spkB,
    kemPk pqskB, o1.ek, o1.ct, keys1, by decide, wTr_aliceDone, wTr_bobDone,
    Or.inr (Or.inl (Trace.MessageSentAt_implies_AttackerKnows _ _ _ wTr_ck_sent_at))⟩

end Symbolic.Proofs.Tests.Model.ComposedNonVacuity
