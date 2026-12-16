/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Cross-Epoch Skipped-Key and Chain-Seed Disjointness

On any reachable composed trace, a skipped message-key seed logged in `TREvent.SkippedKeyStored`
and a chain seed derived from a receiver chain `c ∈ st.recv` of a stored `TRState` snapshot `st`
collide only when they belong to the same ratchet epoch.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

open DY
open DY.Libsignal.TripleRatchet (RecvChain consumeMessageKey kdfCk chainKeyAt TRState TREvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (kdfCk_snd_inj chainKeyAt_add)
open Symbolic.Swarm.COMPOSED.CompTrace (TREntry)
open Symbolic.Swarm.COMPOSED.CompRatchet (chainKeyAt_root_inj consumeMessageKey_compSchedule
  compScheduleInv_reachable)

/-- On `runTraceMoves r₀ ms`, any `SkippedKeyStored` seed equal to a `consumeMessageKey` seed from
`c ∈ st.recv` shares the same ratchet epoch (`rIdx_s = c.rIdx`). -/
@[expose] def SkippedSeedNeChainSeed (r₀ : ProtocolSetup) (ms : List Move) : Prop :=
  ∀ p stateIdx st c n seed_c c' skIdx pk ctr seed_s rIdx_s srcIdx,
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 = some st →
    c ∈ st.recv → consumeMessageKey c n = some (seed_c, c') →
    ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) pk ctr seed_s rIdx_s srcIdx⟩ →
    seed_s = seed_c → rIdx_s = c.rIdx

/-- Every `ModelRun r₀ ms` satisfies `SkippedSeedNeChainSeed r₀ ms`. -/
theorem skippedSeed_ne_chainSeed {r₀ : ProtocolSetup} {ms : List Move}
    (hrun : ModelRun r₀ ms) : SkippedSeedNeChainSeed r₀ ms := by
  intro p stateIdx st c n seed_c c' skIdx pk ctr seed_s rIdx_s srcIdx hst hc hcons hsk hseed
  have hreach : (runTraceMoves r₀ ms).Reachable reachability := by
    have hall := hrun.2.2.1.2.2 ms.length; rwa [List.take_length] at hall
  have hInv := compScheduleInv_reachable hreach
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, hrecv⟩, _⟩ :=
    hInv.stateOK p st stateIdx (FreshSigma.at?_eq_some_of_getLocalState_some hst)
  have hc_pos := (hrecv c hc).1
  obtain ⟨_, _, _, _, _, ck₀, hroot_c, _, hseed_c, _⟩ :=
    consumeMessageKey_compSchedule (hrecv c hc) hcons
  obtain ⟨hs_pos, _, _, _, _, ck₀_s, _, hroot_s, hseed_s⟩ :=
    hInv.eventOK (TREvent.SkippedKeyStored (st.sessionInfo p) pk ctr seed_s rIdx_s srcIdx)
      ⟨skIdx, by rwa [DY.Trace.EventLoggedAt_eq_1]⟩
  obtain ⟨hck₀_eq, _⟩ := chainKeyAt_root_inj hroot_s.isChainRoot hroot_c.isChainRoot
    (kdfCk_snd_inj (by rw [← hseed_s, hseed, hseed_c]))
  subst hck₀_eq
  have hm_eq : rIdx_s - 1 = c.rIdx - 1 := (hroot_s.eq_iff hroot_c).1
  omega

end Symbolic.Swarm.CREF.TR
