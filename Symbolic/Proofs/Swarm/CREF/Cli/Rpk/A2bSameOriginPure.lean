/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Same-Session Seed Equality from Shape Agreement

Re-exports same-session seed-equality and salt-depth lemmas from
`AcceptNewRecTieSeedShapePure`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

cref_open
open DY.Libsignal.TripleRatchet (TRState createChain)
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys)
open Symbolic.Swarm.COMPOSED

export Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure (compSessionAt_same_sinfo_eq
  a2b_saltDepth_shape_kdfRk_fst a2b_saltDepth_shape_kdfRk_snd a2b_saltDepth_shape_createChain_fst
  a2b_saltDepth_shape_pqxdhKdf_ck_eq_rk a2b_saltDepth_shape_compRkSteps
  a2b_saltDepth_shape_compChainRootFrom1 compChainRootFrom1_depth_eq_of_shape_eq
  shape_kdfCk_fst_inj' shape_kdfCk_snd_inj' shape_chainKeyAt_inj'
  stored_dhs_eq_of_createChain_snd_shape_eq recvRoot_isChainRoot
  recvRoot_of_compChainRootFrom1_succ_succ a2b_sameOrigin_seed_eq_core)

abbrev LocalRecvRoot (tr : ExecTrace) (pk R : DY.Bytes) : Prop :=
  (∃ (p : Participant) (st₀ : TRState) (i₀ : Nat),
    CompTrace.TRStateStoredAt p st₀ i₀ tr ∧ R = (createChain st₀.rk pk st₀.dhs).2) ∨
  (∃ (keys : HandshakeKeys) (t : Nat) (b : Participant) (idx : Nat),
    (∃ b' a ikB ikA spk pqpk opk ek ct j,
      tr.EventLoggedAt (PQXDHEvent.BobDone b' a ikB ikA spk pqpk opk ek ct keys) j) ∧
    CompTrace.PQXDHStoredAt tr b { kind := .signedPrekey, sk := randTerm t 32 } idx ∧
    R = (createChain keys.rk pk (randTerm t 32)).2) ∨
  (∃ keys : HandshakeKeys,
    (∃ a b ikA ikB spk pqpk opk ek ct j,
      tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j) ∧
    R = keys.ck)

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
