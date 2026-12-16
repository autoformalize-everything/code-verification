/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HaltedSpkHop2Core -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SpkHop1Phases01 -- proof-setup: allow-public-import

/-!
# Tracker-Halted Hop-1 SPK Oracle Equivalence

Identifies `spkOracleImplTrackHalted` with `spkOracleCfgImpl (haltedRunCfg ...)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.HaltedSpkHop2InitAux

open OracleComp OracleSpec
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack)
open Computational.Proofs.E2E.HaltedSpkDefs (deliverSpkTrackHalted_run liftSpkGameTrackHaltedM
  liftSpkNoTrackM spkOracleImplTrackHalted)
open Computational.Proofs.E2E.HaltedSpkHop2Core (haltedRunCfg)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (GhostState Params PublicKey)
open CryptoGames.SM (GameState spec)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.SpkHop1 (spkOracleCfgImpl)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

section OracleEq

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

omit [SampleableType Pt] in
theorem spkOracleImplTrackHalted_eq_cfg {ℓ : ℕ} {β : Type}
    (P : Params Bytes (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (z : BitVec 256)
    (oa : OracleComp (unifSpec + spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) β)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailSessionTrack P.C.F Bytes) :
    ((simulateQ (spkOracleImplTrackHalted P K ℓ Dh encT decT qep z) oa).run st).run tr =
      ((simulateQ (spkOracleCfgImpl (haltedRunCfg P K decT encT qep) Dh z) oa).run st).run tr := by
  induction oa using OracleComp.inductionOn generalizing st tr with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases t with u | ((((y_tr | y_ch) | y_del) | y_inj) | y_corr)
    · dsimp only [spkOracleImplTrackHalted, spkOracleCfgImpl]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2
    · simp only [spkOracleImplTrackHalted, spkOracleCfgImpl, liftSpkGameTrackHaltedM, haltedRunCfg,
        StateT.run_mk]
      exact bind_congr fun z' => ih z'.1.1 z'.1.2 z'.2
    · simp only [spkOracleImplTrackHalted, spkOracleCfgImpl, liftSpkGameTrackHaltedM, haltedRunCfg,
        StateT.run_mk]
      exact bind_congr fun z' => ih z'.1.1 z'.1.2 z'.2
    · dsimp only [spkOracleImplTrackHalted, spkOracleCfgImpl]
      rw [deliverSpkTrackHalted_run]
      simp only [haltedRunCfg, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact bind_congr fun rs => ih rs.1 rs.2 _
    · simp only [spkOracleImplTrackHalted, spkOracleCfgImpl, liftSpkNoTrackM, StateT.run_mk,
        StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun rs => ih rs.1 rs.2 tr
    · simp only [spkOracleImplTrackHalted, spkOracleCfgImpl, liftSpkNoTrackM, StateT.run_mk,
        StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun rs => ih rs.1 rs.2 tr

end OracleEq

end Computational.Proofs.E2E.HaltedSpkHop2InitAux
