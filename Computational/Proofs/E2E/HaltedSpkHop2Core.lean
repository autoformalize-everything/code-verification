/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HaltedSpkDefs -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SpkHop1Phases01A -- proof-setup: allow-public-import

/-!
# Tracker-Halted Hop-2 Core Configuration

Instantiates `SpkHop1.Hop2RunCfg` with `KemFailSessionTrack`-halted sends and delivery tracking
(`haltedRunCfg`), proving exact equivalence with `hop2ImplTrackHalted` and `runHop2Track`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.HaltedSpkHop2Core

open OracleComp OracleSpec
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  challRTrackHalted transmitRTrackHalted)
open Computational.Proofs.E2E.HaltedSpkDefs (challRTrackHalted_mapSt_eq challRTrackHalted_support
  hop2DeliverTrackHalted_run hop2ImplTrackHalted hop2LiftTrackHalted liftHop2NoTrackM
  transmitRTrackHalted_mapSt_eq transmitRTrackHalted_support updateKemFailOnDeliver)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (GhostState Params PublicKey)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (RootKey)
open CryptoGames.SM (spec)
open CryptoVerification.E2E (Bytes Hop2Hyb configRefuseEarlyBobCorr sessionSchemeU)
open CryptoVerification.E2E.SpkHop1 (Hop2RunCfg Hop2State hop2CfgImpl runHop2Cfg
  simulateQ_prfReal_hop2CfgImpl_eq_runHop2Cfg)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

section Core

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

omit [SampleableType Pt] in
/-- `Hop2RunCfg` instance for `KemFailSessionTrack`-halted sends and delivery tracking. -/
@[expose] def haltedRunCfg {ℓ : ℕ} (P : Params Bytes (BitVec 512)) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep : ℕ) :
    Hop2RunCfg Pt (BitVec 512) (KemFailSessionTrack P.C.F Bytes) ℓ P decT encT qep where
  transmitStep x s tr :=
    ((transmitRTrackHalted P.C.F K (sessionSchemeU P ℓ) 3 qep
      (configRefuseEarlyBobCorr decT encT) x).run s).run tr
  challStep x s tr :=
    ((challRTrackHalted P.C.F K (sessionSchemeU P ℓ) 3 qep
      (configRefuseEarlyBobCorr decT encT) x).run s).run tr
  onDeliver tr x res := updateKemFailOnDeliver P.C.F K tr x res
  transmit_support x s tr _ hz :=
    transmitRTrackHalted_support P.C.F K (sessionSchemeU P ℓ) 3 qep
      (configRefuseEarlyBobCorr decT encT) x s tr hz
  chall_support x s tr _ hz :=
    challRTrackHalted_support P.C.F K (sessionSchemeU P ℓ) 3 qep
      (configRefuseEarlyBobCorr decT encT) x s tr hz
  transmit_mapSt f x s tr hok hw hep hsend := by
    cases hwf : s.win
    · exact transmitRTrackHalted_mapSt_eq P.C.F K (sessionSchemeU P ℓ) (sessionSchemeU P ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) (configRefuseEarlyBobCorr decT encT)
        f x s tr hok hw hep (fun hk bad s₁ coins hs₁ => hsend hk hwf bad s₁ coins hs₁)
    · rcases x with ⟨Q, m, r⟩
      unfold transmitRTrackHalted
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hok, hw, hwf]
      cases (configRefuseEarlyBobCorr (Msg := Plain ℓ) decT encT).sendOK s Q <;> simp
  chall_mapSt f x s tr hok hw hb hep hsafe hsend := by
    cases hwf : s.win
    · exact challRTrackHalted_mapSt_eq P.C.F K (sessionSchemeU P ℓ) (sessionSchemeU P ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) (configRefuseEarlyBobCorr decT encT)
        f x s tr hok hw hb hep
        (fun hk bad s₁ hs₁ => hsafe hk hwf bad s₁ hs₁)
        (fun hk bad s₁ m coins hs₁ => hsend hk hwf bad s₁ m coins hs₁)
    · rcases x with ⟨Q, m₀, m₁, r⟩
      unfold challRTrackHalted
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hok, hw, hwf]
      cases (configRefuseEarlyBobCorr (Msg := Plain ℓ) decT encT).sendOK s Q <;> simp

omit [SampleableType Pt] in
theorem hop2ImplTrackHalted_eq_cfg {ℓ : ℕ} {β : Type}
    (P : Params Bytes (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (h : Hop2Hyb Pt)
    (oa : OracleComp (unifSpec + spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) β)
    (st : Hop2State Pt ℓ) (tr : KemFailSessionTrack P.C.F Bytes) :
    ((simulateQ (hop2ImplTrackHalted P K Dh encT decT qep s h) oa).run st).run tr =
      ((simulateQ (hop2CfgImpl (haltedRunCfg P K decT encT qep) Dh s h) oa).run st).run tr := by
  induction oa using OracleComp.inductionOn generalizing st tr with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases t with u | ((((y_tr | y_ch) | y_del) | y_inj) | y_corr)
    · dsimp only [hop2ImplTrackHalted, hop2CfgImpl]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2
    · simp only [hop2ImplTrackHalted, hop2CfgImpl, hop2LiftTrackHalted, haltedRunCfg,
        StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      exact bind_congr fun z => ih z.1.1 (z.1.2, st.2) z.2
    · simp only [hop2ImplTrackHalted, hop2CfgImpl, hop2LiftTrackHalted, haltedRunCfg,
        StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      exact bind_congr fun z => ih z.1.1 (z.1.2, st.2) z.2
    · dsimp only [hop2ImplTrackHalted, hop2CfgImpl]
      rw [hop2DeliverTrackHalted_run]
      simp only [haltedRunCfg, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact bind_congr fun rs => ih rs.1 rs.2 _
    · simp only [hop2ImplTrackHalted, hop2CfgImpl, liftHop2NoTrackM, StateT.run_mk,
        StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun rs => ih rs.1 rs.2 tr
    · simp only [hop2ImplTrackHalted, hop2CfgImpl, liftHop2NoTrackM, StateT.run_mk,
        StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun rs => ih rs.1 rs.2 tr

omit [SampleableType Pt] in
theorem simulateQ_prfReal_hop2ImplTrackHalted_eq_runHop2Cfg {ℓ : ℕ} {α : Type}
    (P : Params Bytes (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (k' : ℕ) (rc : RootKey × BitVec 256) (f : Pt → BitVec 256)
    (oa : OracleComp (unifSpec + spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α)
    (st : Hop2State Pt ℓ) (tr : KemFailSessionTrack P.C.F Bytes) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp +
        (fun I => (pure (f I) : ProbComp (BitVec 256)) : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp))
      (do
        let ((_, fin), _) ←
          ((simulateQ (hop2ImplTrackHalted P K Dh encT decT qep s
            ⟨k', rc, fun I => pure (f I)⟩) oa).run st).run tr
        return fin.2.bad) =
      runHop2Cfg (haltedRunCfg P K decT encT qep) Dh s ⟨k', rc, fun I => pure (f I)⟩ oa st tr [] := by
  rw [hop2ImplTrackHalted_eq_cfg]
  simp only [simulateQ_bind, simulateQ_pure]
  exact simulateQ_prfReal_hop2CfgImpl_eq_runHop2Cfg (haltedRunCfg P K decT encT qep) Dh s k' rc f
    oa st tr

end Core

end Computational.Proofs.E2E.HaltedSpkHop2Core
