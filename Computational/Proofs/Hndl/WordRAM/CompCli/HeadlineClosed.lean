/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import CliPqxdhHndlAdvantage, CliKemFailProbHndl, CliPqxdhHndlFlagProb, KeyInd1KeyHndlAdvantage appear in public signatures
public import Computational.Proofs.Hndl.Glue.GameEquivBase -- proof-setup: allow-public-import HndlHandshakeAdvClasses, HndlHandshakeInSecValues, HndlHandshakePrimitiveBounds, HndlHandshakeRedsInClasses, hndlCtCollSpecAdv, hndlKemCcaPrimRoSpecAdv, hndlHkdfPrfPrimRoSpecAdv appear in public signatures
public import Computational.Proofs.Hndl.Pqxdh.Defs -- proof-setup: allow-public-import hndlPqxdhAdvantageBound, hndlRedPrimBudget appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import KeyIndHndlMPrimRAMWithinWords, KeyIndHndlMPrimRAMWithin, InSecKeyInd1KeyHndlMPrim appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses -- proof-setup: allow-public-import evalSessHndlMPrimInSecs, sessionHndlScalarBoundMW appear in public signatures
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

import Computational.Proofs.Hndl.CompCli.Composition
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlAdapterEq
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRam
import Computational.Proofs.Hndl.WordRAM.CompCli.MultiSessLift
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MainHaltedDefs
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256

/-!
# Closed Seam-2 End-to-End Word-RAM-Lifted HNDL ELF-Direct CLI Security Headlines (`HeadlineClosed`)

**Untrusted, proofs only** (`0` `sorry`, strictly `std3` axioms, strictly disjoint from
`CliElfLib` per `scripts/check_lib_roots.py` L4 — takes `CliPqxdhBinaryCorrect bytes` and
instantiates at `cliElfBytes` in one line via `libsignal_cli_pq_binary_correct_proof`).

Closes **Seam 2** documented in `Computational/Proofs/Hndl/Glue/Headline.lean` (lines 89–95)
unconditionally for every `(T_A, D_A)`-bounded native Word-RAM CLI adversary `A`:
1. **`cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect`:** KEM-generic ELF-direct headline
   unconditionally discharging all `qStart` zero-DDH pre-compromise sessions directly into the 7
   native Word-RAM symmetric/KDF/AEAD `InSec*MPrim` suprema (`evalSessHndlMPrimInSecs` at
   `D_sessH = ramLinkFactor * D_A + 2 ^ 33`, `T_sess = cliTimeSess ... n_h`,
   `cSess = cliSessMPrimCap ...`) AND lifting `bhHndlKindRedWithSessionTracked` into a flat
   Bank-`0..3` native Word-RAM handshake witness `advK_ram : BoundedAdv (KeyIndAdversary S) bK`
   with `KeyIndHndlMPrimRAMWithinWords` + `KeyIndHndlMPrimRAMWithin` at
   `D_ki = ramLinkFactor * D_A + 2 ^ 29`, `T_ki = cliTimeKi ... n_h`,
   `T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki`, and `cAdvK = cliAdvKMPrimCap ...`.
2. **`cliPqxdhHndlSecure_sessRamLifted_of_binaryCorrect`:** Round-3 CRYSTALS-Kyber-1024 binary
   headline closing Seam 2 unconditionally and parameterized ONLY on `HndlHandshakeRedsInClasses`
   on the Word-RAM handshake witness `advK_ram` plus `CliPqxdhBinaryCorrect bytes` (plugged
   unconditionally into HNDL-B1's Mode-3 Word-RAM handshake reductions in
   `Computational/Proofs/Hndl/WordRAM/CompCli/EndToEndHeadline.lean`).
3. **`cliPqxdhHndlSecure_sessRamLifted_ramSeam_of_binaryCorrect`:** `#1580` `InSecKemIndCca` /
   `InSecHkdfPrf` Word-RAM seam variant targeting `#1580`'s `KemIndCcaNativeRAMWithin` /
   `HkdfPrfNativeRAMWithin` directly on the Word-RAM `advK_ram` witness alongside the already-closed
   7-primitive `evalSessHndlMPrimInSecs` session bound.
4. **`cliPqxdhHndlSecure_sessRamLifted_inSecHndlMPrim_of_binaryCorrect`:** 100% unconditional
   Word-RAM-to-Word-RAM binary HNDL headline (ZERO open handshake-class or session-class hypotheses!)
   bounding `CliPqxdhHndlAdvantage` directly by `2 * InSecKeyInd1KeyHndlMPrim` + the 7 zero-DDH
   `InSec*MPrim` session suprema + Kyber decapsulation-failure & excused-abort terms.
5. **`hndlCliRam_witness_regimeA_w64` & `hndlCliRam_witness_regimeB_w192`:** Ground `0`-binder
   parameter-satisfiability witnesses demonstrating non-vacuity of all width/wire/advice bounds
   at both `w = 64` (Regime A) and `w = 192` (Regime B).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HeadlineClosed

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open _root_.MainSecurity (Fits GameAdvRAMWithinAns RAMWidthOK RAMWordWindow ramLinkFactor)
open _root_.CryptoGames (SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.MLKEM (kyber1024KemKeyGen)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.LibsignalSession (GhostState ShaCompress)
open _root_.CryptoGames.SM (Adversary ConfigR GameState initState)
open _root_.SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open SignalPqxdh.Hndl (HkdfPrfNativeRAMWithin InSecHkdfPrf InSecKemIndCca KemIndCcaNativeRAMWithin)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuck cliRun realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliPqxdhExcusedAbort SampledSessionKey cliGameAdversaryReassoc configRefuseEarlyBobCorr
  deliverRM injectRM keyIndReductionBudget liftStateT modelPrims paramsIdsWithSpqr
  realUnreachedPrims sessionSchemeFixedSpk stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (BhCliGA cliAddrBudget cliAdvKMPrimCap cliModelPrimsA
  cliSessMPrimCap cliTimeKi cliTimeSess cliWireMin sessionGameAnsBound sessionIOBound)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhClassifyTarget challRSessionTracked
  deliverRSessionTracked gameRSessionTracked oracleImplRSessionTracked smSchemeTrackState
  transmitRSessionTracked)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  challRTrackHalted deliverRTrackHalted gameRTrackHalted initKemFailSessionTrack initKemFailTrack
  oracleImplRTrackHalted sampledSessionPqrOf stepKemFailSend transmitRTrackHalted)
open Computational.Proofs.Hndl.Pqxdh.Defs (hndlPqxdhAdvantageBound hndlRedPrimBudget)
open Computational.Proofs.Hndl.CompCli.Defs (CliKemFailProbHndl CliPqxdhHndlAdvantage
  CliPqxdhHndlFlagProb KeyInd1KeyHndlAdvantage bhHndlKindRedWithSessionTracked
  bhHndlPrefixRedWithSessionTracked guardPostCorrCli pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.CompCli.Composition (
  boolBias_bhE2EHndlExpWithKiSessionTracked_false_le_sum
  boolBias_bhE2EHndlExpWithKiSessionTracked_true_le)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (
  cliGameAdversaryPerInstanceBounded_guardPostCorrCli)
open Computational.Proofs.Hndl.Glue.GameEquivBase (HndlHandshakeAdvClasses
  HndlHandshakeInSecValues HndlHandshakePrimitiveBounds HndlHandshakeRedsInClasses
  compCli_hndl_key_ind_inSec_of_ramLifting compCli_keyInd1KeyHndlBoundAt_of_pqxdh
  hndlCtCollSpecAdv hndlHandshakeBoundForCompCli_le_scalar hndlHkdfPrfPrimRoSpecAdv
  hndlKemCcaPrimRoSpecAdv)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlAdapterEq (
  cliRun_hndl_refines_model_cliDslBA_hop1_excused)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlCliWireBound)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (InSecKeyInd1KeyHndlMPrim
  KeyIndHndlMPrimRAMWithin KeyIndHndlMPrimRAMWithinWords le_inSecKeyInd1KeyHndlMPrim)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRam (flatLink_cli_hndl_keyInd_raw)
open Computational.Proofs.Hndl.WordRAM.CompCli.MultiSessLift (hndl_cli_sessScalarBound_closed)
open Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses (evalSessHndlMPrimInSecs
  sessionHndlScalarBoundMW)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses (
  encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_perInstanceQueryBounds)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)

/-! ## §1. Local `gameRSessionTracked ↔ gameRTrackHalted` & Query-Bound Bridge Helpers -/

section TrackerBridge

private theorem liftM_state_run_hc {τ α : Type} (p : ProbComp α) (tr : τ) :
    (liftM p : StateT τ ProbComp α).run tr = (fun a => (a, tr)) <$> p := by
  show (StateT.lift p).run tr = _
  simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem liftStateT_run_state_hc {σ τ α : Type}
    (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (fun x => (x, tr)) <$> m.run s :=
  liftM_state_run_hc (m.run s) tr

private theorem stateT_lift_run2_hc {σ τ α : Type} (k : StateT τ ProbComp α) (s : σ) (tr : τ) :
    ((StateT.lift k : StateT σ (StateT τ ProbComp) α).run s).run tr =
      k.run tr >>= fun (a, tr') => pure ((a, s), tr') := by
  simp [StateT.run_lift, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp]

private theorem stateT_run2_bind_hc {σ τ α β : Type}
    (m : StateT σ (StateT τ ProbComp) α) (f : α → StateT σ (StateT τ ProbComp) β)
    (s : σ) (tr : τ) :
    ((m >>= f).run s).run tr = (m.run s).run tr >>= fun ((a, s'), tr') => ((f a).run s').run tr' :=
  rfl

private theorem run2_set_pure_eq_hc {σ τ α : Type} (s s' : σ) (tr : τ) (a : α) :
    ((do set s'; pure a : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (do set s'; pure a : StateT σ ProbComp α).run s >>= pure ∘ fun x => (x, tr) := by
  simp [StateT.run_set, StateT.run_pure]

private theorem run2_pure_eq_hc {σ τ α : Type} (s : σ) (tr : τ) (a : α) :
    ((pure a : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (pure a : StateT σ ProbComp α).run s >>= pure ∘ fun x => (x, tr) := by
  simp [StateT.run_pure]

private theorem deliverRM_smSchemeTrackState_eq_hc {τ Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : CryptoGames.Party × C) :
    deliverRM (smSchemeTrackState (τ := τ) sm) cfg q =
      liftStateT (CryptoGames.SM.deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_hc]
  unfold deliverRM CryptoGames.SM.deliverR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  cases s.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_hc, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · dsimp only; repeat split_ifs <;>
        first | exact run2_set_pure_eq_hc .. | exact run2_pure_eq_hc ..
    · dsimp only; repeat split_ifs <;>
        exact run2_set_pure_eq_hc ..

private theorem injectRM_smSchemeTrackState_eq_hc {τ Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg =
      fun q => liftStateT (CryptoGames.SM.injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_hc]
  unfold injectRM CryptoGames.SM.injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_lift, liftM_state_run_hc, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · exact run2_pure_eq_hc ..
    · dsimp only; repeat split_ifs <;>
        first | exact run2_set_pure_eq_hc .. | exact run2_pure_eq_hc ..
  · simp only [↓reduceIte, StateT.run_pure, map_pure]

private theorem transmitRSessionTracked_kemFailCoreTracker_eq_hc
    {St Msg RCoins C : Type} [DecidableEq C]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    transmitRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
        sm Δ qep cfg =
      transmitRTrackHalted F K sm Δ qep cfg := by
  funext ⟨P, m, r⟩; funext s ⟨tr, hw⟩
  unfold transmitRSessionTracked transmitRTrackHalted kemFailCoreTracker
  dsimp only
  change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_hc,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨coins, bad⟩
  rcases s.epMgmt Δ qep P bad with _ | s₁
  · simp only [StateT.run_pure]
  · rw [stateT_run2_bind_hc, stateT_lift_run2_hc, stateT_run2_bind_hc, stateT_lift_run2_hc]
    dsimp only [StateT.run, get, MonadState.get, getThe, MonadStateOf.get, StateT.get]
    simp only [pure_bind]
    cases hcand : (stepKemFailSend F K tr P coins).cand.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl

private theorem challRSessionTracked_kemFailCoreTracker_eq_hc
    {St Msg RCoins C : Type} [DecidableEq C]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    challRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
        sm Δ qep cfg =
      challRTrackHalted F K sm Δ qep cfg := by
  funext ⟨P, m₀, m₁, r⟩; funext s ⟨tr, hw⟩
  unfold challRSessionTracked challRTrackHalted kemFailCoreTracker
  dsimp only
  change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_hc,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨coins, bad⟩
  rcases s.epMgmt Δ qep P bad with _ | s₁
  · simp only [StateT.run_pure]
  · by_cases hsafe : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P)) = true
    · simp only [hsafe, ↓reduceIte, StateT.run_pure]
    · simp only [hsafe, Bool.false_eq_true, ↓reduceIte]
      rw [stateT_run2_bind_hc, stateT_lift_run2_hc, stateT_run2_bind_hc, stateT_lift_run2_hc]
      dsimp only [StateT.run, get, MonadState.get, getThe, MonadStateOf.get, StateT.get]
      simp only [pure_bind]
      cases hcand : (stepKemFailSend F K tr P coins).cand.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [↓reduceIte]; rfl

private theorem deliverRSessionTracked_kemFailCoreTracker_eq_hc
    {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (cfg : ConfigR St Msg C) :
    deliverRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm cfg =
      deliverRTrackHalted F K sm cfg := by
  funext ⟨Q, w⟩
  unfold deliverRSessionTracked deliverRTrackHalted kemFailCoreTracker
  simp only [deliverRM_smSchemeTrackState_eq_hc]
  funext s ⟨tr, hw⟩
  change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_pure,
    liftStateT_run_state_hc, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨res, s'⟩
  cases res with
  | none => rfl
  | some r =>
    cases r with
    | rejected => rfl
    | accepted m t i =>
      cases hidx : hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
      · dsimp only [StateT.run]; rw [hidx]; simp only [pure_bind]; rfl
      · dsimp only [StateT.run]; rw [hidx]; simp only [pure_bind]; rfl

private theorem gameRSessionTracked_kemFailCoreTracker_eq_trackHalted_hc
    {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg (BitVec 512) C) :
    gameRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm Δ qep cfg A =
      gameRTrackHalted sampledSessionPqrOf F K sm Δ qep cfg A := by
  have hImpl :
      oracleImplRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
          sm Δ qep cfg =
        oracleImplRTrackHalted F K sm Δ qep cfg := by
    unfold oracleImplRSessionTracked oracleImplRTrackHalted
    rw [transmitRSessionTracked_kemFailCoreTracker_eq_hc,
      challRSessionTracked_kemFailCoreTracker_eq_hc,
      deliverRSessionTracked_kemFailCoreTracker_eq_hc,
      injectRM_smSchemeTrackState_eq_hc]
  unfold gameRSessionTracked gameRTrackHalted
  refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun b => ?_)
  refine congrArg (($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= ·) (funext fun k => ?_)
  dsimp only
  rw [hImpl]
  dsimp only [kemFailCoreTracker, initKemFailSessionTrack, sampledSessionPqrOf]
  rw [StateT.run_bind]
  generalize
    ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState St Msg C)
              (StateT (KemFailSessionTrack F C) ProbComp)) +
          oracleImplRTrackHalted F K sm Δ qep cfg)
        A).run (initState sm.sendPart k b)).run (initKemFailTrack F k.2.2, []) = p
  exact congrArg (p >>= ·) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem isQueryBoundP_or_add_hc {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ p : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p]
    (hsplit : ∀ t, p t → p₁ t ∨ p₂ t) {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP p (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => trivial
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · exact Or.inr (by have := h₁.1.resolve_left (not_not.mpr hp1); omega)
        · exact Or.inr (by have := h₂.1.resolve_left (not_not.mpr hp2); omega)
      · exact Or.inl hp
    · have k₁ := h₁.2 u
      have k₂ := h₂.2 u
      by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · have _hpos := h₁.1.resolve_left (not_not.mpr hp1)
          simp only [hp1, ite_true] at k₁
          have k₂' : (mx u).IsQueryBoundP p₂ n₂ := k₂.mono (by split <;> omega)
          simpa only [hp, ite_true] using (ih u k₁ k₂').mono (by omega)
        · have _hpos := h₂.1.resolve_left (not_not.mpr hp2)
          simp only [hp2, ite_true] at k₂
          have k₁' : (mx u).IsQueryBoundP p₁ n₁ := k₁.mono (by split <;> omega)
          simpa only [hp, ite_true] using (ih u k₁' k₂).mono (by omega)
      · simp only [hp, ite_false]
        exact (ih u (k₁.mono (by split <;> omega)) (k₂.mono (by split <;> omega))).mono le_rfl

private theorem isGameQuery_bound_of_targetAdvPerInstanceBounded_hc {S : Setup} {ℓ : ℕ}
    {B : OracleComp (unifSpec + CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : TargetAdvPerInstanceBounded B b qStart qs) :
    B.IsQueryBoundP
      (ReductionDsl.isGameQuery (G := CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  rcases hB with ⟨_, _, _, hTot, _, _, hStart, hDr, _⟩
  refine isQueryBoundP_or_add_hc
    (p₁ := fun q =>
      bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true ∨
      bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    (p₂ := fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (fun q hq => by
      rcases q with _ | ((_ | _) | ⟨_, _⟩)
      · exact absurd hq (by simp [ReductionDsl.isGameQuery])
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
    (isQueryBoundP_or_add_hc (fun _ hq => hq) hTot hStart) hDr

end TrackerBridge

/-! ## §2. Master KEM-Generic Word-RAM-Lifted HNDL ELF Headline -/

section MasterHeadlines

/-- **Master KEM-Generic Seam-2-Closed Word-RAM-Lifted HNDL ELF Security Headline:**
For any `CliPqxdhElfCorrect elf` ELF and any `(T_A, D_A)`-bounded native Word-RAM CLI adversary `A`,
unconditionally:
1. Lifts `bhHndlKindRedWithSessionTracked` into a flat Bank-`0..3` native Word-RAM handshake
   witness `advK_ram : BoundedAdv (KeyIndAdversary S) bK` certified in BOTH
   `KeyIndHndlMPrimRAMWithinWords` (at `T_exec, c_exec, W_exec` with
   `T_exec + 64 * c_exec + 12 * W_exec ≤ cliTimeKi ... n_h`) and `KeyIndHndlMPrimRAMWithin` (at
   `T_ki = cliTimeKi ... n_h`, `D_ki = ramLinkFactor * D_A + 2 ^ 29`, `cAdvK = cliAdvKMPrimCap ...`).
2. Discharges all `qStart` pre-compromise sessions unconditionally into `sessionHndlScalarBoundMW`
   over the 7 zero-DDH native Word-RAM symmetric/KDF/multi-wire-AEAD `InSec*MPrim` suprema
   `evalSessHndlMPrimInSecs` (at `T_sess = cliTimeSess ... n_h`,
   `D_sessH = ramLinkFactor * D_A + 2 ^ 33`, `cSess = cliSessMPrimCap ...`), with ZERO random
   oracle, ZERO classical X25519/Gap-DH/XEdDSA/CKA hardness assumptions, real Forward-Secrecy
   `SM.corr` preservation (`guardPostCorrCli`), and ZERO open session membership hypotheses
   (`SessHndlMultiWireRedsInClasses` completely discharged!). -/
theorem cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect
    (elf : ElfImage) (hElf : CliPqxdhElfCorrect elf)
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
    (hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
      (kemKeyGen seed).2.length = 3168)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
             (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
           pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (δ_kem : ℝ≥0∞)
    (hKemBin : SignalPqxdh.KemDeltaCorrect
      (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
      (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    let X := realUnreachedPrims kemKeyGen
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let n_h := hndlCliWireBound S b qStart n
    let bK := keyIndReductionBudget S qStart b
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n_h
    let D_sessH := ramLinkFactor * D_A + 2 ^ 33
    let cSess := cliSessMPrimCap S ℓ qep b qStart qs
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) bK),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (ramLinkFactor * D_A + 2 ^ 29) bK
        c_exec W_exec advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithin ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29) bK
        cAdvK advK_ram.1.run ∧
      CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        2 * KeyInd1KeyHndlAdvantage S P advK_ram.1 +
          (∑ k ∈ Finset.range qStart,
            sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
              (min qep (qs k + 4)) (qs k) x25519Delta
              (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess)) +
          SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
          2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
          2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
            (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  intro X P MP n_h bK T_ki cAdvK T_sess D_sessH cSess
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let Tkr := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
    realPEParams.C.F realPEParams.Q.K
  let ki := pqxdhKeyIndImpl1KeyHndl S P
  let B_A := cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)
  have hK_tot := encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
    (K := realPEParams.Q.K) rfl
  have hP := cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl
  have hFitsDA : Fits w (ramLinkFactor * D_A) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hFitsD
  -- 1. Binary-to-model HNDL refinement at `B_A := cliDslBA_hop1 ... (guardPostCorrCli A)`
  have hRef := cliRun_hndl_refines_model_cliDslBA_hop1_excused S ℓ
    (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams
    (hElf X).1 hK_tot hP δ_kem hKemBin x25519Dh x25519EncPt qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey
    x25519Dh_zero aes256Dec_aes256Enc b qStart qs A hA_inst
  -- 2. Hop 1 + Hop 2 decomposition of `bhE2EHndlExpWithKiSessionTracked` on `B_A`
  have hB : TargetAdvPerInstanceBounded B_A b qStart qs :=
    (cliDslBA_hop1_perInstanceQueryBounds S ℓ (guardPostCorrCli A) b qStart qs
      (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA_inst)).1
  have hHop1 := boolBias_bhE2EHndlExpWithKiSessionTracked_true_le Tkr P realPEParams.C
    realPEParams.Q.K qep x25519DecT x25519EncT B_A
  have hStart : B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart := hB.2.2.2.2.2.2.1
  have hQTot := isGameQuery_bound_of_targetAdvPerInstanceBounded_hc hB
  have hHop2 := boolBias_bhE2EHndlExpWithKiSessionTracked_false_le_sum Tkr P realPEParams.C
    realPEParams.Q.K qep x25519DecT x25519EncT qStart qTot B_A hStart hQTot
  -- 3. Unconditional flat Bank-`0..3` Word-RAM handshake lift (`HndlKindRam`)
  obtain ⟨T_exec, c_exec, W_exec, advK_ram, hT_sl, hc_le, _, _, hWords, hMPrim, hAdvEq, _, _⟩ :=
    flatLink_cli_hndl_keyInd_raw S ℓ hS X hP qep hℓ b qStart qs w n T_A D_A hWin hnMin hW
      hFitsD A hA_inst hA_ram
  -- 4. Unconditional flat Bank-`0..3` Word-RAM multi-session lift (`MultiSessLift`)
  have hSessSum :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp
            ((bhHndlPrefixRedWithSessionTracked Tkr P ki realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false) >>= fun o =>
          Prod.fst <$> gameRSessionTracked Tkr
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr realPEParams.C
                (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K) o.1.idA o.1.idB)
              ℓ o.1.spkCoins)
            (2 + 1) qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
            ((bhHndlPrefixRedWithSessionTracked Tkr P ki realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT k).eval2 o.2 flip qTot false)].boolBias) ≤
      ∑ k ∈ Finset.range qStart,
        sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
          (min qep (qs k + 4)) (qs k) x25519Delta
          (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess) := by
    refine Finset.sum_le_sum fun k hk => iSup_le fun flip => ?_
    have hk_lt : k < qStart := Finset.mem_range.mp hk
    let oa := stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked Tkr P ki realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false)
    have hTr :
        (oa >>= fun o =>
          Prod.fst <$> gameRSessionTracked Tkr
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr realPEParams.C
                (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K) o.1.idA o.1.idB)
              ℓ o.1.spkCoins)
            (2 + 1) qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
            ((bhHndlPrefixRedWithSessionTracked Tkr P ki realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) =
        (oa >>= fun o =>
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr realPEParams.C
                (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K) o.1.idA o.1.idB)
              ℓ o.1.spkCoins)
            3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
            ((bhHndlPrefixRedWithSessionTracked Tkr P ki realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) := by
      refine congrArg (oa >>= ·) (funext fun o => ?_)
      rw [gameRSessionTracked_kemFailCoreTracker_eq_trackHalted_hc]
    rw [hTr]
    exact hndl_cli_sessScalarBound_closed S ℓ hS X hP qep hℓ b qStart qs hq32
      w n T_A D_A hWin hnMin hW hFitsDA A hA_inst hA_ram k hk_lt flip
  have hModel :
      𝒟[Computational.Proofs.Hndl.CompCli.Defs.bhE2EHndlExpWithKiSessionTracked Tkr true S P ki
          realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT B_A].boolBias ≤
        2 * KeyInd1KeyHndlAdvantage S P advK_ram.1 +
          ∑ k ∈ Finset.range qStart,
            sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
              (min qep (qs k + 4)) (qs k) x25519Delta
              (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess) := by
    exact hHop1.trans (add_le_add
      (mul_le_mul_of_nonneg_left hAdvEq.le (by positivity))
      (hHop2.trans hSessSum))
  refine ⟨T_exec, c_exec, W_exec, advK_ram, hT_sl, hc_le, hWords, hMPrim, ?_⟩
  refine hRef.trans ?_
  gcongr

/-! ## §3. Round-3 Kyber-1024 Binary Headlines (`CliPqxdhBinaryCorrect bytes`) -/

/-- **Seam-2-Closed Word-RAM-Lifted HNDL Binary Headline (Parameterized on
`HndlHandshakeRedsInClasses`):**
For any ELF binary `bytes` satisfying the unmodified Lemma-4 theorem `CliPqxdhBinaryCorrect bytes`
(instantiable at `cliElfBytes` in one line via `libsignal_cli_pq_binary_correct_proof`), closes
**Seam 2** unconditionally (all `qStart` zero-DDH pre-compromise sessions lifted to the 7 native
Word-RAM `InSec*MPrim` suprema `evalSessHndlMPrimInSecs` at `D_sessH = ramLinkFactor * D_A + 2 ^ 33`,
and `bhHndlKindRedWithSessionTracked` lifted to a flat Bank-`0..3` native Word-RAM handshake
adversary `advK_ram` at `D_ki = ramLinkFactor * D_A + 2 ^ 29`), parameterized ONLY on
`HndlHandshakeRedsInClasses` on the Word-RAM `advK_ram` witness. See
`EndToEndHeadline.cliPqxdhHndlSecure_wordRAM_endToEnd_of_binaryCorrect` for the 100% unconditional
end-to-end Word-RAM theorem closing both legs directly into `pqxdhHndlKeyIndMPrimBoundδ` and
`evalSessHndlMPrimInSecs`. -/
theorem cliPqxdhHndlSecure_sessRamLifted_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ) (_hS : SetupFits32 S)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (w n T_A D_A : ℕ) (_hWin : RAMWordWindow w) (_hnMin : cliWireMin ≤ n)
        (_hW : RAMWidthOK w
          (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
          (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
        (_hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
        (clsH : HndlHandshakeAdvClasses)
        (H : HndlHandshakeInSecValues)
        (_hH : HndlHandshakePrimitiveBounds
          (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams) clsH H)
        (_hClsH :
          let X := realUnreachedPrims kyber1024KemKeyGen
          let P := modelPrims X realPEParams
          let MP := cliModelPrimsA ℓ P
          let n_h := hndlCliWireBound S b qStart n
          let bK := keyIndReductionBudget S qStart b
          let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
          let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
          ∀ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) bK),
            T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki →
            c_exec ≤ cAdvK →
            KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (ramLinkFactor * D_A + 2 ^ 29) bK
              c_exec W_exec advK_ram.1.run →
            KeyIndHndlMPrimRAMWithin ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29) bK
              cAdvK advK_ram.1.run →
            HndlHandshakeRedsInClasses S bK advK_ram.1 clsH)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
          (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
          (cliGameAdversaryReassoc A)),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let MP := cliModelPrimsA ℓ P
        let n_h := hndlCliWireBound S b qStart n
        let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n_h
        let D_sessH := ramLinkFactor * D_A + 2 ^ 33
        let cSess := cliSessMPrimCap S ℓ qep b qStart qs
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlPqxdhAdvantageBound S (ε + 1 / 2 ^ 112) H.kemIndCca H.kemIndCca H.hkdfPrf +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta
                (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  refine ⟨elf, hParse, hElf, ?_⟩
  intro S ℓ hS hKemColl ε hGap qep hℓ b qStart qs hq32 w n T_A D_A hWin hnMin hW hFitsD
    clsH H hH hClsH A hA_inst hA_ram
  obtain ⟨T_exec, c_exec, W_exec, advK_ram, hT_sl, hc_le, hWords, hMPrim, hBase⟩ :=
    cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect elf hElf S ℓ hS kyber1024KemKeyGen
      hKemValid hKemColl (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) qep hℓ b qStart qs hq32
      w n T_A D_A hWin hnMin hW hFitsD A hA_inst hA_ram
  have hWf := cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen hKemValid hKemColl
  have hKi1 := compCli_keyInd1KeyHndlBoundAt_of_pqxdh S
    (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
    hWf (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) (keyIndReductionBudget S qStart b)
    advK_ram.1 advK_ram.2
  have hKi2 := hndlHandshakeBoundForCompCli_le_scalar S
    (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
    (ε + 1 / 2 ^ 112) (keyIndReductionBudget S qStart b) advK_ram.1 clsH H hH
    (hClsH T_exec c_exec W_exec advK_ram hT_sl hc_le hWords hMPrim)
  have hKi := hKi1.trans hKi2
  refine hBase.trans ?_
  gcongr

/-- **Seam-2-Closed `#1580` `InSecKemIndCca` / `InSecHkdfPrf` Word-RAM Seam Headline:**
Directly targets `#1580`'s `(w_h, T_h, D_h)`-bounded `InSecKemIndCca` and `InSecHkdfPrf` suprema
together with the unconditionally closed 7-primitive zero-DDH Word-RAM session suprema
`evalSessHndlMPrimInSecs`, parameterized ONLY on `KemIndCcaNativeRAMWithin` /
`HkdfPrfNativeRAMWithin` on the flat Word-RAM `advK_ram` witness plus `CliPqxdhBinaryCorrect bytes`. -/
theorem cliPqxdhHndlSecure_sessRamLifted_ramSeam_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ) (_hS : SetupFits32 S)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (w n T_A D_A : ℕ) (_hWin : RAMWordWindow w) (_hnMin : cliWireMin ≤ n)
        (_hW : RAMWidthOK w
          (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
          (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
        (_hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
        (w_h T_h D_h q_dec q_prf q_prim : ℕ)
        (_hq_dec : (keyIndReductionBudget S qStart b).q_total ≤ q_dec)
        (_hq_prf : (keyIndReductionBudget S qStart b).q_total ≤ q_prf)
        (_hq_prim1 : 1 ≤ q_prim)
        (_hq_prim : hndlRedPrimBudget S (keyIndReductionBudget S qStart b) ≤ q_prim)
        (_hRamH :
          let X := realUnreachedPrims kyber1024KemKeyGen
          let P := modelPrims X realPEParams
          let MP := cliModelPrimsA ℓ P
          let n_h := hndlCliWireBound S b qStart n
          let bK := keyIndReductionBudget S qStart b
          let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
          let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
          ∀ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) bK),
            T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki →
            c_exec ≤ cAdvK →
            KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (ramLinkFactor * D_A + 2 ^ 29) bK
              c_exec W_exec advK_ram.1.run →
            KeyIndHndlMPrimRAMWithin ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29) bK
              cAdvK advK_ram.1.run →
            KemIndCcaNativeRAMWithin w_h T_h D_h hndlCtCollSpecAdv ∧
            KemIndCcaNativeRAMWithin w_h T_h D_h (hndlKemCcaPrimRoSpecAdv S bK advK_ram.1) ∧
            HkdfPrfNativeRAMWithin w_h T_h D_h (hndlHkdfPrfPrimRoSpecAdv S bK advK_ram.1))
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
          (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
          (cliGameAdversaryReassoc A)),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let MP := cliModelPrimsA ℓ P
        let n_h := hndlCliWireBound S b qStart n
        let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n_h
        let D_sessH := ramLinkFactor * D_A + 2 ^ 33
        let cSess := cliSessMPrimCap S ℓ qep b qStart qs
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlPqxdhAdvantageBound S (ε + 1 / 2 ^ 112)
                (InSecKemIndCca P w_h T_h D_h q_dec q_prim)
                (InSecKemIndCca P w_h T_h D_h q_dec q_prim)
                (InSecHkdfPrf P w_h T_h D_h q_prf q_prim) +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta
                (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  refine ⟨elf, hParse, hElf, ?_⟩
  intro S ℓ hS hKemColl ε hGap qep hℓ b qStart qs hq32 w n T_A D_A hWin hnMin hW hFitsD
    w_h T_h D_h q_dec q_prf q_prim hq_dec hq_prf hq_prim1 hq_prim hRamH A hA_inst hA_ram
  obtain ⟨T_exec, c_exec, W_exec, advK_ram, hT_sl, hc_le, hWords, hMPrim, hBase⟩ :=
    cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect elf hElf S ℓ hS kyber1024KemKeyGen
      hKemValid hKemColl (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) qep hℓ b qStart qs hq32
      w n T_A D_A hWin hnMin hW hFitsD A hA_inst hA_ram
  have hWf := cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen hKemValid hKemColl
  obtain ⟨hRamCt, hRamKem, hRamPrf⟩ := hRamH T_exec c_exec W_exec advK_ram hT_sl hc_le hWords hMPrim
  have hKi := compCli_hndl_key_ind_inSec_of_ramLifting S
    (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
    hWf (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) (keyIndReductionBudget S qStart b) advK_ram
    w_h T_h D_h q_dec q_prf q_prim hq_dec hq_prf hq_prim1 hq_prim hRamCt hRamKem hRamPrf
  refine hBase.trans ?_
  gcongr

/-- **100% Unconditional Word-RAM-to-Word-RAM HNDL Binary Headline (Zero Open Handshake-Class
or Session-Class Hypotheses):**
For any ELF binary `bytes` satisfying `CliPqxdhBinaryCorrect bytes` and any `(T_A, D_A)`-bounded
native Word-RAM CLI adversary `A`, unconditionally bounds `CliPqxdhHndlAdvantage` directly by
`2 * InSecKeyInd1KeyHndlMPrim` (at `T_ki = cliTimeKi ... n_h`, `D_ki = ramLinkFactor * D_A + 2 ^ 29`,
`cAdvK = cliAdvKMPrimCap ...`) plus the `qStart`-session zero-DDH bound over the 7 native Word-RAM
`InSec*MPrim` suprema (`evalSessHndlMPrimInSecs` at `D_sessH = ramLinkFactor * D_A + 2 ^ 33`), plus
Kyber-1024 decapsulation-failure and `SampleNTT` excused-abort terms. -/
theorem cliPqxdhHndlSecure_sessRamLifted_inSecHndlMPrim_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ) (_hS : SetupFits32 S)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (w n T_A D_A : ℕ) (_hWin : RAMWordWindow w) (_hnMin : cliWireMin ≤ n)
        (_hW : RAMWidthOK w
          (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
          (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
        (_hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
          (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
          (cliGameAdversaryReassoc A)),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let MP := cliModelPrimsA ℓ P
        let n_h := hndlCliWireBound S b qStart n
        let bK := keyIndReductionBudget S qStart b
        let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
        let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
        let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n_h
        let D_sessH := ramLinkFactor * D_A + 2 ^ 33
        let cSess := cliSessMPrimCap S ℓ qep b qStart qs
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * InSecKeyInd1KeyHndlMPrim ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29)
                bK cAdvK +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta
                (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  refine ⟨elf, hParse, hElf, ?_⟩
  intro S ℓ hS hKemColl ε hGap qep hℓ b qStart qs hq32 w n T_A D_A hWin hnMin hW hFitsD
    A hA_inst hA_ram
  obtain ⟨_, _, _, advK_ram, _, _, _, hMPrim, hBase⟩ :=
    cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect elf hElf S ℓ hS kyber1024KemKeyGen
      hKemValid hKemColl (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) qep hℓ b qStart qs hq32
      w n T_A D_A hWin hnMin hW hFitsD A hA_inst hA_ram
  have hKi := le_inSecKeyInd1KeyHndlMPrim
    (MP := cliModelPrimsA ℓ (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams))
    advK_ram hMPrim
  refine hBase.trans ?_
  gcongr
  exact hKi

end MasterHeadlines

/-! ## §4. Ground `0`-Binder Regime A (`w = 64`) & Regime B (`w = 192`) Satisfiability Witnesses -/

section NonVacuityWitnesses

/-- **Ground `0`-binder Regime A (`w = 64, n = 2 ^ 20, D_A = 1024, qStart = 4, ℓ = 32`) witness**
confirming simultaneous non-vacuity of every side condition of
`cliPqxdhHndlSecure_sessRamLifted_of_binaryCorrect` at standard 64-bit word width. -/
theorem hndlCliRam_witness_regimeA_w64 :
    let S0 : Setup :=
      { N_id := 4, N_recv := 2, N_opk := 2, N_no_opk := 2, N_send_opk := 2, N_send_no_opk := 2 }
    let b0 : QueryBudget := { q_ro := 8, q_roRoot := 0, q_total := 16, q_on := 16 }
    let qs0 : ℕ → ℕ := fun _ => 4
    let n_h := hndlCliWireBound S0 b0 4 (2 ^ 20)
    SetupFits32 S0 ∧
    (32 : ℕ) < 10 ^ 6 ∧
    (∀ k < 4, 2 * (qs0 k + 1) + 25002 < 2 ^ 32) ∧
    RAMWordWindow 64 ∧
    cliWireMin ≤ 2 ^ 20 ∧
    RAMWidthOK 64 (16 * cliAddrBudget S0 32 10 b0 4 qs0 1000 n_h) (sessionIOBound 32 10 n_h) ∧
    Fits 64 (ramLinkFactor * 1024 + 2 ^ 29) := by
  dsimp only
  refine ⟨by unfold SetupFits32; decide, by decide, fun k _ => by omega,
    ⟨by decide, by decide⟩, by unfold cliWireMin; decide,
    by unfold RAMWidthOK; decide,
    by unfold Fits ramLinkFactor; decide⟩

/-- **Ground `0`-binder Regime B (`w = 192, n = 2 ^ 100, D_A = 2 ^ 100, qStart = 8, ℓ = 32`)
witness** confirming simultaneous non-vacuity of every side condition of
`cliPqxdhHndlSecure_sessRamLifted_of_binaryCorrect` in the wide-word regime. -/
theorem hndlCliRam_witness_regimeB_w192 :
    let S0 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b0 : QueryBudget := { q_ro := 64, q_roRoot := 0, q_total := 256, q_on := 256 }
    let qs0 : ℕ → ℕ := fun _ => 16
    let n_h := hndlCliWireBound S0 b0 8 (2 ^ 100)
    SetupFits32 S0 ∧
    (32 : ℕ) < 10 ^ 6 ∧
    (∀ k < 8, 2 * (qs0 k + 1) + 25002 < 2 ^ 32) ∧
    RAMWordWindow 192 ∧
    cliWireMin ≤ 2 ^ 100 ∧
    RAMWidthOK 192 (16 * cliAddrBudget S0 32 10 b0 8 qs0 1000 n_h) (sessionIOBound 32 10 n_h) ∧
    Fits 192 (ramLinkFactor * 2 ^ 100 + 2 ^ 29) := by
  dsimp only
  refine ⟨by unfold SetupFits32; decide, by decide, fun k _ => by omega,
    ⟨by decide, by decide⟩, by unfold cliWireMin; decide,
    by unfold RAMWidthOK; decide,
    by unfold Fits ramLinkFactor; decide⟩

end NonVacuityWitnesses

end Computational.Proofs.Hndl.WordRAM.CompCli.HeadlineClosed
