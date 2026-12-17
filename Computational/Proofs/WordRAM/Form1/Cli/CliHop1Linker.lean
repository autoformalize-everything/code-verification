/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import supportHonest, liftPred, clsPredTwoSum
import Computational.Proofs.LibsignalCli.CliKemFailCoupling
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.MainHaltedOnline
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256
import VCVio.EvalDist.ProbabilityBounds

/-!
# Hop-1 Native Word-RAM CLI Adapter Linker (`CliHop1Linker`, A2)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum ramTime)
open _root_.MainSecurity.BitCodec (encode)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery KeyIndResponse KeyIndState
  Primitives QueryBudget Setup keyIndSpec pqxdhKeyIndImpl1KeyReal)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.SM (ConfigR deliverR injectR)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (BHDRCtlQuery Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  L_bh SampledSessionKey UnreachedPqxdhPrimitives bhDecodePreKeyMsgE bhE2EDrvInstClean
  bhE2EInstIkACorr bhIsBobRecvSMQuery bhKindCounts bhQueryKind bhTargetGameSpec
  cliGameAdversaryReassoc cliGameSmSpec deliverRM injectRM liftStateT modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliAddrBudget cliModelPrimsA cliTimeAdapted modelAddrBudget mprimAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG)
open Computational.Proofs.LibsignalCli.CliKemFailCoupling (exists_cliKemFail_e2eCoinLogged_bound)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.MainHaltedCoupling (bhDecodeSmWireQuery
  bhE2EDrvImplWithSessionTracked bhE2EStepLocalSmSessionTracked challRSessionTracked
  cliE2EExpWithKiCoinLogged deliverRSessionTracked kemFailBadLog oracleImplRSessionTracked
  transmitRSessionTracked validBadLog_kemFailBadLog)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker
  validSessionHaltTracker_kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedOnline
  (cliE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhE2EExpWithKiSessionTracked
  smSchemeTrackState)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
  (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_nat lawfulBitCodec_prod
  lawfulBitCodec_sum)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (x25519Pt_encode_le_512)
open Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh (CliHaltedPointwiseCoupled)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (AllKiQueriesFit cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliE2EExpWithKiCoinLogged_cliDslBA_hop1_eq_L_bh)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  BhAnsWordWFSat bhAnsBudgetTight eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery lawful_sessionId)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_libsignalMsgPublicPart
  lawful_party lawful_publicKey)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)
open SessionPrim (sessPrimImpl)

private def toCouplingTrackerLinker {St Msg Coins C Key τ : Type}
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker St Msg Coins C Key τ where
  init := T.init
  checkSend s₁ P coins tr := let r := T.onSend s₁ P coins tr; (r.1, r.2.1)
  commitSend s₁ P coins ct tr := (T.onSend s₁ P coins tr).2.2 ct
  onDeliver := T.onDeliver

private theorem validSessionHaltTracker_toCouplingLinker {St Msg Coins C Key τ : Type}
    {badGlobal : List Coins → Bool}
    {T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop}
    (hT : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.ValidSessionHaltTracker badGlobal T TrInv) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.ValidSessionHaltTracker badGlobal
      (toCouplingTrackerLinker T) TrInv :=
  ⟨hT.inv_init, hT.inv_mono, hT.inv_deliver, hT.send_good⟩

private theorem liftM_state_run_lk {τ α : Type} (p : ProbComp α) (tr : τ) :
    (liftM p : StateT τ ProbComp α).run tr = (fun a => (a, tr)) <$> p := by
  show (StateT.lift p).run tr = _; simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem liftStateT_run_state_lk {σ τ α : Type} (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr = (fun x => (x, tr)) <$> m.run s :=
  liftM_state_run_lk (m.run s) tr

private theorem rawState_run_lk {τ α : Type} (f : τ → ProbComp (α × τ)) (tr : τ) :
    StateT.run f tr = f tr := rfl
private theorem raw_set_bind_lk {τ β : Type} (x : τ) (f : PUnit → StateT τ ProbComp β) (tr : τ) :
    (set x >>= f) tr = (f ()).run x := rfl
private theorem raw_pure_apply_lk {τ α : Type} (a : α) (tr : τ) :
    (pure a : StateT τ ProbComp α) tr = pure (a, tr) := rfl

private theorem deliverRM_track_eq_lk {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM (smSchemeTrackState (τ := τ) sm) cfg q = liftStateT (deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr; rw [liftStateT_run_state_lk]
  unfold deliverRM deliverR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  cases s.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only; simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_lk,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨_, _, _, _⟩ <;> dsimp only <;> (try split_ifs) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, Function.comp_apply, pure_bind]

private theorem injectRM_track_eq_lk {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg =
      fun q => liftStateT (injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr; rw [liftStateT_run_state_lk]
  unfold injectRM injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
      liftM_state_run_lk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨_, _, _, _⟩ <;> dsimp only <;> (try split_ifs) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, Function.comp_apply, pure_bind]
  · simp [StateT.run_pure, map_eq_bind_pure_comp]

local macro "track_send_tail" e:term : tactic =>
  `(tactic| (
    cases hbad : $e <;>
      (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
       simp [hbad, raw_set_bind_lk, raw_pure_apply_lk, rawState_run_lk, StateT.run_bind,
          StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc])))

private theorem bhE2EExpWithKiSessionTracked_coupling_eq_lk {τ : Type} {ℓ : ℕ}
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EExpWithKiSessionTracked (toCouplingTrackerLinker T) secb S P ki C K qep decT encT B =
      bhE2EExpWithKiSessionTracked T secb S P ki C K qep decT encT B := by
  have hTr : ∀ {RCoins} (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (Δ : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      transmitRSessionTracked (toCouplingTrackerLinker T) sm Δ qep cfg =
        Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked T sm Δ qep cfg := by
    intro RCoins sm Δ cfg; rcases T with ⟨init, onSend, onDeliver⟩; funext ⟨P, m, r⟩ s tr
    unfold transmitRSessionTracked Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked toCouplingTrackerLinker
    dsimp only; change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_lk, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨coins, bad⟩; rcases s.epMgmt Δ qep P bad with _ | s₁ <;> dsimp only
    track_send_tail (onSend s₁ P coins tr).1
  have hCh : ∀ {RCoins} (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (Δ : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      challRSessionTracked (toCouplingTrackerLinker T) sm Δ qep cfg =
        Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked T sm Δ qep cfg := by
    intro RCoins sm Δ cfg; rcases T with ⟨init, onSend, onDeliver⟩; funext ⟨P, m₀, m₁, r⟩ s tr
    unfold challRSessionTracked Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked toCouplingTrackerLinker
    dsimp only; change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_lk, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨coins, bad⟩; rcases s.epMgmt Δ qep P bad with _ | s₁ <;> dsimp only
    cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    track_send_tail (onSend s₁ P coins tr).1
  have hDl : ∀ {RCoins} [SampleableType RCoins]
      (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      deliverRSessionTracked (toCouplingTrackerLinker T) sm cfg =
        Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked T sm cfg := by
    intro RCoins _ sm cfg; funext ⟨P, c⟩
    unfold deliverRSessionTracked Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked
    simp only [deliverRM_track_eq_lk]; ext s tr
    simp only [toCouplingTrackerLinker, StateT.run_bind, StateT.run_get, StateT.run_lift,
      StateT.run_set, StateT.run_pure, liftStateT_run_state_lk, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_apply]
    simp [rawState_run_lk]
  have hOr : ∀ {RCoins} [SampleableType RCoins]
      (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (Δ : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      oracleImplRSessionTracked (toCouplingTrackerLinker T) sm Δ qep cfg =
        Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.oracleImplRSessionTracked T sm Δ qep cfg := by
    intro RCoins _ sm Δ cfg
    unfold oracleImplRSessionTracked Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.oracleImplRSessionTracked
    rw [hTr, hCh, hDl, injectRM_track_eq_lk]
  have hDrv : bhE2EDrvImplWithSessionTracked (toCouplingTrackerLinker T) P ki C K qep decT encT =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT := by
    funext q; rcases q with _ | ((_ | _) | ⟨i, sq⟩)
    · rfl
    · rfl
    · rfl
    · dsimp only [bhE2EDrvImplWithSessionTracked,
        Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2EDrvImplWithSessionTracked]
      congr 1; funext σH
      unfold bhE2EStepLocalSmSessionTracked
        Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2EStepLocalSmSessionTracked; dsimp only
      by_cases hClean : (!bhE2EDrvInstClean σH.1 i) = true
      · simp only [hClean, ↓reduceIte]
      · simp only [hClean, Bool.false_eq_true, ↓reduceIte]
        cases σH.1.insts[i]? with | none => rfl | some d =>
        cases σH.1.instMeta[i]? with | none => rfl | some im =>
        dsimp only
        by_cases hEarly : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σH.1 d) = true
        · simp only [hEarly, ↓reduceIte]
        · simp only [hEarly, Bool.false_eq_true, ↓reduceIte]
          cases d.gs with | none => rfl | some _ =>
          have hInit : (toCouplingTrackerLinker T).init = T.init := rfl
          simp only [hInit, hOr]
          rcases sq with (((_ | _) | ⟨pD, cD⟩) | ⟨pI, cI⟩) | _ <;> try rfl
          · cases pD <;> dsimp only [bhDecodeSmWireQuery]
            · cases (bhDecodePreKeyMsgE cD).isSome <;> rfl
            · cases im.bobAccepted <;> (cases bhDecodePreKeyMsgE cD with
                | none => rfl | some _ => dsimp only; first | rfl | (split_ifs <;> rfl))
          · cases pI <;> dsimp only [bhDecodeSmWireQuery]
            · cases (bhDecodePreKeyMsgE cI).isSome <;> rfl
            · cases im.bobAccepted
              · rfl
              · cases bhDecodePreKeyMsgE cI with
                | none => rfl | some _ => dsimp only; first | rfl | (split_ifs <;> rfl)
  unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EExpWithKiSessionTracked bhE2EExpWithKiSessionTracked; rw [hDrv]

theorem cliHaltedPointwiseCoupled_cliDslBA_hop1 (S : Setup) (ℓ : ℕ)
    (X : UnreachedPqxdhPrimitives) (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512)) (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliHaltedPointwiseCoupled S ℓ X qep A (cliDslBA_hop1 S ℓ b qStart A) := by
  intro run₀ hCli₀ δ_kem hKemBin
  let Wp := realPEParams; let B_A := cliDslBA_hop1 S ℓ b qStart A
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := Wp.Q.K) rfl
  obtain ⟨δ_extra, hδ_le, hCliCoupl⟩ := exists_cliKemFail_e2eCoinLogged_bound S ℓ run₀ X Wp
    hCli₀ hK_tot hP δ_kem hKemBin x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey
    x25519Dh_zero aes256Dec_aes256Enc b qStart qs hq32 A hA
  refine ⟨δ_extra, hδ_le, fun v => ?_⟩
  have hT := validSessionHaltTracker_kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ)
    (C := Bytes) Wp.C.F Wp.Q.K
  have hOnline :=
    cliE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr
      (validBadLog_kemFailBadLog Wp.Q.K) (validSessionHaltTracker_toCouplingLinker hT)
      true S (modelPrims X Wp) (pqxdhKeyIndImpl1KeyReal S (modelPrims X Wp)) Wp.C Wp.Q.K qep
      x25519DecT x25519EncT B_A v
  dsimp only [kemFailBadLog, B_A] at hOnline
  have hEqAd : cliE2EExpWithKiCoinLogged true S (modelPrims X Wp)
      (pqxdhKeyIndImpl1KeyReal S (modelPrims X Wp)) Wp.C Wp.Q.K ℓ qep x25519DecT x25519EncT B_A =
    Computational.Proofs.LibsignalCli.CliKemFailCoupling.cliE2EExpWithKiCoinLogged true S (modelPrims X Wp)
      (pqxdhKeyIndImpl1KeyReal S (modelPrims X Wp)) Wp.C Wp.Q.K ℓ qep x25519DecT x25519EncT
      ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
        (fun _ => cliGameAdversaryReassoc A) ()) :=
    cliE2EExpWithKiCoinLogged_cliDslBA_hop1_eq_L_bh S (modelPrims X Wp) Wp.C Wp.Q.K ℓ qep b qStart qs A hA
  rw [hEqAd, bhE2EExpWithKiSessionTracked_coupling_eq_lk, prEvent_eq_evalDist_singleton] at hOnline
  exact (hCliCoupl v).trans (add_le_add hOnline le_rfl)

theorem allBhKiQueriesFit_cliDslBA_hop1 (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllBhKiQueriesFit S ℓ n (cliDslBA_hop1 S ℓ b qStart A) := by
  have hKi := (cliDslBA_hop1_allQueriesFit S ℓ qep n b qStart A hFitA).2.1
  generalize cliDslBA_hop1 S ℓ b qStart A = oa at hKi ⊢
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t _ ih =>
    rcases t with _ | (kq | _) | _
    · exact fun v => ih v (hKi v)
    · exact ⟨hKi.1, fun v => ih v (hKi.2 v)⟩
    · exact ⟨trivial, fun v => ih v (hKi.2 v)⟩
    · exact ⟨trivial, fun v => ih v (hKi.2 v)⟩

theorem lawful_bhCliGA_domain (S : Setup) (ℓ : ℕ) : LawfulBitCodec (BhCliGA S ℓ).Domain := by
  have hCtl : LawfulBitCodec (BHDRCtlQuery S) := fun (.startDR sid) rest => by
    change Option.map (fun x => (BHDRCtlQuery.startDR x.1, x.2)) (BitCodec.decode (encode sid ++ rest)) = _
    rw [lawful_sessionId S sid rest]; rfl
  have hSmDom : LawfulBitCodec (cliGameSmSpec ℓ (BitVec 512)).Domain := by
    have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; have := lawful_party
    lawful_codec
  exact lawfulBitCodec_sum (lawfulBitCodec_sum (lawful_keyIndQuery S) hCtl)
    (lawfulBitCodec_prod lawfulBitCodec_nat hSmDom)

private theorem encode_sm_sigma_none {St Msg PQC C : Type}
    [BitCodec St] [BitCodec Msg] [BitCodec PQC] [BitCodec C]
    (sq : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain) :
    ∃ dAns : (_root_.CryptoGames.SM.spec St Msg PQC C).Range sq,
      encode (⟨sq, dAns⟩ : Σ q' : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain,
        (_root_.CryptoGames.SM.spec St Msg PQC C).Range q') = encode sq ++ [false] := by
  rcases sq with (((_ | _) | _) | _) | _ <;> exact ⟨none, by
    first
    | (change false :: false :: false :: false :: (_ ++ [false]) = _; simp)
    | (change false :: false :: false :: true :: (_ ++ [false]) = _; simp)
    | (change false :: false :: true :: (_ ++ [false]) = _; simp)
    | (change false :: true :: (_ ++ [false]) = _; simp)
    | (change true :: (_ ++ [false]) = _; simp)⟩

theorem shortAnsNonemptyAt_hop1 (S : Setup) (ℓ : ℕ) (P₀ : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P₀) (hSpqr : SpqrOutBounded P₀) :
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) := by
  let W1 := MPrimGA ℓ X25519Pt; let W2 := BhGA S ℓ
  let b1 := mprimAnsBudget (Pt := X25519Pt) ℓ; let b2 := bhAnsBudgetTight S ℓ
  intro q; rcases q with mq | ((kq | cq) | ⟨idx, sq⟩)
  · let MP := cliModelPrimsA ℓ P₀
    have hFit := mprim_shortAnsAt ℓ X25519Pt x25519Pt_encode_le_512 MP hP hSpqr
    obtain ⟨a, ha⟩ := ((SignalPqxdh.primImpl MP.P +
      sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
        MP.sP.lam) mq).support_nonempty
    exact ⟨a, (shortAnsAt_sum_inl_iff W1 W2 b1 b2 mq a).2 (hFit mq a ha)⟩
  · refine ⟨KeyIndResponse.noneResp, (shortAnsAt_sum_inr_iff W1 W2 b1 b2 (.inl (.inl kq)) _).2 ?_⟩
    have hNone : encode KeyIndResponse.noneResp = [false, false] := by
      simp [encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits]
    change (false :: false :: (encode kq ++ encode KeyIndResponse.noneResp)).length ≤
      (false :: false :: encode kq).length + 2 ^ 17
    simp only [hNone, List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨(none : (BhG S ℓ).Range (.inl (.inr cq))), (shortAnsAt_sum_inr_iff W1 W2 b1 b2 (.inl (.inr cq)) none).2 ?_⟩
    change (false :: true :: (encode cq ++ [false])).length ≤ (false :: true :: encode cq).length + 2 ^ 17
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · obtain ⟨dAns, hdAns⟩ := encode_sm_sigma_none sq
    refine ⟨dAns, (shortAnsAt_sum_inr_iff W1 W2 b1 b2 (.inr (idx, sq)) dAns).2 ?_⟩
    have h1 : 1 ≤ b2 (.inr ⟨idx, sq⟩) := by rcases sq with (((_ | _) | _) | _) | _ <;> dsimp only [b2, bhAnsBudgetTight] <;> omega
    change (true :: (encode idx ++ encode (⟨sq, dAns⟩ :
        Σ q' : (_root_.CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain,
          (_root_.CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q'))).length ≤
      (true :: (encode idx ++ encode sq)).length + b2 (.inr ⟨idx, sq⟩)
    simp only [hdAns, List.length_cons, List.length_append, List.length_nil]; omega

theorem bhAnsBudgetTight_le_sessionGameAnsBound (S : Setup) (ℓ qep n : ℕ) (q : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ q ≤ sessionGameAnsBound ℓ qep n := by
  unfold sessionGameAnsBound sessionAnsSlack
  rcases q with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> (dsimp only [bhAnsBudgetTight]; omega)

theorem cliAddrBudget_lt_bank_and_ramWidthOK (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n T_A : ℕ) (hwWin : RAMWordWindow w)
    (hwOK : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR; let c := cliAdapterStepCostMin S ℓ b qStart qDR
    let nIO := sessionIOBound ℓ qep n; let B := cliAddrBudget S ℓ qep b qStart qs T_A n
    B + nIO + 1 < 2 ^ (w - 4) ∧ cliTimeAdapted S ℓ qep b qStart qs T_A n ≤ B ∧
    ramTime c qTot nIO ≤ B ∧ RAMWidthOK w (16 * ramTime c qTot nIO) nIO := by
  intro qDR qTot c nIO B; have hw64 := hwWin.1
  have hPowSplit : 16 * 2 ^ (w - 4) = 2 ^ w := by
    have hEq : w = (w - 4) + 4 := by omega
    (conv_rhs => rw [hEq, Nat.pow_add]); ring
  have hW_lt : (16 * B + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hwOK; dsimp only [B, nIO] at hwOK ⊢
    exact (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).1 (by omega)
  have h16Le : 16 * (B + nIO + 1) ≤ (16 * B + nIO + 1) * (w + 1) := by nlinarith
  have hAdaptLe : cliTimeAdapted S ℓ qep b qStart qs T_A n ≤ B := by
    dsimp only [B]; unfold cliAddrBudget modelAddrBudget; dsimp only; omega
  have hRTLe : ramTime c qTot nIO ≤ B :=
    le_trans (by unfold cliTimeAdapted; dsimp only [c, qTot, qDR, nIO]; omega) hAdaptLe
  refine ⟨by omega, hAdaptLe, hRTLe, ?_⟩
  unfold RAMWidthOK at hwOK ⊢
  exact le_trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))) 1) hwOK

@[expose] def hop1QBufOK (S : Setup) (ℓ nIO rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ =>
      rawLen ≤ 1024 ∧
      ∀ (mq : (MPrimGA ℓ X25519Pt).Domain) (rem : List Bool),
        BitCodec.decode (α := (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) bs = some (.inl mq, rem) →
        (encode mq).length ≤ 1024 ∧ mprimAnsBudget ℓ mq ≤ 2 ^ 17
  | _ => rawLen ≤ nIO + 1 ∧ ∃ bq : (BhGA S ℓ).Domain, bs = true :: encode bq

@[expose] def bhGoodAns (w : ℕ) (S : Setup) (ℓ : ℕ) (q : (BhG S ℓ).Domain)
    (a : (BhG S ℓ).Range q) : Prop :=
  ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧ BhAnsWordWFSat w S ℓ q a

abbrev hop1HonestW (w : ℕ) (S : Setup) (ℓ : ℕ) :
    (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop
  | .inl mq, a => ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) mq a
  | .inr bq, a => bhGoodAns w S ℓ bq a

private theorem simulateQ_restrictAnsPred_liftM_probComp {ι α : Type} {W : OracleSpec ι}
    (P : (q : W.Domain) → W.Range q → Prop) (c : ProbComp α) :
    simulateQ (restrictAnsPred (spec := W) P) (liftM c : OracleComp (unifSpec + W) α) =
      (liftM c : OracleComp (unifSpec + specAnsPred W P) α) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u _ ih =>
    simp only [liftM_bind, simulateQ_bind]
    exact bind_congr fun r => ih r

theorem eqOnAnsPred_simMPrimAdv_of_restrictHonest {w : ℕ} (S : Setup) (ℓ : ℕ)
    (P₀ : Primitives) (hP : CryptoWellFormedPrimitivesδ P₀) (hSpqr : SpqrOutBounded P₀)
    {α : Type} {Y₁ Y₂ : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α}
    (hEqH :
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
        hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW q a
      simulateQ (restrictHonest honestW') Y₁ = simulateQ (restrictHonest honestW') Y₂) :
    let MP := cliModelPrimsA ℓ P₀
    eqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₁)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₂) := by
  let MP := cliModelPrimsA ℓ P₀; let W1 := MPrimGA ℓ X25519Pt; let W2 := BhGA S ℓ
  let b1 := mprimAnsBudget (Pt := X25519Pt) ℓ; let b2 := bhAnsBudgetTight S ℓ
  let ansW := ansBudgetSum (W₁ := W1) (W₂ := W2) b1 b2
  let honestW' := fun (q : (W1 + W2).Domain) a => hop1HonestW w S ℓ q a ∧ ShortAnsAt (W1 + W2) ansW q a
  have hFit := mprim_shortAnsAt ℓ X25519Pt x25519Pt_encode_le_512 MP hP hSpqr
  let TgtSpec := unifSpec + specAnsPred W2 (bhGoodAns w S ℓ)
  let mkPrim (mq : W1.Domain) (c : ProbComp (W1.Range mq))
      (hC : ∀ a, MonadAttach.CanReturn c a → ShortAnsAt W1 b1 mq a) :
      OracleComp TgtSpec { a // honestW' (.inl mq) a } :=
    liftM ((fun x : Subtype (MonadAttach.CanReturn c) =>
      let hSh := hC x.1 x.2
      (⟨x.1, ⟨hSh, (shortAnsAt_sum_inl_iff W1 W2 b1 b2 mq x.1).2 hSh⟩⟩ : { a // honestW' (.inl mq) a })) <$>
        MonadAttach.attach c)
  let evalHonestMPrim : QueryImpl (unifSpec + specHonest (W1 + W2) honestW') (OracleComp TgtSpec)
    | .inl u => (query (spec := TgtSpec) (.inl u) : OracleComp TgtSpec (unifSpec.Range u))
    | .inr (.inl (.inl p)) => mkPrim (.inl p) (SignalPqxdh.primImpl MP.P p) (hFit (.inl p))
    | .inr (.inl (.inr p)) =>
        mkPrim (.inr p) (sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
          MP.sP.decT MP.sP.lam p) (hFit (.inr p))
    | .inr (.inr bq) =>
        (fun s : { a : W2.Range bq // bhGoodAns w S ℓ bq a } =>
          (⟨s.1, ⟨s.2, (shortAnsAt_sum_inr_iff W1 W2 b1 b2 bq s.1).2 s.2.1⟩⟩ :
            { a // honestW' (.inr bq) a })) <$>
          (query (spec := TgtSpec) (.inr bq) : OracleComp TgtSpec { a : W2.Range bq // bhGoodAns w S ℓ bq a })
  have hMapLift : ∀ {α β : Type} (f : α → β) (c : ProbComp α),
      f <$> (liftM c : OracleComp TgtSpec α) = (liftM (f <$> c) : OracleComp TgtSpec β) := fun f c => by
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ _ => simp [map_eq_bind_pure_comp, bind_assoc]
  have hCompEq : evalHonestMPrim ∘ₛ restrictHonest honestW' =
      restrictAnsPred (spec := BhGA S ℓ) (bhGoodAns w S ℓ) ∘ₛ
        simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ) := by
    funext t; rcases t with u | ((p | p) | bq) <;>
      first
      | (simp [QueryImpl.compose, restrictHonest, simMPrimAdv, restrictAnsPred, evalHonestMPrim,
          Functor.map_map, TgtSpec, W2]; done)
      | (simp only [QueryImpl.compose, restrictHonest, simMPrimAdv]
         rw [simulateQ_map, simulateQ_spec_query]; dsimp only [evalHonestMPrim, mkPrim]
         rw [simulateQ_restrictAnsPred_liftM_probComp, hMapLift, Functor.map_map]
         exact congrArg liftM WeaklyLawfulMonadAttach.map_attach)
  dsimp only; unfold eqOnAnsPred
  change simulateQ (restrictAnsPred (spec := BhGA S ℓ) (bhGoodAns w S ℓ))
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₁) = _
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, ← hCompEq,
      QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, hEqH]

theorem isQueryBoundP_cliGameAdversaryReassoc_counts (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => liftPred (fun _ => true) q = true) qTot ∧
    ∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun q => liftPred (fun t => decide (bhQueryKind t = k)) q = true)
      (bhKindCounts b qStart qDR k) := by
  intro qDR qTot
  obtain ⟨⟨hRo, _, _, hTot, hOn, _, hDr⟩, hStart, _⟩ := hA
  have hImp : ∀ {ι α : Type} {spec : OracleSpec ι} {p q : ι → Prop}
      [DecidablePred p] [DecidablePred q] (hpq : ∀ x, q x → p x) {oa : OracleComp spec α} {n : ℕ},
      IsQueryBoundP oa p n → IsQueryBoundP oa q n := by
    intro ι α spec p q _ _ hpq oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind t _ ih =>
      intro n h; rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp (mt (hpq t)) id, fun u => ?_⟩
      by_cases hqt : q t
      · have hpt := hpq t hqt; simpa [hqt, hpt] using ih u (by simpa [hpt] using h.2 u)
      · by_cases hpt : p t
        · exact (ih u (by simpa [hpt] using h.2 u)).mono (by simp [hqt])
        · simpa [hqt] using ih u (by simpa [hpt] using h.2 u)
  have hMin : ∀ {ι α : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
      {oa : OracleComp spec α} {n m : ℕ},
      IsQueryBoundP oa p n → IsQueryBoundP oa p m → IsQueryBoundP oa p (min n m) := by
    intro _ _ _ _ _ _ n m hn hm
    by_cases hle : n ≤ m <;> [rwa [Nat.min_eq_left hle]; rwa [Nat.min_eq_right (by omega)]]
  have hOrAdd : ∀ {ι α : Type} {spec : OracleSpec ι} {p q : ι → Prop}
      [DecidablePred p] [DecidablePred q] (hDisj : ∀ x, ¬ (p x ∧ q x)) {oa : OracleComp spec α}
      {n m : ℕ}, IsQueryBoundP oa p n → IsQueryBoundP oa q m →
      IsQueryBoundP oa (fun x => p x ∨ q x) (n + m) := by
    intro ι α spec p q _ _ hDisj oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _; simp
    | query_bind t _ ih =>
      intro n m hn hm; rw [isQueryBoundP_query_bind_iff] at hn hm ⊢
      by_cases hpt : p t
      · have hnqt : ¬ q t := fun hq => hDisj t ⟨hpt, hq⟩
        have hnPos := hn.1.resolve_left (not_not.mpr hpt)
        refine ⟨Or.inr (by omega), fun u => ?_⟩
        simp only [hpt, true_or, ↓reduceIte, show n + m - 1 = n - 1 + m by omega]
        exact ih u (by simpa [hpt] using hn.2 u) (by simpa [hnqt] using hm.2 u)
      · by_cases hqt : q t
        · have hmPos := hm.1.resolve_left (not_not.mpr hqt)
          refine ⟨Or.inr (by omega), fun u => ?_⟩
          simp only [hqt, or_true, ↓reduceIte, show n + m - 1 = n + (m - 1) by omega]
          exact ih u (by simpa [hpt] using hn.2 u) (by simpa [hqt] using hm.2 u)
        · refine ⟨Or.inl (by simp [hpt, hqt]), fun u => ?_⟩
          simpa [hpt, hqt] using ih u (by simpa [hpt] using hn.2 u) (by simpa [hqt] using hm.2 u)
  have hPushReassoc : ∀ (P_tgt : (BhCliGA S ℓ).Domain → Bool) {m : ℕ},
      IsQueryBoundP A.run (fun q => (match q with
        | .inl (.inl (.inl _)) => false | .inl (.inl (.inr kq)) => P_tgt (.inl (.inl kq))
        | .inl (.inr cq) => P_tgt (.inl (.inr cq)) | .inr sq => P_tgt (.inr sq)) = true) m →
      IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => liftPred P_tgt q = true) m := by
    intro P_tgt; unfold cliGameAdversaryReassoc; generalize A.run = oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind t _ ih =>
      intro m h; rw [isQueryBoundP_query_bind_iff] at h; rw [simulateQ_bind, simulateQ_spec_query]
      rcases t with ((u | kq) | cq) | sq
      · change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + BhCliGA S ℓ) (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and] at h ⊢
        exact fun v => ih v (h v)
      all_goals
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + BhCliGA S ℓ) (.inr _)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun v => ih v (h.2 v)⟩
  refine ⟨?_, fun k => ?_⟩
  · apply hPushReassoc (fun _ => true)
    have h123 := hOrAdd (by rintro (((_ | _) | _) | _) ⟨h1, h2⟩ <;> simp at h1 h2)
      (hOrAdd (by rintro (((_ | _) | _) | _) ⟨h1, h2⟩ <;> simp at h1 h2) hTot hStart) hDr
    exact hImp (by rintro (((_ | _) | _) | _) hx <;> simp at hx ⊢) h123
  · rcases k with ⟨_ | _ | n, hn⟩
    · apply hPushReassoc (fun t => decide (bhQueryKind t = 0))
      have hOnMin := hMin hOn (hImp (by rintro (((_ | kq) | _) | _) h <;> simp at h ⊢) hTot)
      have h123 := hOrAdd (by rintro (((_ | _) | _) | _) ⟨h1, h2⟩ <;> simp at h1 h2)
        (hOrAdd (by rintro (((_ | _) | _) | _) ⟨h1, h2⟩ <;> simp at h1 h2) hOnMin hStart) hDr
      change IsQueryBoundP A.run _ (min b.q_on b.q_total + qStart + qDR)
      refine hImp (fun x hx => ?_) h123
      rcases x with ((_ | kq) | _) | _ <;> try simp at hx ⊢
      cases kq <;> simp [bhQueryKind] at hx ⊢
    · apply hPushReassoc (fun t => decide (bhQueryKind t = 1))
      have hRoMin := hMin hRo (hImp (by rintro (((_ | kq) | _) | _) h <;> simp at h ⊢) hTot)
      change IsQueryBoundP A.run _ (min b.q_ro b.q_total)
      refine hImp (fun x hx => ?_) hRoMin
      rcases x with ((_ | kq) | _) | _ <;> try simp [bhQueryKind] at hx ⊢
      cases kq <;> simp at hx ⊢
    · omega

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
