/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvPeelPins
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoTermAt
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic

/-!
# Clean 2-Step Prefix & Trial Term Lists for `DhRatchetNoSendStepCli` Call 2 (`RecvCleanExplain.lean`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain

unseal DY.Bytes

open scoped DY.Libsignal.Composed
open DY (ExecTrace)
open DY.Libsignal.TripleRatchet
  (TRState kdfCk trMsgKeys computeMac createChain consumeMessageKey skippedSeeds spqrA2B)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry PreKeyRep TrialCtx
   randTerm setupTrace setupRandomsAt setupSecret setupPublic secretBytes
   runSteps runTrace newIndices newRandoms lastSent pendingPreKey
   encDraws encSendEntry exposures stepView honestKeysOf
   storedSecrets storedStates honestSaltsOf plaintextTerms trialTerms bobTrials
   GhostAndSemMatchSetup GhostWF ModelRunWF)
open DY.Libsignal.Composed.Refinement.Cli (serializeAddresses aliceUuid bobUuid)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Proofs.Common443.Census443Defs
  (encPreSaltTr encSalt encWire encMac encOut encSt encNextTr)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner (encParsedMsg)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs (RndE NetE)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (m0Of m1Of setupTrace_false_eq m0_next_false m1_next_false
   vis_m0_false visStep visEncStep modelRunWF_msPrefix2)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval (zeroKey_ne_spqrSendKey symDec_ne_salt)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bytesTag spqrSend_spqrInit_key_eq setupPublic_0_bridge setupPublic_2_bridge)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len le_append_of_le at?_append_at encTrGen encTrGen_at?_pq
   x25519LowOrder_dhPk storedSecrets_append_pub storedSecrets_encTrGen
   storedStates_append_pub storedStates_encTrGen)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
  (newRandoms_self newRandoms_append_rnd newRandoms_append_non
   exposures_self exposures_append_nil pqExp_at_self_non trExp_at_self_non pqExp_at_self_ev
   trExp_at_self_ev encTrGen_newRandoms encTrGen_exposures t5_def_eq pendingPreKey_t5_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit
  (step_ok_encrypt step_next_encrypt)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0
  (dhAesPt0 CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins

local macro "tr_le" : tactic =>
  `(tactic| repeat first | exact DY.Trace.le_refl _ | refine le_append_of_le ?_ _)

/-! ## 1. Clean 2-Step Prefix `(gClean cl, ssClean2 cl, visClean2 cl)` & `xClean cl` -/

private theorem spqrSend_stA0_key_eq (c : DY.Bytes) :
    (DY.Spqr.spqrSend HonestSession.stA0.spqr c).2.1 = HonestSession.key0 :=
  (spqrSend_spqrInit_key_eq HonestSession.keys1.pqr spqrA2B c).trans
    (spqrSend_spqrInit_key_eq HonestSession.keys1.pqr spqrA2B HonestSession.coins0).symm

def m1Clean (cl : Nat) : Step := .messageEncrypt "alice" 30 cl 33
def ssClean2 (cl : Nat) : List Step := [m0Of false, m1Clean cl]
def t6Clean (cl : Nat) : ExecTrace := encNextTr HonestSession.t5 "alice" 30 HonestSession.stA0 cl 33

def gClean (cl : Nat) : Ghost where
  σ t n :=
    if t == 0 && n == 32 then bytesOf ikAId
    else if t == 5 && n == 32 then bytesOf ikBId
    else if t == 10 && n == 32 then bytesOf spkBId
    else if t == 11 && n == 64 then fillFresh 11 64
    else if t == 16 && n == 64 then bytesOf pqskBId
    else if t == 17 && n == 64 then fillFresh 17 64
    else if t == 22 && n == 32 then bytesOf r22Id
    else if t == 23 && n == 32 then bytesOf r23Id
    else if t == 24 && n == 32 then bytesOf dhsAId
    else if t == 31 && n == 32 then dhAesPt0
    else if t == 32 && n == cl && cl != 0 && cl <= 64 then dhEv1CoinsFast.take cl
    else List.replicate n 0#8
  addr _ := serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩

def xClean (cl : Nat) : PreKeyRep :=
  ⟨HonestSession.o1.ek, HonestSession.o1.ct, encOut HonestSession.t5 HonestSession.stA0 cl 33⟩

def visClean2 (cl : Nat) : List VisEntry :=
  stepView (m0Of false) HonestSession.t4 false ++ stepView (m1Clean cl) HonestSession.t5 true

theorem pqAddrBytes_eq_serialize :
    serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ = pqAddrBytes := by decide +kernel

private theorem encSalt_t5_eq (cl : Nat) :
    encSalt HonestSession.t5 HonestSession.stA0 cl 33 = HonestSession.key0 := by
  have hs := Common443.CompPrefixInvEnc.encSalt_self HonestSession.t5 HonestSession.stA0 cl
  rw [HonestSession.t5_length] at hs; exact hs.trans (spqrSend_stA0_key_eq _)

private theorem t6Clean_eq_encTrGen (cl : Nat) :
    t6Clean cl = encTrGen HonestSession.t5 "alice" 30 cl HonestSession.stA0 HonestSession.key0 := by
  dsimp only [t6Clean, encNextTr, encPreSaltTr, encOut, encMac, encWire, encSt, encTrGen,
    Runs.encMsg, Runs.encSig, Runs.encSt]
  simp only [encSalt_t5_eq, HonestSession.t5_length, Nat.reduceAdd, spqrSend_stA0_key_eq]; rfl

theorem gClean_compat_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} (cl : Nat)
    (hfit : CliSetupMatchesRealPinned
      Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r)
    (hc : GhostAndSemMatchSetup iw.1 r S g) :
    GhostAndSemMatchSetup iw.1 r S (gClean cl) := by
  obtain ⟨⟨⟨hwf, hopk, _, _, _, _, hs0, hs1, hs2, _, _, _, _, _, _, _⟩, _, _⟩, ⟨hs3, hs4, hs5⟩, _⟩ := hfit
  have hs_r0 : setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
    rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hwf.1, hopk]; rfl
  have hfresh : ∀ p ∈ setupRandomsAt r, (gClean cl).σ p.1 p.2 = r.fresh p.1 p.2 := by
    rw [hs_r0]; unfold secretBytes at hs0 hs1 hs2 hs3 hs4 hs5; rw [hs_r0] at hs0 hs1 hs2 hs3 hs4 hs5
    dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some]
      at hs0 hs1 hs2 hs3 hs4 hs5
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : bytesOf ikAId = _).trans hs0.symm
    · exact (by decide +kernel : bytesOf ikBId = _).trans hs1.symm
    · exact (by decide +kernel : bytesOf spkBId = _).trans hs2.symm
    · exact hs3.symm
    · exact (by decide +kernel : bytesOf pqskBId = _).trans hs4.symm
    · exact hs5.symm
  have hpub := Common443.CliEventBridge.gamma_setupPublic_eq_of_sigma_eq
    iw.1 r S (gClean cl) g hwf hfresh hc.1
  exact ⟨hfresh, fun k hk => (hpub k hk).trans (hc.2.1 k hk), hc.2.2⟩

private theorem m1Clean_ok_and_next (cl : Nat) :
    (m1Clean cl).ok HonestSession.t5 = true ∧ (m1Clean cl).next HonestSession.t5 = t6Clean cl := by
  have hpq : (((HonestSession.t5.append (RndE 32)).append (RndE cl)).append
      (NetE (DY.Spqr.spqrSend HonestSession.stA0.spqr
        (Runs.rnd (HonestSession.t5.length + 1) cl)).2.1)).at? 33 =
      some (NetE HonestSession.key0) := by
    rw [spqrSend_stA0_key_eq]; exact at?_append_at _ _ (by simp only [append_len, HonestSession.t5_length])
  have hrun := SyntheticRecvCommon.CleanTraceKit.Runs.messageEncryptGen
    HonestSession.t5_stA0_at (by decide) hpq
  exact ⟨by dsimp only [m1Clean]; rw [step_ok_encrypt, hrun.1]; rfl,
    by dsimp only [m1Clean]; rw [step_next_encrypt, hrun.2, t6Clean_eq_encTrGen]⟩

theorem m1Clean_ok (cl : Nat) : (m1Clean cl).ok HonestSession.t5 = true := (m1Clean_ok_and_next cl).1
private theorem m1Clean_next (cl : Nat) : (m1Clean cl).next HonestSession.t5 = t6Clean cl :=
  (m1Clean_ok_and_next cl).2

theorem runTrace_ssClean2 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl : Nat) :
    runTrace r (ssClean2 cl) = t6Clean cl := by
  unfold runTrace ssClean2; rw [setupTrace_eq_t4 ha hb hopk]; dsimp only [runSteps]
  rw [m0_next_false, m1Clean_next]

theorem lastSent_t5_t6Clean (cl : Nat) :
    lastSent HonestSession.t5 (t6Clean cl) = some ((xClean cl).msg) :=
  Common443.CompPrefixInvEnc.lastSent_encNextTr HonestSession.t5 "alice" 30 HonestSession.stA0 cl 33

theorem vis_m1Clean (cl : Nat) :
    stepView (m1Clean cl) HonestSession.t5 true =
      visEncStep HonestSession.t5 (t6Clean cl) HonestSession.o1.ek HonestSession.o1.ct := by
  unfold stepView visEncStep; rw [m1Clean_ok cl]; dsimp only [m1Clean, ↓reduceIte]
  change encDraws (newRandoms HonestSession.t5 ((m1Clean cl).next HonestSession.t5)) ++
      encSendEntry HonestSession.t5 ((m1Clean cl).next HonestSession.t5) 30 true ++
      exposures HonestSession.t5 ((m1Clean cl).next HonestSession.t5) = _
  rw [m1Clean_next cl]; unfold encSendEntry; rw [pendingPreKey_t5_eq]
  cases lastSent HonestSession.t5 (t6Clean cl) <;> rfl

theorem exposures_t4_t5 : exposures HonestSession.t4 HonestSession.t5 = [] := by
  rw [t5_def_eq]
  repeat first
    | exact exposures_self _
    | refine exposures_append_nil (by tr_le) _ ?_
        (by first | exact pqExp_at_self_non _ _ rfl | exact pqExp_at_self_ev _ _ rfl)
        (by first | exact trExp_at_self_non _ _ rfl | exact trExp_at_self_ev _ _ rfl)

theorem newRandoms_t4_t5 :
    newRandoms HonestSession.t4 HonestSession.t5 =
      [(randTerm 22 32, 32), (randTerm 23 32, 32), (randTerm 24 32, 32)] := by
  rw [t5_def_eq]
  repeat first
    | rw [newRandoms_append_non (by tr_le) _ rfl]
    | rw [newRandoms_append_rnd (by tr_le)]
    | rw [newRandoms_self]
  simp only [append_len, HonestSession.t4_length, List.nil_append, List.cons_append]

theorem exposures_t5_t6Clean (cl : Nat) : exposures HonestSession.t5 (t6Clean cl) = [] := by
  rw [t6Clean_eq_encTrGen]; exact encTrGen_exposures ..

theorem newRandoms_t5_t6Clean (cl : Nat) :
    newRandoms HonestSession.t5 (t6Clean cl) = [(randTerm 31 32, 32), (randTerm 32 cl, cl)] := by
  rw [t6Clean_eq_encTrGen, encTrGen_newRandoms, HonestSession.t5_length]

private theorem vis0_mem_cases {v : VisEntry}
    (hv : v ∈ visStep (m0Of false) HonestSession.t4 HonestSession.t5 false) :
    v.kind = .recv ∨
      (v.kind = .rng ∧ ∀ t ∈ v.terms, t = randTerm 22 32 ∨ t = randTerm 23 32 ∨ t = randTerm 24 32) := by
  unfold visStep at hv; rw [exposures_t4_t5, List.append_nil] at hv
  dsimp only [m0Of, Bool.false_eq_true, ↓reduceIte, DY.Libsignal.Composed.Refinement.aliceVis] at hv
  rw [show (newRandoms HonestSession.t4 HonestSession.t5).map (·.1) =
    [randTerm 22 32, randTerm 23 32, randTerm 24 32] by rw [newRandoms_t4_t5]; rfl] at hv
  dsimp only [DY.Libsignal.Composed.Refinement.aliceDraws, DY.Libsignal.Composed.Refinement.kyberCoinEntries,
    List.drop, List.take, List.cons_append, List.nil_append] at hv
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, fun _ h => Or.inl (List.mem_singleton.mp h)⟩
  · exact Or.inr ⟨rfl, fun _ h => Or.inr (Or.inl (List.mem_singleton.mp h))⟩
  · exact Or.inr ⟨rfl, fun _ h => Or.inr (Or.inr (List.mem_singleton.mp h))⟩

theorem ghostWF_clean2 {cl : Nat} (hcl : cl ≤ 64) : GhostWF (gClean cl) (visClean2 cl) := by
  refine ⟨?_, fun _ => Or.inr rfl, ?_⟩
  · intro v hv hvk ts n _ hmem; unfold visClean2 at hv
    rcases List.mem_append.mp hv with hv0 | hv1
    · rw [vis_m0_false] at hv0
      rcases vis0_mem_cases hv0 with h | ⟨_, hts⟩
      · rw [h] at hvk; cases hvk
      · rcases hts _ hmem with h | h | h <;>
          (obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj h; simp [gClean]; decide +kernel)
    · rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
        exposures_t5_t6Clean, List.append_nil] at hv1
      rcases List.mem_append.mp hv1 with hdr | hsnd
      · unfold encDraws at hdr; simp only [List.filter_cons, List.filter_nil, List.mem_cons] at hdr
        rcases hdr with rfl | hdr'
        · cases hvk
        · by_cases hcl0 : cl = 0
          · subst hcl0; simp at hdr'
          · simp only [hcl0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
              List.map_cons, List.map_nil, List.mem_singleton] at hdr'
            subst hdr'; simp only [DY.Libsignal.Composed.Refinement.rngEntry, List.mem_singleton] at hmem
            obtain ⟨rfl, hn⟩ := Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem; subst hn
            rw [show (gClean n).σ 32 n = dhEv1CoinsFast.take n by
              unfold gClean; simp [bne_iff_ne.mpr hcl0, decide_eq_true hcl],
              List.length_take, dhEv1CoinsFast_len, Nat.min_eq_left hcl]
      · simp only [List.mem_singleton] at hsnd; subst hsnd; cases hvk
  · intro v hv hvk; unfold visClean2 at hv
    have hlay : v.layout = .preKeySend := by
      rcases List.mem_append.mp hv with hv0 | hv1
      · rw [vis_m0_false] at hv0
        rcases vis0_mem_cases hv0 with h | ⟨h, _⟩ <;> (rw [h] at hvk; cases hvk)
      · rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
          exposures_t5_t6Clean, List.append_nil] at hv1
        rcases List.mem_append.mp hv1 with hdr | hsnd
        · unfold encDraws at hdr
          by_cases hcl0 : cl = 0 <;> simp [hcl0, DY.Libsignal.Composed.Refinement.rngEntry] at hdr
          · subst hdr; cases hvk
          · rcases hdr with rfl | rfl <;> cases hvk
        · simp only [List.mem_singleton] at hsnd; subst hsnd; rfl
    exact ⟨fun _ _ _ _ _ _ _ => rfl, fun hwh => by rw [hlay] at hwh; cases hwh⟩

theorem modelRunWF_clean2 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl : Nat)
    (hcl : cl = 0 ∨ cl = 32 ∨ cl = 64) : ModelRunWF r (ssClean2 cl) := by
  rw [modelRunWF_iff_r0 ha hb hopk]
  obtain ⟨hiscur0, hdom0, ⟨hm0_ok, hm0_loc, hm1_pre, _⟩, _⟩ := modelRunWF_msPrefix2 false
  refine ⟨hiscur0, hdom0, ⟨hm0_ok, hm0_loc, ?_⟩, ?_⟩
  · rw [show setupTrace r0 = HonestSession.t4 from setupTrace_false_eq, m0_next_false]
    rw [show setupTrace (Symbolic.Proofs.Tests.CliNonvacuity.Witness.mkRecords false) =
      HonestSession.t4 from setupTrace_false_eq, m0_next_false] at hm1_pre
    refine ⟨?_, ⟨hcl, Or.inl (by
      unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [HonestSession.t5_length])⟩, trivial⟩
    change Step.PreCond (Step.messageEncrypt "alice" 30 32 33) HonestSession.t5 at hm1_pre
    unfold m1Clean
    unfold Step.PreCond Step.toInput at hm1_pre ⊢; dsimp only at hm1_pre ⊢
    exact (DY.ReachabilityConfig.HasStep.pf_pre
      (config1 := DY.Libsignal.TripleRatchet.messageEncrypt.reachability) (config2 := reachability)
      ("alice", 30, cl, 33) HonestSession.t5).mp
      ((DY.ReachabilityConfig.HasStep.pf_pre
        (config1 := DY.Libsignal.TripleRatchet.messageEncrypt.reachability) (config2 := reachability)
        ("alice", 30, 32, 33) HonestSession.t5).mpr hm1_pre)
  · intro i j si sj p k b hij hmi hmj hli _ _
    rcases i with _ | _ | i
    · simp only [ssClean2, List.getElem?_cons_zero, Option.some.injEq] at hmi; subst hmi; cases hli
    · rcases j with _ | _ | j <;> try omega
      simp [ssClean2] at hmj
    · simp [ssClean2] at hmi

/-! ## 2. Closed-Form Prefix & Trial Term Lists on `t6Clean cl` and `visClean2 cl` -/

def storedSecretsClean : List DY.Bytes :=
  Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux.pqSecretsList

theorem storedSecrets_t6Clean (cl : Nat) : storedSecrets (t6Clean cl) = storedSecretsClean := by
  have hc : storedSecrets (t6Clean cl) = storedSecrets HonestSession.t5 := by
    rw [t6Clean_eq_encTrGen]; exact storedSecrets_encTrGen ..
  have h3 : storedSecrets HonestSession.t7 = storedSecrets HonestSession.t5 := by
    unfold HonestSession.t7 HonestSession.t6 Runs.encTr
    simp only [storedSecrets_append_pub]; repeat erw [List.append_nil]
  exact hc.trans (h3.symm.trans Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux.storedSecrets_trAt_3)

def storedStatesClean (cl : Nat) : List (DY.PersistentLocalState.LocalState TRState) :=
  [{ participant := "alice", state := HonestSession.stA0 },
   { participant := "alice", state := encSt HonestSession.t5 HonestSession.stA0 cl }]

theorem storedStates_t6Clean {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl : Nat) :
    storedStates r (t6Clean cl) = storedStatesClean cl := by
  rw [storedStates_eq_r0 ha hb hopk]
  have h04 : (setupTrace r0).length = HonestSession.t4.length :=
    congrArg (·.length) setupTrace_false_eq
  have hs5 : storedStates r0 HonestSession.t5 = [{ participant := "alice", state := HonestSession.stA0 }] := by
    rw [t5_def_eq]
    have h4 : storedStates r0 HonestSession.t4 = [] := by
      unfold storedStates; rw [show setupTrace r0 = HonestSession.t4 from setupTrace_false_eq]
      simp only [newIndices, Nat.sub_self, List.range'_zero, List.filterMap_nil]
    iterate 9 rw [storedStates_append_pub]
    · rw [h4]; rfl
    all_goals (rw [h04]; try simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)
  rw [t6Clean_eq_encTrGen,
      storedStates_encTrGen r0 HonestSession.t5 "alice" 30 cl HonestSession.stA0 HonestSession.key0
        (by rw [h04, HonestSession.t4_length, HonestSession.t5_length]; omega), hs5]
  unfold storedStatesClean encSt Runs.encSt; rfl

theorem honestSaltsOf_ssClean2 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl : Nat) :
    honestSaltsOf r (ssClean2 cl) = [DY.Spqr.zeroKey, HonestSession.key0] := by
  rw [honestSaltsOf_eq_r0 ha hb hopk]; unfold honestSaltsOf ssClean2 m0Of m1Clean
  simp only [Bool.false_eq_true, ↓reduceIte, honestKeysOf, Step.publishedSpqrKey?,
    DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx,
    DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx]
  rw [show setupTrace r0 = HonestSession.t4 from setupTrace_false_eq,
      show (Step.aliceStart "alice" "bob" 4 6 HonestSession.bh1).next HonestSession.t4 = HonestSession.t5 from m0_next_false,
      show (Step.messageEncrypt "alice" 30 cl 33).next HonestSession.t5 = t6Clean cl from m1Clean_next cl,
      HonestSession.t5_length]
  have hpq : (t6Clean cl).getMessageSentAt 33 = some HonestSession.key0 := by
    rw [t6Clean_eq_encTrGen]
    have hat := encTrGen_at?_pq HonestSession.t5 "alice" 30 cl HonestSession.stA0 HonestSession.key0
      (by rw [HonestSession.t5_length])
    rw [spqrSend_stA0_key_eq] at hat
    simp [DY.Trace.getMessageSentAt_eq_1, hat]
  simp only [Nat.reduceAdd, hpq]; rfl

private theorem filter_kind_vis0 (k : DY.Libsignal.Composed.Refinement.VisEventKind)
    (hrecv : (.recv == k) = false) (hrng : (.rng == k) = false) :
    (visStep (m0Of false) HonestSession.t4 HonestSession.t5 false).filter (·.kind == k) = [] :=
  List.filter_eq_nil_iff.mpr fun _ hv => by
    rcases vis0_mem_cases hv with h | ⟨h, _⟩ <;> (rw [h]; exact Bool.eq_false_iff.mp ‹_›)

theorem plaintextTerms_visClean2 (cl : Nat) : plaintextTerms (visClean2 cl) = [HonestSession.m0] := by
  unfold plaintextTerms visClean2
  rw [vis_m0_false, vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean, exposures_t5_t6Clean,
      List.filter_append, filter_kind_vis0 .pt rfl rfl, List.nil_append, List.append_nil, List.filter_append]
  unfold encDraws; change _ = [randTerm 31 32]
  by_cases hcl0 : cl = 0 <;> simp [hcl0, DY.Libsignal.Composed.Refinement.rngEntry]

theorem sendTerms_visClean2 (cl : Nat) :
    (((visClean2 cl).filter (·.kind == .send)).flatMap (·.terms)) =
      [HonestSession.o1.ek, HonestSession.o1.ct, (xClean cl).msg] := by
  unfold visClean2
  rw [vis_m0_false, vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean, exposures_t5_t6Clean,
      List.filter_append, filter_kind_vis0 .send rfl rfl, List.nil_append, List.append_nil, List.filter_append]
  unfold encDraws; by_cases hcl0 : cl = 0 <;> simp [hcl0, DY.Libsignal.Composed.Refinement.rngEntry]

def bobCtxClean : TrialCtx :=
  { peerIk := DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikA)
    myIk := DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikB)
    extra := [HonestSession.keys1.rk, HonestSession.keys1.ck, HonestSession.keys1.pqr,
              HonestSession.stA0.cks, (kdfCk HonestSession.stA0.cks).1]
    ownSalts := [HonestSession.key0]
    seed? := some (kdfCk HonestSession.stA0.cks).2 }

theorem bobTrials_clean2 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (tr : ExecTrace) (cl : Nat) :
    bobTrials r tr dhP0 (xClean cl) (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33) = [bobCtxClean] := by
  rw [bobTrials_dhP0_eq_r0 ha hb hopk tr tr]
  unfold bobTrials ProtocolSetup.ikAPubTerm ProtocolSetup.ikBPubTerm ProtocolSetup.ikBSecTerm
    ProtocolSetup.spkSecTerm ProtocolSetup.pqskSecTerm
  rw [dhP0_preKeyId]
  have hne : r0.alice ≠ r0.bob := by show "alice" ≠ "bob"; decide
  have hsr := Symbolic.Swarm.CREF.TR.setupRandoms_eq r0 hne
  dsimp only
  rw [setupPublic_0_bridge r0 hne, setupPublic_2_bridge r0 hne,
      show setupSecret r0 1 = HonestSession.ikB by unfold setupSecret; rw [hsr]; rfl,
      show setupSecret r0 2 = HonestSession.spkB by unfold setupSecret; rw [hsr]; rfl,
      show setupSecret r0 4 = HonestSession.pqskB by unfold setupSecret; rw [hsr]; rfl]
  have hek : (xClean cl).ek = DY.DiffieHellman.dhPk (Runs.rnd 22 32) := by
    unfold xClean; dsimp only [HonestSession.o1, Runs.aliceOut, Runs.ComposedRuns.aliceOutOpt, Runs.ComposedRuns.aliceOut]
    rw [HonestSession.t4_length]; rfl
  have hct : (xClean cl).ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk HonestSession.pqskB) (Runs.rnd 23 32)).1 := by
    unfold xClean; dsimp only [HonestSession.o1, Runs.aliceOut, Runs.ComposedRuns.aliceOutOpt,
      Runs.ComposedRuns.aliceOut, DY.Libsignal.PQXDH.aliceAgreement]; rw [HonestSession.t4_length]; rfl
  rw [show (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap HonestSession.pqskB (xClean cl).ct)).getD
        (DY.PQKem.kemRejKey HonestSession.pqskB (xClean cl).ct) =
        (DY.PQKem.kemEncap (DY.PQKem.kemPk HonestSession.pqskB) (Runs.rnd 23 32)).2 by
        rw [hct, Runs.kemDecap_kemEncap]; rfl]
  have hkeys : DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.X25519.agree (DY.DiffieHellman.dhPk HonestSession.ikA) HonestSession.spkB)
      (DY.X25519.agree (xClean cl).ek HonestSession.ikB) (DY.X25519.agree (xClean cl).ek HonestSession.spkB)
      (Option.map (fun x => DY.X25519.agree (xClean cl).ek x) none)
      (DY.PQKem.kemEncap (DY.PQKem.kemPk HonestSession.pqskB) (Runs.rnd 23 32)).2) = HonestSession.keys1 := by
    rw [hek]; dsimp only [Option.map_none]
    rw [Runs.agree_comm HonestSession.ikA HonestSession.spkB, Runs.agree_comm (Runs.rnd 22 32) HonestSession.ikB,
        Runs.agree_comm (Runs.rnd 22 32) HonestSession.spkB]
    dsimp only [HonestSession.keys1, HonestSession.o1, Runs.aliceOut, Runs.ComposedRuns.aliceOut,
      Runs.ComposedRuns.aliceOutOpt, DY.Libsignal.PQXDH.aliceAgreement]; rw [HonestSession.t4_length]; rfl
  erw [hkeys, congrArg Prod.snd (Runs.createChain_comm HonestSession.keys1.rk HonestSession.dhsA HonestSession.spkB)]
  rw [show (createChain HonestSession.keys1.rk (DY.DiffieHellman.dhPk HonestSession.spkB) HonestSession.dhsA).2 =
        HonestSession.stA0.cks from rfl,
      (by decide +kernel : decide (DY.X25519.leValue (List.map BitVec.toNat (List.drop 1 (List.take 33 dhP0.baseKey))) < DY.X25519.p25519) = true),
      (by decide +kernel : DY.X25519.isLowOrderKey (List.map BitVec.toNat (List.drop 1 (List.take 33 dhP0.baseKey))) = false),
      show DY.X25519.x25519LowOrder (xClean cl).ek = false by rw [hek]; exact x25519LowOrder_dhPk _,
      show decide ((encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).version = DY.Libsignal.TripleRatchet.messageVersion) = true from rfl,
      (by decide +kernel : DY.X25519.isLowOrderKey (List.map BitVec.toNat dhP0.inner.senderRatchetKey.bytes.toList) = false),
      show DY.X25519.x25519LowOrder (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).ratchetKey = false from x25519LowOrder_dhPk _,
      show (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).counter = 0 from rfl, dhP0_spqrIdx,
      show consumeMessageKey { ratchetKey := (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).ratchetKey, chainKey := HonestSession.stA0.cks, index := 0, rIdx := 2 } 0 =
        some ((kdfCk HonestSession.stA0.cks).2, { ratchetKey := (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).ratchetKey, chainKey := (kdfCk HonestSession.stA0.cks).1, index := 1, rIdx := 2 }) from rfl,
      show skippedSeeds { ratchetKey := (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).ratchetKey, chainKey := HonestSession.stA0.cks, index := 0, rIdx := 2 } 0 = [] from rfl]
  dsimp only [Option.all, Bool.not_false, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hnlit : DY.Literal.bytesToLiteral (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).pqRatchet = none := by
    have hlit := DY.Literal.literalToBytes_bytesToLiteral (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).pqRatchet
    rcases hbl : DY.Literal.bytesToLiteral (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).pqRatchet with _ | b
    · rfl
    · rw [hbl] at hlit; have htag := congrArg bytesTag hlit; simp [encParsedMsg] at htag
  rw [show DY.Libsignal.TripleRatchet.spqrB2A = DY.Spqr.encodeSpqrDirectionParams .b2a from rfl,
      PrunedSpecLemmas.spqrRecv_init_agree HonestSession.keys1.pqr HonestSession.coins0
        (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).pqRatchet .b2a hnlit]; rfl

def bobTrialTermsClean (cl : Nat) : List DY.Bytes :=
  let seed := (kdfCk HonestSession.stA0.cks).2
  let wire := (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).wire
  let mk0 := trMsgKeys DY.Spqr.zeroKey seed
  let mk1 := trMsgKeys HonestSession.key0 seed
  [HonestSession.keys1.rk, HonestSession.keys1.ck, HonestSession.keys1.pqr,
   HonestSession.stA0.cks, (kdfCk HonestSession.stA0.cks).1,
   mk0.cipherKey, mk0.macKey, mk0.iv,
   computeMac mk0.macKey (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikA))
     (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikB)) wire,
   mk1.cipherKey, mk1.macKey, mk1.iv,
   computeMac mk1.macKey (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikA))
     (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikB)) wire,
   HonestSession.m0]

theorem bobTrialTerms_clean2 (cl : Nat) :
    ([bobCtxClean].flatMap (trialTerms [DY.Spqr.zeroKey, HonestSession.key0]
      (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33))) = bobTrialTermsClean cl := by
  unfold bobCtxClean trialTerms bobTrialTermsClean; simp only [List.flatMap_cons, List.flatMap_nil]
  have hct : (encParsedMsg HonestSession.t5 HonestSession.stA0 cl 33).ciphertext =
      (Runs.encSig HonestSession.stA0 HonestSession.coins0 HonestSession.key0 HonestSession.m0).ciphertext := by
    dsimp only [encParsedMsg, Runs.encSig]; rw [encSalt_t5_eq, HonestSession.t5_length]; rfl
  rw [hct, symDec_ne_salt (show DY.Spqr.zeroKey ≠ HonestSession.key0 from
      zeroKey_ne_spqrSendKey HonestSession.stA0.spqr HonestSession.coins0),
      Runs.dec_ok rfl]; rfl

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain
