/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug03.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealRecvNoCollision -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.TraceSummary
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesMemoCommon
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealPtSymKem
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.CleanStepView
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
`+Δ` shift helpers (`no_pqxdh_post_trClean{2,4}`, `ShiftMemoTermOk`, `MacLenOk`,
`ExtraLeavesDisjoint` for Call 2 and Call 4 via `RealRecvNoCollision.safeMemo2Real_call{2,4}_bundle`,
and single-ghost `.send` refutation for Call 3) for `RecvChainPrivRetained.Nodes`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.NodesHelper

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState serializedIk)
open DY.Libsignal.TripleRatchet (RecvChain TRState)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost GhostAndSemMatchSetup MemoCollisionOn OpaqueSymbolSemantics
   PreKeyFields ProtocolSetup Step VisEntry assumedInjective bobTrials gamma gamma'
   honestSaltsOf plaintextTerms prefixTerms randTerm runTrace storedStates trialTerms
   whisperTrials)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux (gamma'_randTerm_32 memo_entry_inv)
open DY.Libsignal.Composed.Refinement.Cli (realCliHooks)
open Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli (keygenSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8 (prefixTerms_trunc8OK)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (CliSetupMatchesRealPinned rcprSetup rcprTrace)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (cA0Clean cB'Clean coins0Clean coins1Clean dhsB1Clean encTrGen ev ev3_party_cmd gClean
   gClean_sigma_31 gClean_sigma_47 key0Clean key1Clean m0Clean m1Clean pqm0Clean pt0Clean pt1Clean
   ssClean stA1Clean stB2Clean stB3Clean trClean2 trClean3 trClean4)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealPtSymKem (prefixTerms_symKemOK)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision
  (rcprTrace_eq_list safeMemo2Real_call2_bundle safeMemo2Real_call4_bundle
   storedStates_r_eq_r0_real visClean_2_terms_real visClean_4_terms_real
   whisperTrials_trClean4_cases_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision
  (bobCtx2 summary_at_2 summary_at_4 visClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (dagOp dagSize sendPtBytes sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
  (ev1In_eq ev3In_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk (r0)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
  (SafeMemo2Real TermAtReal realDagBytes realDag_no_ai_0100_sfx realDag_no_collision
   safeMemo2Real_recvTail)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
  (cls₀ handshake_termAtReal runTrace_eq_r0_real walk_calls_0_to_3_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (at?_append_other_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (dhsA ikA ikB keys1 o1 pqskB spkB stA0 t4 t4_length t5)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt encMsg encSig encSt)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk macLenOk_computeMac)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesKg shiftPqxdhSerNameBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk)
open BugInjection.Proofs.Binary.NodesCommon
  (hasInfix hasInfix_of_isInfix nonRandom_assumedInjective_lt8 not_memoCollisionOn_send_of_rand)
open BugInjection.Proofs.Binary.NodesMemoCommon
  (ShiftBothOk eq_false_of_not_eq_true forceExtraLeaves forceExtraLeaves_eq
   shiftBothOk_agree_rand shiftBothOk_computeMac shiftBothOk_concat shiftBothOk_createChain_rand
   shiftBothOk_dhPk shiftBothOk_kdfCk shiftBothOk_kemEncap shiftBothOk_kemPk_16 shiftBothOk_lit
   shiftBothOk_mono shiftBothOk_normalizeX25519Key shiftBothOk_pqxdhIkm shiftBothOk_pqxdhKdf
   shiftBothOk_rand shiftBothOk_rand_ge18 shiftBothOk_serializedIk shiftBothOk_spqrInit
   shiftBothOk_spqrRecvSt shiftBothOk_spqrSend shiftBothOk_sym shiftBothOk_trHonestWireMsg
   shiftBothOk_trMsgKeys shiftBothOk_trStateProxyRoots shiftBothOk_trialTerms)

/-! ## 1. Post-Setup `PQXDHState` Absence on `trClean2` and `trClean4` -/

private theorem no_pqxdh_post_trClean2_at (cls : Nat → Nat) {i : Nat} (hi : 22 ≤ i) :
    ((trClean2 cls).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
  unfold trClean2 encTrGen t5
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  repeat rw [at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
  exact Symbolic.Swarm.CREF.at?_ge_length t4 (by rw [t4_length]; omega)

theorem no_pqxdh_post_trClean2 (cls : Nat → Nat) :
    ∀ i, 22 ≤ i → (trClean2 cls).getLocalStateAt PQXDHState i = none := fun i hi => by
  unfold DY.ExecTrace.getLocalStateAt; rw [no_pqxdh_post_trClean2_at cls hi]; rfl

theorem no_pqxdh_post_trClean4 (cls : Nat → Nat) :
    ∀ i, 22 ≤ i → (trClean4 cls).getLocalStateAt PQXDHState i = none := fun i hi => by
  unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((trClean4 cls).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none by rw [h]; rfl
  unfold trClean4 encTrGen trClean3
  repeat rw [at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
  exact no_pqxdh_post_trClean2_at cls hi

/-! ## 2. `MacLenOk`, `ShiftTermOk`, & `DhFlipKeysOk` on Call 2 and Call 4 -/

theorem macLenOk_m0Clean :
    MacLenOk (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean).mac :=
  macLenOk_computeMac _ _ _ _

theorem macLenOk_m1Clean :
    MacLenOk (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean).mac :=
  macLenOk_computeMac _ _ _ _

def rcprDhKeys2 : List DY.Bytes := [ikA, ikB, spkB, randTerm 22 32, dhsA]

def rcprDhKeys4 : List DY.Bytes := [ikA, ikB, spkB, randTerm 22 32, dhsA, dhsB1Clean]

private theorem rcpr_o1_eq :
    o1.ek = dhPk (randTerm 22 32) ∧
    o1.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (randTerm 23 32)).1 ∧
    keys1 = DY.Libsignal.PQXDH.pqxdhKdf
      (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk spkB) ikA)
        (DY.X25519.agree (dhPk ikB) (randTerm 22 32))
        (DY.X25519.agree (dhPk spkB) (randTerm 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (randTerm 23 32)).2) := by
  unfold keys1 o1 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt
    DY.Libsignal.PQXDH.aliceAgreement
  dsimp only; rw [t4_length]; exact ⟨rfl, rfl, rfl⟩

private theorem shiftBothOk_encSig {P : DY.Bytes → Prop} {st : TRState} {coins salt pt : DY.Bytes}
    (hmy : ShiftBothOk P st.myIk) (hpeer : ShiftBothOk P st.peerIk)
    (hdhs : ShiftBothOk P st.dhs) (hcks : ShiftBothOk P st.cks)
    (hspqr : ShiftBothOk P st.spqr) (hcoins : ShiftBothOk P coins)
    (hsalt : ShiftBothOk P salt) (hpt : ShiftBothOk P pt) :
    ShiftBothOk P (encSig st coins salt pt).wire ∧
    ShiftBothOk P (encSig st coins salt pt).ciphertext ∧
    ShiftBothOk P (encSig st coins salt pt).mac ∧
    ShiftBothOk P (encMsg st coins salt pt) := by
  have hmk := shiftBothOk_trMsgKeys hsalt (shiftBothOk_kdfCk hcks).2
  have hct := shiftBothOk_sym hmk.1 hmk.2.2 hpt
  have hw := shiftBothOk_trHonestWireMsg st.ns st.pn (shiftBothOk_dhPk hdhs) hct
    (shiftBothOk_spqrSend hspqr hcoins).2.2
  have hmac := shiftBothOk_computeMac hmk.2.1 hmy hpeer hw
  exact ⟨hw, hct, hmac, shiftBothOk_concat hw hmac⟩

private theorem rcpr_bothOk_call2 :
    let P : DY.Bytes → Prop := (· ∈ rcprDhKeys2)
    ShiftBothOk P o1.ek ∧ ShiftBothOk P o1.ct ∧
    ShiftBothOk P (m0Clean cls₀) ∧ ShiftBothOk P (randTerm 31 32) ∧
    ShiftBothOk P keys1.rk ∧ ShiftBothOk P keys1.pqr ∧
    ShiftBothOk P (pqm0Clean cls₀) ∧
    (∀ (p : PreKeyFields), ∀ u ∈ trialTerms [DY.Spqr.zeroKey, key0Clean cls₀]
        (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) (bobCtx2 cls₀ p),
      ShiftBothOk P u) ∧
    (∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftBothOk P r) := by
  intro P; obtain ⟨hek_eq, hct_eq, hkeys_eq⟩ := rcpr_o1_eq
  have hikA : ShiftBothOk P ikA := shiftBothOk_rand (by decide)
  have hikB : ShiftBothOk P ikB := shiftBothOk_rand (by decide)
  have hspkB : ShiftBothOk P spkB := shiftBothOk_rand (by decide)
  have hr22 : ShiftBothOk P (randTerm 22 32) := shiftBothOk_rand_ge18 (by decide)
  have hdhsA : ShiftBothOk P dhsA := shiftBothOk_rand_ge18 (by decide)
  have hpt0 : ShiftBothOk P pt0Clean := shiftBothOk_rand_ge18 (by decide)
  have hc0 : ShiftBothOk P (coins0Clean cls₀) := shiftBothOk_rand_ge18 (by decide)
  have hserA := shiftBothOk_serializedIk (shiftBothOk_dhPk hikA)
  have hserB := shiftBothOk_serializedIk (shiftBothOk_dhPk hikB)
  have hkem := shiftBothOk_kemEncap (P := P) shiftBothOk_kemPk_16
    (shiftBothOk_rand_ge18 (ts := 23) (sz := 32) (by decide))
  have hkeys := shiftBothOk_pqxdhKdf (shiftBothOk_pqxdhIkm (d4 := none)
    (shiftBothOk_agree_rand hspkB hikA
      (show spkB ∈ rcprDhKeys2 by simp [rcprDhKeys2]) (show ikA ∈ rcprDhKeys2 by simp [rcprDhKeys2]))
    (shiftBothOk_agree_rand hikB hr22
      (show ikB ∈ rcprDhKeys2 by simp [rcprDhKeys2]) (show randTerm 22 32 ∈ rcprDhKeys2 by simp [rcprDhKeys2]))
    (shiftBothOk_agree_rand hspkB hr22
      (show spkB ∈ rcprDhKeys2 by simp [rcprDhKeys2]) (show randTerm 22 32 ∈ rcprDhKeys2 by simp [rcprDhKeys2]))
    (fun _ h => by cases h) hkem.2)
  have hrk1 : ShiftBothOk P keys1.rk := hkeys_eq ▸ hkeys.1
  have hck1 : ShiftBothOk P keys1.ck := hkeys_eq ▸ hkeys.2.1
  have hpqr1 : ShiftBothOk P keys1.pqr := hkeys_eq ▸ hkeys.2.2
  have hchA0 := shiftBothOk_createChain_rand hrk1 hspkB hdhsA
    (show spkB ∈ rcprDhKeys2 by simp [rcprDhKeys2]) (show dhsA ∈ rcprDhKeys2 by simp [rcprDhKeys2])
  have hstA0_sid : ShiftBothOk P stA0.sid := shiftBothOk_concat (shiftBothOk_dhPk hdhsA) hrk1
  have hstA0_spqr : ShiftBothOk P stA0.spqr := shiftBothOk_spqrInit hpqr1 (shiftBothOk_lit _)
  have hspqrS0 := shiftBothOk_spqrSend hstA0_spqr hc0
  have hstA1_cks : ShiftBothOk P (stA1Clean cls₀).cks := (shiftBothOk_kdfCk hchA0.2).1
  have henc0 := shiftBothOk_encSig hserA hserB hdhsA hchA0.2 hstA0_spqr hc0 hspqrS0.2.1 hpt0
  refine ⟨hek_eq ▸ shiftBothOk_dhPk hr22, hct_eq ▸ hkem.1, henc0.2.2.2, hpt0,
    hrk1, hpqr1, hspqrS0.2.2, fun p u hu => ?_, fun ls hls => ?_⟩
  · refine shiftBothOk_trialTerms ?_ henc0.1 henc0.2.1 hserA hserB ?_ ?_ u hu
    · intro _ hs; rcases List.mem_cons.mp hs with rfl | hs
      · exact shiftBothOk_lit _
      · rw [List.mem_singleton.mp hs]; exact hspqrS0.2.1
    · intro _ he; simp only [bobCtx2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl; exacts [hrk1, hck1, hpqr1, hchA0.2, hstA1_cks]
    · intro _ hsd; cases hsd; exact (shiftBothOk_kdfCk hchA0.2).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · exact shiftBothOk_trStateProxyRoots _ hserA hserB hchA0.1 hdhsA hchA0.2 hstA0_sid hstA0_spqr
        fun _ hc => by rw [List.mem_singleton.mp hc]; exact ⟨shiftBothOk_dhPk hspkB, hck1⟩
    · exact shiftBothOk_trStateProxyRoots _ hserA hserB hchA0.1 hdhsA hstA1_cks hstA0_sid hspqrS0.1
        fun _ hc => by rw [List.mem_singleton.mp hc]; exact ⟨shiftBothOk_dhPk hspkB, hck1⟩

private theorem rcpr_bothOk_call4 :
    let P : DY.Bytes → Prop := (· ∈ rcprDhKeys4)
    ShiftBothOk P o1.ek ∧ ShiftBothOk P o1.ct ∧
    ShiftBothOk P (m0Clean cls₀) ∧ ShiftBothOk P (m1Clean cls₀) ∧
    ShiftBothOk P (randTerm 31 32) ∧ ShiftBothOk P (randTerm 47 32) ∧
    (∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩,
              ⟨"bob", stB2Clean cls₀⟩, ⟨"bob", stB3Clean cls₀⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftBothOk P r) := by
  intro P
  have hmono : ∀ x, x ∈ rcprDhKeys2 → P x := fun x hx => by
    simp only [rcprDhKeys2, P, rcprDhKeys4, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  have h2 := rcpr_bothOk_call2
  have hserA : ShiftBothOk P (serializedIk (dhPk ikA)) :=
    shiftBothOk_serializedIk (shiftBothOk_dhPk (shiftBothOk_rand (by decide)))
  have hserB : ShiftBothOk P (serializedIk (dhPk ikB)) :=
    shiftBothOk_serializedIk (shiftBothOk_dhPk (shiftBothOk_rand (by decide)))
  have hspkB : ShiftBothOk P spkB := shiftBothOk_rand (by decide)
  have hdhsA : ShiftBothOk P dhsA := shiftBothOk_rand_ge18 (by decide)
  have hdhsB : ShiftBothOk P dhsB1Clean := shiftBothOk_rand_ge18 (by decide)
  have hpt1 : ShiftBothOk P pt1Clean := shiftBothOk_rand_ge18 (by decide)
  have hc1 : ShiftBothOk P (coins1Clean cls₀) := shiftBothOk_rand_ge18 (by decide)
  have hpkDhsA := shiftBothOk_dhPk hdhsA
  have hrk1 := shiftBothOk_mono hmono h2.2.2.2.2.1
  have hpqr1 := shiftBothOk_mono hmono h2.2.2.2.2.2.1
  have hpqm0 := shiftBothOk_mono hmono h2.2.2.2.2.2.2.1
  have hchB1 := shiftBothOk_createChain_rand hrk1 hdhsA hspkB
    (show dhsA ∈ rcprDhKeys4 by simp [rcprDhKeys4]) (show spkB ∈ rcprDhKeys4 by simp [rcprDhKeys4])
  have hchB2 := shiftBothOk_createChain_rand hchB1.1 hdhsA hdhsB
    (show dhsA ∈ rcprDhKeys4 by simp [rcprDhKeys4]) (show dhsB1Clean ∈ rcprDhKeys4 by simp [rcprDhKeys4])
  have hstB2_sid : ShiftBothOk P (stB2Clean cls₀).sid :=
    shiftBothOk_concat (shiftBothOk_normalizeX25519Key hpkDhsA) hrk1
  have hstB2_spqr : ShiftBothOk P (stB2Clean cls₀).spqr :=
    shiftBothOk_spqrRecvSt (shiftBothOk_spqrInit hpqr1 (shiftBothOk_lit _)) hpqm0
  have hcB'_ck : ShiftBothOk P cB'Clean.chainKey := (shiftBothOk_kdfCk hchB1.2).1
  have hspqrS1 := shiftBothOk_spqrSend hstB2_spqr hc1
  have hstB3_cks : ShiftBothOk P (stB3Clean cls₀).cks := (shiftBothOk_kdfCk hchB2.2).1
  have henc1 := shiftBothOk_encSig hserB hserA hdhsB hchB2.2 hstB2_spqr hc1 hspqrS1.2.1 hpt1
  refine ⟨shiftBothOk_mono hmono h2.1, shiftBothOk_mono hmono h2.2.1,
    shiftBothOk_mono hmono h2.2.2.1, henc1.2.2.2,
    shiftBothOk_mono hmono h2.2.2.2.1, hpt1, fun ls hls => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl | rfl
  · exact fun r hr => shiftBothOk_mono hmono (h2.2.2.2.2.2.2.2.2 _ (by simp) r hr)
  · exact fun r hr => shiftBothOk_mono hmono (h2.2.2.2.2.2.2.2.2 _ (by simp) r hr)
  · exact shiftBothOk_trStateProxyRoots _ hserB hserA hchB2.1 hdhsB hchB2.2 hstB2_sid hstB2_spqr
      fun _ hc => by rw [List.mem_singleton.mp hc]; exact ⟨hpkDhsA, hcB'_ck⟩
  · exact shiftBothOk_trStateProxyRoots _ hserB hserA hchB2.1 hdhsB hstB3_cks hstB2_sid hspqrS1.1
      fun _ hc => by rw [List.mem_singleton.mp hc]; exact ⟨hpkDhsA, hcB'_ck⟩

theorem rcpr_shiftTermOk_all :
    ShiftTermOk o1.ek ∧ ShiftTermOk o1.ct ∧
    ShiftTermOk (m0Clean cls₀) ∧ ShiftTermOk (m1Clean cls₀) ∧
    ShiftTermOk (randTerm 31 32) ∧ ShiftTermOk (randTerm 47 32) ∧
    (∀ (p : PreKeyFields), ∀ u ∈ trialTerms [DY.Spqr.zeroKey, key0Clean cls₀]
        (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) (bobCtx2 cls₀ p),
      ShiftTermOk u) ∧
    (∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩,
              ⟨"bob", stB2Clean cls₀⟩, ⟨"bob", stB3Clean cls₀⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) :=
  let h4 := rcpr_bothOk_call4
  ⟨h4.1.1, h4.2.1.1, h4.2.2.1.1, h4.2.2.2.1.1, h4.2.2.2.2.1.1, h4.2.2.2.2.2.1.1,
   fun p u hu => (rcpr_bothOk_call2.2.2.2.2.2.2.2.1 p u hu).1,
   fun ls hls r hr => (h4.2.2.2.2.2.2 ls hls r hr).1⟩

theorem rcpr_dhFlipKeysOk_call2 :
    DhFlipKeysOk (· ∈ rcprDhKeys2) o1.ek ∧ DhFlipKeysOk (· ∈ rcprDhKeys2) o1.ct ∧
    DhFlipKeysOk (· ∈ rcprDhKeys2) (m0Clean cls₀) ∧
    DhFlipKeysOk (· ∈ rcprDhKeys2) (randTerm 31 32) ∧
    (∀ (p : PreKeyFields), ∀ u ∈ trialTerms [DY.Spqr.zeroKey, key0Clean cls₀]
        (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) (bobCtx2 cls₀ p),
      DhFlipKeysOk (· ∈ rcprDhKeys2) u) ∧
    (∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ rcprDhKeys2) r) :=
  let h2 := rcpr_bothOk_call2
  ⟨h2.1.2, h2.2.1.2, h2.2.2.1.2, h2.2.2.2.1.2,
   fun p u hu => (h2.2.2.2.2.2.2.2.1 p u hu).2,
   fun ls hls r hr => (h2.2.2.2.2.2.2.2.2 ls hls r hr).2⟩

theorem rcpr_dhFlipKeysOk_call4 :
    DhFlipKeysOk (· ∈ rcprDhKeys4) o1.ek ∧ DhFlipKeysOk (· ∈ rcprDhKeys4) o1.ct ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) (m0Clean cls₀) ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) (m1Clean cls₀) ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) (randTerm 31 32) ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) (randTerm 47 32) ∧
    (∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩,
              ⟨"bob", stB2Clean cls₀⟩, ⟨"bob", stB3Clean cls₀⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ rcprDhKeys4) r) :=
  let h4 := rcpr_bothOk_call4
  ⟨h4.1.2, h4.2.1.2, h4.2.2.1.2, h4.2.2.2.1.2, h4.2.2.2.2.1.2, h4.2.2.2.2.2.1.2,
   fun ls hls r hr => (h4.2.2.2.2.2.2 ls hls r hr).2⟩

theorem rcpr_shiftTermOk_whisperTrials4
    {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    (hne29 : gamma interp' S0 g0 (dhPk spkB) ≠ gamma interp' S0 g0 (dhPk dhsB1Clean))
    (hne69 : gamma interp' S0 g0 (dhPk dhsA) ≠ gamma interp' S0 g0 (dhPk dhsB1Clean)) :
    ∀ u ∈ (whisperTrials interp' r0 S0 g0 (trClean4 cls₀)
        (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)).flatMap
        (trialTerms [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀]
          (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)),
      ShiftTermOk u ∧ DhFlipKeysOk (· ∈ rcprDhKeys4) u := by
  let P : DY.Bytes → Prop := (· ∈ rcprDhKeys4)
  have h4 := rcpr_bothOk_call4.2.2.2.2.2.2
  have hstA0_rk := h4 ⟨"alice", stA0⟩ (by simp) stA0.rk (by simp [trStateProxyRoots])
  have hstA0_spqr := h4 ⟨"alice", stA0⟩ (by simp) stA0.spqr (by simp [trStateProxyRoots])
  have hstB2_rk := h4 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).rk (by simp [trStateProxyRoots])
  have hstB2_spqr := h4 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).spqr (by simp [trStateProxyRoots])
  have hstB2_cks := h4 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).cks (by simp [trStateProxyRoots])
  have hserA := h4 ⟨"alice", stA0⟩ (by simp) stA0.myIk (by simp [trStateProxyRoots])
  have hserB := h4 ⟨"alice", stA0⟩ (by simp) stA0.peerIk (by simp [trStateProxyRoots])
  have hdhsA : ShiftBothOk P dhsA := shiftBothOk_rand_ge18 (by decide)
  have hdhsB : ShiftBothOk P dhsB1Clean := shiftBothOk_rand_ge18 (by decide)
  have hc1 : ShiftBothOk P (coins1Clean cls₀) := shiftBothOk_rand_ge18 (by decide)
  have hkey0 : ShiftBothOk P (key0Clean cls₀) :=
    (shiftBothOk_spqrSend hstA0_spqr (shiftBothOk_rand_ge18 (ts := 32) (by decide))).2.1
  have hkey1 : ShiftBothOk P (key1Clean cls₀) := (shiftBothOk_spqrSend hstB2_spqr hc1).2.1
  have henc1 := shiftBothOk_encSig hserB hserA hdhsB hstB2_cks hstB2_spqr hc1 hkey1
    (shiftBothOk_rand_ge18 (ts := 47) (sz := 32) (by decide))
  have hckA := (shiftBothOk_createChain_rand hstA0_rk hdhsB hdhsA
    (show dhsB1Clean ∈ rcprDhKeys4 by simp [rcprDhKeys4])
    (show dhsA ∈ rcprDhKeys4 by simp [rcprDhKeys4])).2
  have hckB := (shiftBothOk_createChain_rand hstB2_rk hdhsB hdhsB
    (show dhsB1Clean ∈ rcprDhKeys4 by simp [rcprDhKeys4])
    (show dhsB1Clean ∈ rcprDhKeys4 by simp [rcprDhKeys4])).2
  have hsalts : ∀ s ∈ [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀], ShiftBothOk P s := by
    intro _ hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl; exacts [shiftBothOk_lit _, hkey0, hkey1]
  intro u hu
  obtain ⟨ctx, hctx, htu⟩ := List.mem_flatMap.mp hu
  have mk : ∀ {pIk mIk ck : DY.Bytes}, ctx.peerIk = pIk → ctx.myIk = mIk →
      ctx.extra = [ck, (DY.Libsignal.TripleRatchet.kdfCk ck).1] →
      ctx.seed? = some (DY.Libsignal.TripleRatchet.kdfCk ck).2 →
      ShiftBothOk P pIk → ShiftBothOk P mIk → ShiftBothOk P ck → ShiftBothOk P u :=
    fun hp hm he hs hpOk hmOk hck =>
      shiftBothOk_trialTerms hsalts henc1.1 henc1.2.1 (hp ▸ hpOk) (hm ▸ hmOk)
        (fun _ hme => by
          rw [he] at hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
          rcases hme with rfl | rfl; exacts [hck, (shiftBothOk_kdfCk hck).1])
        (fun _ hsd => by rw [hs] at hsd; cases hsd; exact (shiftBothOk_kdfCk hck).2) u htu
  rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
    ⟨hp, hm, he, _, hs⟩ | ⟨hp, hm, he, _, hs⟩
  · exact mk hp hm he hs hserB hserA hckA
  · exact mk hp hm he hs hserA hserB hckB

/-! ## 3. Single Kernel Certificate for `ExtraLeavesDisjoint` (Call 2 & Call 4) -/

private def checkExtraRcprBool (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  (extraLeaves.all fun e =>
    ((e.2.2.length == 32) || (e.2.2.length == 64)) &&
    (e.2.2.drop (e.2.2.length - 2) != [0x01#8, 0x00#8])) &&
  (extraLeaves.all fun e =>
    (List.range dagSize).all fun i => e.2.2 != realDagBytes i) &&
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  ((List.range dagSize).all fun i =>
    !(dagOp i).isAI ||
    (let b := realDagBytes i
     (extraLeaves.all fun e =>
       !(decide (e.2.2.length ≤ b.length) &&
         (b.drop (b.length - e.2.2.length) == e.2.2))) &&
     (b.length != 1) &&
     (shiftPqxdhSerNameBytes.all fun lb => b != lb)))

private theorem cert_extraRcpr_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
      forceExtraLeaves (shiftExtraLeavesKg
        ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false)
        checkExtraRcprBool) = true := by
  rfl_kernel

private theorem cert_extraRcpr :
    checkExtraRcprBool (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := cert_extraRcpr_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceExtraLeaves_eq] at h; exact h

private theorem suffix_0100_of_stateAnchorPair {interp' : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {ls : DY.PersistentLocalState.LocalState TRState}
    {cLast : RecvChain} (hlast : ls.state.recv.getLast? = some cLast) (hr : 1 ≤ cLast.rIdx) :
    [0x01#8, 0x00#8] <:+
      (gamma interp' S0 g (stateAnchorPair ls).1 ++ gamma interp' S0 g (stateAnchorPair ls).2) := by
  have hanch : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair; rw [hlast]
  rw [hanch]
  obtain ⟨pre, hpre⟩ := (safeMemo2Real_recvTail (interp := interp') (S := S0) (g := g)
    (pts := ([] : List DY.Bytes)) hr).2
  exact ⟨gamma interp' S0 g cLast.chainKey ++ pre, by rw [List.append_assoc, hpre]⟩

private theorem ptBytes_safe_inj (j : Nat) (hj : j < 2) :
    (sendPtBytes j).length < 8 ∧ (sendPtBytes j).length ≠ 1 ∧
    ¬ ([0x01#8, 0x00#8] <:+ sendPtBytes j) ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes, sendPtBytes j ≠ lb) := by
  have hb : ∀ k ∈ [0, 1],
      decide ((sendPtBytes k).length < 8) && ((sendPtBytes k).length != 1) &&
      ((sendPtBytes k).drop ((sendPtBytes k).length - 2) != [0x01#8, 0x00#8]) &&
      (shiftPqxdhSerNameBytes.all fun lb => sendPtBytes k != lb) = true := by decide +kernel
  have h1 := hb j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, fun hsub => h1.1.2 (suffix_drop_eq hsub).2, h1.2⟩

private theorem cert_rcpr_dhPk_dag_props :
    ([27, 28, 29, 68, 69, 116].all fun id =>
      decide (id < dagSize) && (dagOp id).isAI && decide (8 ≤ (realDagBytes id).length)) = true := by
  rfl_kernel

private theorem rcpr_dhPk_dag_props {id : Nat} (hid : id ∈ [27, 28, 29, 68, 69, 116]) :
    id < dagSize ∧ (dagOp id).isAI = true ∧ 8 ≤ (realDagBytes id).length := by
  have h := List.all_eq_true.mp cert_rcpr_dhPk_dag_props id hid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩

private theorem extraAndDhDisjoint_rcpr_of_safeMemo2Real
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {vis0 : List VisEntry} {tr0 : ExecTrace} {newTerms0 dhKeys : List DY.Bytes}
    (hPtsSub : ∀ u ∈ plaintextTerms vis0, u = randTerm 31 32 ∨ u = randTerm 47 32)
    (hPref : ∀ t ∈ prefixTerms r tr0 vis0,
      SafeMemo2Real interp' S0 (gClean r cls₀) (plaintextTerms vis0) t)
    (hNew : ∀ t ∈ newTerms0,
      SafeMemo2Real interp' S0 (gClean r cls₀) (plaintextTerms vis0) t)
    (hStsAnchor : ∀ ls ∈ storedStates r tr0,
      ∃ cLast, ls.state.recv.getLast? = some cLast ∧ 1 ≤ cLast.rIdx)
    (hDhAt : ∀ s ∈ dhKeys,
      ∃ id ∈ [27, 28, 29, 68, 69, 116],
        TermAtReal interp' S0 (gClean r cls₀) (plaintextTerms vis0) (dhPk s) id) :
    ExtraLeavesDisjoint interp' r S0 (gClean r cls₀) tr0 vis0 newTerms0
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean r cls₀) tr0 vis0 newTerms0
      (shiftExtraLeavesKg keygenSetup false) dhKeys := by
  have hcert := cert_extraRcpr; unfold checkExtraRcprBool at hcert
  simp only [Bool.and_eq_true, List.all_eq_true] at hcert
  obtain ⟨⟨⟨⟨hExLen, hExDag⟩, hExPair⟩, hExLit⟩, hAiEx⟩ := hcert
  have hExProps : ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      (e.2.2.length = 32 ∨ e.2.2.length = 64) ∧ ¬ ([0x01#8, 0x00#8] <:+ e.2.2) := by
    intro e he; have h1 := hExLen e he
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    exact ⟨h1.1, fun hsub => h1.2 (suffix_drop_eq hsub).2⟩
  have hAnchor01 : ∀ ls ∈ storedStates r tr0,
      [0x01#8, 0x00#8] <:+ (gamma interp' S0 (gClean r cls₀) (stateAnchorPair ls).1 ++
        gamma interp' S0 (gClean r cls₀) (stateAnchorPair ls).2) := fun ls hls => by
    obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
    exact suffix_0100_of_stateAnchorPair (interp' := interp') (S0 := S0)
      (g := gClean r cls₀) hlast hr
  have hAiSafe : ∀ {id : Nat} (hid : id < dagSize) (hai : (dagOp id).isAI = true),
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ (e.2.2 <:+ realDagBytes id)) ∧
      (∀ ls ∈ storedStates r tr0,
        ¬ ((gamma interp' S0 (gClean r cls₀) (stateAnchorPair ls).1 ++
            gamma interp' S0 (gClean r cls₀) (stateAnchorPair ls).2) <:+ realDagBytes id)) ∧
      (realDagBytes id).length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, realDagBytes id ≠ lb) := fun {id} hid hai => by
    have h1 := hAiEx id (List.mem_range.mpr hid)
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun ls hls hsub =>
        realDag_no_ai_0100_sfx hid hai (List.IsSuffix.trans (hAnchor01 ls hls) hsub),
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
    have h2 := eq_false_of_not_eq_true (h1.1.1 e he)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2; exact h2 hdrop
  have hSafeDisj : ∀ {t : DY.Bytes}, SafeMemo2Real interp' S0 (gClean r cls₀) (plaintextTerms vis0) t →
      ∀ y ∈ (gamma' interp' S0 (gClean r cls₀) t).memo,
      ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ y.2.2 := by
    intro t ht y hy e he heq; have hpe := hExProps e he
    rcases ht y hy with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨id, hid, _, hby, _⟩
    · rw [← heq] at hlt; rcases hpe.1 with h | h <;> omega
    · rw [← heq] at hlt; rcases hpe.1 with h | h <;> omega
    · rw [← heq] at hsfx; exact hpe.2 hsfx
    · exact bne_iff_ne.mp (hExDag e he id (List.mem_range.mpr hid)) (heq.trans hby)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro e he y hy
    rcases List.mem_append.mp hy with hp | hn
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hp; exact hSafeDisj (hPref t ht) y hmy e he
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hn; exact hSafeDisj (hNew t ht) y hmy e he
  · intro e he ls hls hsub; exact (hExProps e he).2 (List.IsSuffix.trans (hAnchor01 ls hls) hsub)
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := hExPair e₁ he₁ e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub; have hf := eq_false_of_not_eq_true h
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at hf; exact absurd hdrop hf
  · intro e he; have h1 := hExLit e he
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
  · intro y hy hinj; obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    rcases hNew t ht y hmy with ⟨hpt_mem, _⟩ | ⟨hnai, _⟩ | ⟨id, hid, _, hby, hai⟩
    · obtain ⟨hgam_y, _⟩ := memo_entry_inv interp' S0 (gClean r cls₀) t y.1 y.2.1 y.2.2 hmy
      have hbytes_j : ∃ j < 2, y.2.2 = sendPtBytes j := by
        rcases hPtsSub y.1 hpt_mem with h31 | h47
        · exact ⟨0, by decide, by rw [hgam_y, h31, (gamma'_randTerm_32 ..).2, gClean_sigma_31, ev1In_eq]; decide +kernel⟩
        · exact ⟨1, by decide, by rw [hgam_y, h47, (gamma'_randTerm_32 ..).2, gClean_sigma_47, ev3In_eq]; decide +kernel⟩
      obtain ⟨j, hj, hby⟩ := hbytes_j
      obtain ⟨hlt8, hne1, hno01, hnames⟩ := ptBytes_safe_inj j hj
      rw [hby]
      exact ⟨fun e he hsub => by have := List.IsSuffix.length_le hsub; rcases (hExProps e he).1 with h | h <;> omega,
        fun ls hls hsub => hno01 (List.IsSuffix.trans (hAnchor01 ls hls) hsub), hne1, hnames⟩
    · rw [hnai] at hinj; cases hinj
    · rw [hby]; exact hAiSafe hid (hai hinj)
  · intro s hs y hy hbytes
    obtain ⟨id, hid_mem, ht⟩ := hDhAt s hs
    obtain ⟨hid, hai, hlen8⟩ := rcpr_dhPk_dag_props hid_mem
    have hfrom : ∀ t, SafeMemo2Real interp' S0 (gClean r cls₀) (plaintextTerms vis0) t →
        y ∈ (gamma' interp' S0 (gClean r cls₀) t).memo →
        (gamma' interp' S0 (gClean r cls₀) (dhPk s)).shape = y.2.1 := fun t hst hmy => by
      rcases hst y hmy with ⟨_, hlt8⟩ | ⟨_, hlt8 | hsfx⟩ | ⟨id2, hid2, hysh, hyby, _⟩
      · rw [← hbytes, ht.gamma_eq] at hlt8; omega
      · rw [← hbytes, ht.gamma_eq] at hlt8; omega
      · rw [← hbytes, ht.gamma_eq] at hsfx; exact absurd hsfx (realDag_no_ai_0100_sfx hid hai)
      · have heq_id := realDag_no_collision id hid id2 hid2 (Or.inl hai)
          (ht.gamma_eq.symm.trans (hbytes.trans hyby))
        subst heq_id; exact ht.2.2.1.trans hysh.symm
    rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hp | hn
    · obtain ⟨t, ht_m, hmy⟩ := List.mem_flatMap.mp hp; exact hfrom t (hPref t ht_m) hmy
    · obtain ⟨t, ht_m, hmy⟩ := List.mem_flatMap.mp hn; exact hfrom t (hNew t ht_m) hmy
  · intro s₁ hs₁ s₂ hs₂ hbytes
    obtain ⟨id1, hid1_mem, ht1⟩ := hDhAt s₁ hs₁
    obtain ⟨id2, hid2_mem, ht2⟩ := hDhAt s₂ hs₂
    obtain ⟨hid1, hai1, _⟩ := rcpr_dhPk_dag_props hid1_mem
    obtain ⟨hid2, _, _⟩ := rcpr_dhPk_dag_props hid2_mem
    have heq_id := realDag_no_collision id1 hid1 id2 hid2 (Or.inl hai1)
      (ht1.gamma_eq.symm.trans (hbytes.trans ht2.gamma_eq))
    subst heq_id; exact ht1.2.2.1.trans ht2.2.2.1.symm
  · intro s hs; obtain ⟨id, hid_mem, ht⟩ := hDhAt s hs
    obtain ⟨hid, hai, _⟩ := rcpr_dhPk_dag_props hid_mem
    rw [ht.gamma_eq]; exact hAiSafe hid hai

theorem extraAndDhDisjoint_rcpr_call2
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {p0 : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp', realCliHooks) r)
    (hSpqr : RealSpqrSemantics S0)
    (hghost : GhostAndSemMatchSetup interp' r S0 (gClean r cls₀)) (hpId : p0.preKeyId = none) :
    ExtraLeavesDisjoint interp' r S0 (gClean r cls₀)
      (runTrace r (ssClean cls₀ 2)) (visClean r cls₀ 2)
      ([o1.ek, o1.ct, m0Clean cls₀] ++
        (bobTrials r (runTrace r (ssClean cls₀ 2)) p0 ⟨o1.ek, o1.ct, m0Clean cls₀⟩
          (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 2))
            (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)))
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean r cls₀)
      (runTrace r (ssClean cls₀ 2)) (visClean r cls₀ 2)
      ([o1.ek, o1.ct, m0Clean cls₀] ++
        (bobTrials r (runTrace r (ssClean cls₀ 2)) p0 ⟨o1.ek, o1.ct, m0Clean cls₀⟩
          (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 2))
            (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)))
      (shiftExtraLeavesKg keygenSetup false) rcprDhKeys2 := by
  obtain ⟨hpts_eq, _⟩ := visClean_2_terms_real hfit
  have hh := handshake_termAtReal (plaintextTerms (visClean r cls₀ 2)) hfit hghost
  obtain ⟨hPref, hNew⟩ := safeMemo2Real_call2_bundle hfit hSpqr hghost hpId
  obtain ⟨htr2, hst2, _, _⟩ := summary_at_2 cls₀
  refine extraAndDhDisjoint_rcpr_of_safeMemo2Real
    (fun _ hu => Or.inl (List.mem_singleton.mp (hpts_eq ▸ hu))) hPref hNew
    (fun ls hls => by
      rw [(runTrace_eq_r0_real hfit _).trans htr2, storedStates_r_eq_r0_real hfit, hst2] at hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl <;> exact ⟨cA0Clean, rfl, by decide⟩)
    (fun s hs => by
      simp only [rcprDhKeys2, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      exacts [⟨27, by simp, hh.pk0⟩, ⟨28, by simp, hh.pk1⟩, ⟨29, by simp, hh.pk2⟩,
        ⟨68, by simp, rcpr_o1_eq.1 ▸ hh.ek⟩, ⟨69, by simp, hh.pk4⟩])

theorem extraAndDhDisjoint_rcpr_call4
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp', realCliHooks) r)
    (hSpqr : RealSpqrSemantics S0)
    (hghost : GhostAndSemMatchSetup interp' r S0 (gClean r cls₀)) :
    ExtraLeavesDisjoint interp' r S0 (gClean r cls₀)
      (runTrace r (ssClean cls₀ 4)) (visClean r cls₀ 4)
      (m1Clean cls₀ ::
        (whisperTrials interp' r S0 (gClean r cls₀) (runTrace r (ssClean cls₀ 4))
          (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 4))
            (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)))
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean r cls₀)
      (runTrace r (ssClean cls₀ 4)) (visClean r cls₀ 4)
      (m1Clean cls₀ ::
        (whisperTrials interp' r S0 (gClean r cls₀) (runTrace r (ssClean cls₀ 4))
          (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 4))
            (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)))
      (shiftExtraLeavesKg keygenSetup false) rcprDhKeys4 := by
  obtain ⟨hpts_eq, _⟩ := visClean_4_terms_real hfit
  have hpt0 : randTerm (sendPtTs 0) 32 ∈ plaintextTerms (visClean r cls₀ 4) :=
    hpts_eq ▸ List.mem_cons_self
  have hpt1 : randTerm (sendPtTs 1) 32 ∈ plaintextTerms (visClean r cls₀ 4) :=
    hpts_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have w := walk_calls_0_to_3_real (pts := plaintextTerms (visClean r cls₀ 4))
    hfit hSpqr hghost hpt0 hpt1
  obtain ⟨hPref, hNew⟩ := safeMemo2Real_call4_bundle hfit hSpqr hghost
  obtain ⟨htr4, hst4, _, _, _⟩ := summary_at_4 cls₀
  refine extraAndDhDisjoint_rcpr_of_safeMemo2Real
    (fun _ hu => by simpa only [hpts_eq, List.mem_cons, List.not_mem_nil, or_false] using hu)
    hPref hNew
    (fun ls hls => by
      rw [(runTrace_eq_r0_real hfit _).trans htr4, storedStates_r_eq_r0_real hfit, hst4] at hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl
      exacts [⟨cA0Clean, rfl, by decide⟩, ⟨cA0Clean, rfl, by decide⟩,
        ⟨cB'Clean, rfl, by decide⟩, ⟨cB'Clean, rfl, by decide⟩])
    (fun s hs => by
      simp only [rcprDhKeys4, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨27, by simp, w.hh.pk0⟩, ⟨28, by simp, w.hh.pk1⟩, ⟨29, by simp, w.hh.pk2⟩,
        ⟨68, by simp, rcpr_o1_eq.1 ▸ w.hh.ek⟩, ⟨69, by simp, w.hh.pk4⟩, ⟨116, by simp, w.t_pk5⟩])

/-! ## 4. Single-Ghost `.send` Refutation for Call 3 (`bob send "m1"`) -/

private theorem cert_ev3_no_coin_infix :
    decide (0 < Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev3InFast.length ∧
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev3InFast.length < 8) &&
    ([Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev0CoinsFast,
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev1CoinsFast,
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev2CoinsFast].all fun c =>
        !hasInfix Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev3InFast c) = true := by
  rfl_kernel

private theorem ev3_no_coin_infix :
    (0 < (ev 3).input.length ∧ (ev 3).input.length < 8) ∧
    ∀ rEv ∈ [ev 0, ev 1, ev 2], ¬ ((ev 3).input <:+: rEv.coins) := by
  have hb := cert_ev3_no_coin_infix
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  rw [ev3In_eq]
  refine ⟨hb.1, fun rEv hrEv hinf => ?_⟩
  have hbad : ∀ c, c ∈ [Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev0CoinsFast,
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev1CoinsFast,
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev2CoinsFast] →
      ¬ (Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev3InFast <:+: c) :=
    fun c hc hi => by have h1 := hb.2 c hc; rw [hasInfix_of_isInfix hi] at h1; cases h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrEv
  rcases hrEv with rfl | rfl | rfl
  · exact hbad _ (by simp) (Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev0Coins_eq ▸ hinf)
  · exact hbad _ (by simp) (Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev1Coins_eq ▸ hinf)
  · exact hbad _ (by simp) (Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev2Coins_eq ▸ hinf)

theorem not_memoCollisionOn_ev3_rcpr
    {interp' : ExternInterpretation} {r0 : ProtocolSetup}
    {S0 : OpaqueSymbolSemantics} {g0 : Ghost} {ss0 : List Step} {vis0 : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp', realCliHooks) r0)
    (hex : Explains interp' r0 S0 g0 ss0 vis0 [.run (ev 0), .run (ev 1), .run (ev 2)])
    (hσ : g0.σ (runTrace r0 ss0).length 32 = (ev 3).input) :
    ¬ MemoCollisionOn interp' r0 S0 g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
        (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
        [randTerm (runTrace r0 ss0).length 32] := by
  obtain ⟨⟨hlen_pos, hlen_lt8⟩, hno_infix⟩ := ev3_no_coin_infix
  refine not_memoCollisionOn_send_of_rand hfit.1.1.1 hex (by omega)
    (fun rEv hrEv => hno_infix rEv (by simpa only [List.mem_cons, List.not_mem_nil, or_false,
      CliEvent.run.injEq] using hrEv))
    hσ fun _ ht₀ u sh hmemo hinj hnk hgam hss32 => ?_
  have hsk := hgam ▸ prefixTerms_symKemOK hfit rcprTrace_eq_list ⟨_, ev3_party_cmd.2⟩ hex ht₀
    (u, sh, (ev 3).input) hmemo
  exact nonRandom_assumedInjective_lt8 hfit.1.2.1.1 hfit.1.2.2 S0 g0 (runTrace r0 ss0) u sh
    hinj hnk hss32 (hgam ▸ prefixTerms_trunc8OK hex ht₀ (u, sh, (ev 3).input) hmemo)
    hsk.1 hsk.2.1 hsk.2.2 (hgam ▸ hlen_pos) (hgam ▸ hlen_lt8)

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.NodesHelper
