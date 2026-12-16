/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Natural.Bug20.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import BugInjection.Proofs.Binary.NodesClean4Helper
import BugInjection.Proofs.Binary.NodesMemoCommon
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
`+Δ` shift helpers for `N20SkippedMessageKeyFindWithoutRemove.Nodes`, delegating shared 4-call
clean-prefix proofs to `BugInjection.Proofs.Binary.NodesClean4Helper`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.NodesHelper

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet (TRState createChain kdfCk)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup OpaqueSymbolSemantics ProtocolSetup TrialCtx bobTrials gamma
   honestSaltsOf randTerm runTrace trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli
  (keygenSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (trStateProxyRoots)
open BugInjection.Proofs.Binary.NodesClean4Helper
  (clean4_bothOk_all dhKeysClean5 dhKeysClean6 extraAndDhDisjoint_clean4_c1
   extraAndDhDisjoint_clean4_call3 forceCandList forceCandList_eq noPostPqSt_tr3Clean
   noPostPqSt_tr4Clean tr3Clean_net_25_26_44)
open BugInjection.Proofs.Binary.NodesMemoCommon (forceExtraLeaves forceExtraLeaves_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk macLenOk_computeMac)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesDisjointBool shiftExtraLeavesKg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk)

/-! ## 1. Post-Setup `PQXDHState` Absence, `tr3Clean` Sent Handles, & Trials -/

theorem no_pqxdh_post_tr3Clean (cl1 cl2 : Nat) :
    ∀ i, 22 ≤ i → (tr3Clean cl1 cl2).getLocalStateAt PQXDHState i = none :=
  noPostPqSt_tr3Clean cl1 cl2

theorem no_pqxdh_post_tr4Clean (cl1 cl2 : Nat) :
    ∀ i, 22 ≤ i → (tr4Clean cl1 cl2).getLocalStateAt PQXDHState i = none :=
  noPostPqSt_tr4Clean cl1 cl2

theorem tr3Clean_sent_25_26_44 :
    (tr3Clean 64 64).getMessageSentAt 25 = some oClean.ek ∧
    (tr3Clean 64 64).getMessageSentAt 26 = some oClean.ct ∧
    (tr3Clean 64 64).getMessageSentAt 44 = some (m2Clean 64 64) :=
  tr3Clean_net_25_26_44

theorem macLenOk_m1Clean : MacLenOk (msg1Clean 64).mac := macLenOk_computeMac _ _ _ _
theorem macLenOk_m2Clean : MacLenOk (msg2Clean 64 64).mac := macLenOk_computeMac _ _ _ _

theorem bobTrials_c2_eq_local {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∃ ownS,
      bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64) =
        [{ peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
           extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                     stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
           ownSalts := [ownS], seed? := some (kdfCk (stA1Clean 64).cks).2 }] :=
  ⟨spqrKeyC2TrialClean, bobTrials_c2_eq hp⟩

theorem whisperTrials_c1_cases_local {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : FitsPins r)
    (hspk_ne_dhs_γ :
      gamma interp S (gClean g) oClean.spk ≠ gamma interp S (gClean g) (msg1Clean 64).ratchetKey) :
    ∀ ctx ∈ whisperTrials interp r S (gClean g) (tr4Clean 64 64) (msg1Clean 64),
      (ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
       (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                     (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
        ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
       ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2) ∨
      (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
      (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
       ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2) := by
  have hc := whisperTrials_c1_cases hp hspk_ne_dhs_γ
    (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64)
  intro ctx hctx
  rcases hc ctx hctx with ⟨a, b, c, d, _⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d, _⟩
  · exact Or.inl ⟨a, b, c, d⟩
  · exact Or.inr (Or.inl ⟨a, b, c⟩)
  · exact Or.inr (Or.inr ⟨a, b, c, d⟩)

/-! ## 2. `ShiftTermOk` & `DhFlipKeysOk` Bundles -/

@[expose] def n20DhKeys3 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32]

@[expose] def n20DhKeys4 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32, dhsBClean]

theorem n20_shiftTermOk_all :
    ShiftTermOk oClean.ek ∧ ShiftTermOk oClean.ct ∧
    ShiftTermOk (m1Clean 64) ∧ ShiftTermOk (m2Clean 64 64) ∧
    ShiftTermOk (randTerm 31 32) ∧ ShiftTermOk (randTerm 38 32) ∧
    (∀ ownS, ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)
        { peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
          extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                    stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
          ownSalts := [ownS], seed? := some (kdfCk (stA1Clean 64).cks).2 },
      ShiftTermOk u) ∧
    (∀ ctx : TrialCtx,
      ((ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
        (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
         ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
        ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2) ∨
       (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
       (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
        ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2)) →
      ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64) ctx,
        ShiftTermOk u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩,
              ⟨"alice", stA2Clean 64 64⟩, ⟨"bob", stB3Clean 64 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) :=
  let h := clean4_bothOk_all
  ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1.1,
   fun ownS u hu => (h.2.2.2.2.2.2.1 [ownS] u hu).1,
   fun ctx hctx u hu => (h.2.2.2.2.2.2.2.1 ctx hctx u hu).1,
   fun ls hls r hr => by
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
     rcases hls with rfl | rfl | rfl | rfl
     · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
     · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
     · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
     · exact (h.2.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1⟩

theorem n20_dhFlipKeysOk_all :
    DhFlipKeysOk (· ∈ n20DhKeys3) oClean.ek ∧ DhFlipKeysOk (· ∈ n20DhKeys3) oClean.ct ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) (m1Clean 64) ∧ DhFlipKeysOk (· ∈ n20DhKeys3) (m2Clean 64 64) ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) (randTerm 31 32) ∧ DhFlipKeysOk (· ∈ n20DhKeys3) (randTerm 38 32) ∧
    (∀ ownS, ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)
        { peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
          extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                    stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
          ownSalts := [ownS], seed? := some (kdfCk (stA1Clean 64).cks).2 },
      DhFlipKeysOk (· ∈ n20DhKeys3) u) ∧
    (∀ ctx : TrialCtx,
      ((ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
        (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
         ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
        ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2) ∨
       (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
       (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
        ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2)) →
      ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64) ctx,
        DhFlipKeysOk (· ∈ n20DhKeys3) u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩, ⟨"alice", stA2Clean 64 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ n20DhKeys3) r) ∧
    (∀ r ∈ trStateProxyRoots ⟨"bob", stB3Clean 64 64⟩, DhFlipKeysOk (· ∈ n20DhKeys4) r) :=
  let h := clean4_bothOk_all
  ⟨h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.1.2, h.2.2.2.2.1.2, h.2.2.2.2.2.1.2,
   fun ownS u hu => (h.2.2.2.2.2.2.1 [ownS] u hu).2,
   fun ctx hctx u hu => (h.2.2.2.2.2.2.2.1 ctx hctx u hu).2,
   fun ls hls r hr => (h.2.2.2.2.2.2.2.2.1 ls hls r hr).2,
   fun r hr => (h.2.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).2⟩

/-! ## 3. Kernel-Certified `ExtraLeavesDisjoint` & `DhKeysDisjoint` (Call 3 & Call 4) -/

private theorem cert_extraN20_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceCandList cleanMasterCsLit fun ms =>
     forceExtraLeaves
       (shiftExtraLeavesKg
         ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false) fun ex =>
      shiftExtraLeavesDisjointBool ms [[0x01#8, 0x00#8]] ex &&
      ex.all (fun e => decide (8 ≤ e.2.2.length))) = true := by
  rfl_kernel

private theorem cert_extraN20 :
    shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]]
        (shiftExtraLeavesKg keygenSetup false) = true ∧
    (shiftExtraLeavesKg keygenSetup false).all (fun e => decide (8 ≤ e.2.2.length)) = true := by
  have h := cert_extraN20_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceCandList_eq, forceExtraLeaves_eq,
      Bool.and_eq_true] at h
  exact h

theorem extraAndDhDisjoint_n20_call3
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    (hSpqr : RealSpqrSemantics S0) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp' r S0 g) :
    ExtraLeavesDisjoint interp' r S0 (gClean g)
      (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (runTrace r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩
          (msg2Clean 64 64)).flatMap
          (trialTerms (honestSaltsOf r (ss3Clean 64 64)) (msg2Clean 64 64)))
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean g)
      (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (runTrace r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩
          (msg2Clean 64 64)).flatMap
          (trialTerms (honestSaltsOf r (ss3Clean 64 64)) (msg2Clean 64 64)))
      (shiftExtraLeavesKg keygenSetup false) n20DhKeys3 :=
  extraAndDhDisjoint_clean4_call3 hc hReal hSpqr hp hsetup cert_extraN20.1 cert_extraN20.2

theorem extraAndDhDisjoint_n20_call4
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    (hSpqr : RealSpqrSemantics S0) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp' r S0 g) :
    ExtraLeavesDisjoint interp' r S0 (gClean g)
      (runTrace r (ss4Clean 64 64)) (vis4Clean 64 64)
      (m1Clean 64 ::
        (whisperTrials interp' r S0 (gClean g) (runTrace r (ss4Clean 64 64)) (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r (ss4Clean 64 64)) (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean g)
      (runTrace r (ss4Clean 64 64)) (vis4Clean 64 64)
      (m1Clean 64 ::
        (whisperTrials interp' r S0 (gClean g) (runTrace r (ss4Clean 64 64)) (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r (ss4Clean 64 64)) (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) n20DhKeys4 := by
  rw [runTrace_ss4Clean hp, honestSaltsOf_ss4Clean hp]
  exact extraAndDhDisjoint_clean4_c1 (dhKeys := n20DhKeys4) hc hReal hSpqr hp hsetup
    cert_extraN20.1 cert_extraN20.2 (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64)
    (fun ls hls => by
      rw [storedStates_tr4Clean_eq] at hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (storedSecrets_tr4Clean_eq 64 64)
    (availableStates_tr4Clean_mem 64 64)
    (skippedKeyStored_tr4Clean_only 64 64)
    (fun _ h => h)

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.NodesHelper
