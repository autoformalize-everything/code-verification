/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.NodesShiftReadyCommon
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Shared Seed-7003 Keygen Shift-Lift Helpers (`Nodes7003Common.lean`)

Factors the seed-7003 (`Dag7003Nodes` / `Clean2BobStart7003`) structural `ShiftTermReady`
certificates, TR state proxy-root certificates, `noPostPqSt_7003`, Event-2 `bobStart`
non-collision and read-collision combinators, `pKg1` alignment helpers, and `NoRand32_1`
memo-shape combinators shared by `DecryptCloneNotPersisted` and `SignalMsgCanonicalMac`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Binary.Nodes7003Common

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac
   kdfCk kdfRk lit litByte parseTrSignalMsg trHonestWireMsg trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Explains Ghost GhostAndSemMatchSetup
   OpaqueSymbolSemantics PreKeyRep ProtocolSetup Step TrialCtx VisEntry availableStates bobTrials
   concretizeAll concretizeConcat concretizeDh concretizeDhPk concretizeKdf concretizeKemEncap
   concretizeKemPk concretizeKemSS concretizeLit concretizeRandom concretizeSpqrChainKey
   concretizeSpqrInit concretizeSpqrSendKey concretizeSpqrSendMsg concretizeSpqrSendState
   concretizeSym concretizeTrWire concretizeTrunc gamma gamma' honestSaltsOf node opaqueNode
   plaintextTerms preKeyRepresentationsOn prefixTerms randTerm runTrace setupTrace spqrKeyNode
   storedRatchetKeys storedSecrets storedStates trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg ExplainsKeygen ExternContractsHoldKeygen KeygenBoot KeygenPublicMatches KeygenSetup
   KeygenSetupWF NextEventCollidesKeygen ReadCollisionKeygen RealPrimsMatchKg
   StepReadsCollisionOnKeygen activeBobBaseKeyKg keygenLrKyberSeed realOpaqueSem)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open BugInjection.Proofs.Binary.NodesCommon
  (checkEventsCompatAt_prefix_noClear storedRatchetKeys_of_noSkippedKeys)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_ready
   shiftTermReady_agree_dhPk shiftTermReady_computeMac shiftTermReady_concat
   shiftTermReady_createChain_dhPk shiftTermReady_dhPk shiftTermReady_kdfCk
   shiftTermReady_kemEncap shiftTermReady_kemPk_16 shiftTermReady_lit shiftTermReady_pqxdhKdf
   shiftTermReady_rand shiftTermReady_rand_32 shiftTermReady_serializedIk
   shiftTermReady_spqrChainKey shiftTermReady_spqrInit shiftTermReady_spqrRecvSt
   shiftTermReady_spqrSend shiftTermReady_sym shiftTermReady_trMsgKeys
   shiftTermReady_trStateProxyRoots_oneRecv shiftTermReady_trWire)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4 t4_length t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (parse_encMsg)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq dhsBPure encMsg1Pure encSig1Pure key0Pure o1Pure pqMsg1Pure
   stA0Pure stA1Pure stB1Pure stB1Pure_cks_eq stB1Pure_rk_eq stB1Pure_sid_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States
  (pqSecrets7003 symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (bobTrials_clean2_exists getMessageSentAt_le honestSaltsOf_ssClean2 lastSent_t5_t6Clean
   m1Clean_props p1Of parse_out1Of plaintextTerms_visClean2 runTrace_ssClean2 sendTerms_visClean2
   setupTrace_eq_t4 ssClean2 storedSecrets_append storedSecrets_t5 storedSecrets_t6Clean
   storedStates_t6Clean t5_sent_25_26 t6Clean visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003
  (m2Clean noSkippedKeys_t7Clean runTrace_ssClean3 ssClean3 storedStates_t7Clean t6Clean_length
   t7Clean)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem checkEventsCompat extraDelta patchInterpForKeygen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj (explainsKeygen_to_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (shiftGhost transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (shiftStep shiftTraceRel_setup)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep (StepsShiftOk sim_steps)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe (StepsNetSafe macLenOk_computeMac)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent explainsKeygen_of_shift preKeyRep_mem_of_shift
   stepsShiftOk_of_matchesEventsAt)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint noPostPqSt_of_storedSecrets_len shiftExtraLeavesKg shiftPqxdhSerNameBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (isExitZeroRunKg not_kyberMismatchOnKeygen_of_shift not_readCollisionKeygen_of_no_recv_steps
   not_readCollisionKeygen_of_recvSplits not_stepReadsCollision_bobStart_of_shift recvSplits
   shift_context_of_explains stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (not_nextEventCollidesKeygen_prekey_start)

/-! ## 1. Shared Seed-7003 `IsDhSk7003` & `ShiftTermReady` Bundle -/

@[expose] def IsDhSk7003 (b : Bytes) : Prop :=
  b = tRnd 0 32 ∨ b = tRnd 5 32 ∨ b = tRnd 10 32 ∨
  b = tRnd 22 32 ∨ b = tRnd 24 32 ∨ b = tRnd 38 32

structure Base7003TermsReady : Prop where
  ek : ShiftTermReady IsDhSk7003 o1Pure.ek
  ct : ShiftTermReady IsDhSk7003 o1Pure.ct
  rkInit : ShiftTermReady IsDhSk7003 o1Pure.keys.rk
  ckInit : ShiftTermReady IsDhSk7003 o1Pure.keys.ck
  pqrInit : ShiftTermReady IsDhSk7003 o1Pure.keys.pqr
  stA0MyIk : ShiftTermReady IsDhSk7003 stA0Pure.myIk
  stA0PeerIk : ShiftTermReady IsDhSk7003 stA0Pure.peerIk
  stA0Rk : ShiftTermReady IsDhSk7003 stA0Pure.rk
  stA0Dhs : ShiftTermReady IsDhSk7003 stA0Pure.dhs
  stA0Cks : ShiftTermReady IsDhSk7003 stA0Pure.cks
  stA0Sid : ShiftTermReady IsDhSk7003 stA0Pure.sid
  stA0Spqr : ShiftTermReady IsDhSk7003 stA0Pure.spqr
  spk : ShiftTermReady IsDhSk7003 (dhPk (tRnd 10 32))
  pk4 : ShiftTermReady IsDhSk7003 (dhPk (tRnd 24 32))
  pk5 : ShiftTermReady IsDhSk7003 (dhPk dhsBPure)
  key0 : ShiftTermReady IsDhSk7003 key0Pure
  pqMsg1 : ShiftTermReady IsDhSk7003 (pqMsg1Pure 64)
  stA1Cks : ShiftTermReady IsDhSk7003 (stA1Pure 64).cks
  stA1Spqr : ShiftTermReady IsDhSk7003 (stA1Pure 64).spqr
  wire1 : ShiftTermReady IsDhSk7003 (encSig1Pure 64).2.wire
  encMsg1 : ShiftTermReady IsDhSk7003 (encMsg1Pure 64)
  seedA0 : ShiftTermReady IsDhSk7003 (kdfCk stA0Pure.cks).2
  stB1MyIk : ShiftTermReady IsDhSk7003 (stB1Pure 64).myIk
  stB1PeerIk : ShiftTermReady IsDhSk7003 (stB1Pure 64).peerIk
  stB1Rk : ShiftTermReady IsDhSk7003 (stB1Pure 64).rk
  stB1Dhs : ShiftTermReady IsDhSk7003 (stB1Pure 64).dhs
  stB1Cks : ShiftTermReady IsDhSk7003 (stB1Pure 64).cks
  stB1Sid : ShiftTermReady IsDhSk7003 (stB1Pure 64).sid
  stB1Spqr : ShiftTermReady IsDhSk7003 (stB1Pure 64).spqr
  cB'Ck : ShiftTermReady IsDhSk7003 (cB'Pure 64).chainKey

theorem base7003TermsReady : Base7003TermsReady := by
  have hr := fun ts => shiftTermReady_rand_32 (P := IsDhSk7003) ts
  have hr32 : ShiftTermReady IsDhSk7003 (tRnd 32 64) := shiftTermReady_rand (.inr (by omega)) (by omega)
  have hT := fun ts => (transparent_randTerm ts 32).mpr (by decide)
  have hpk0 := shiftTermReady_dhPk (hr 0); have hpk1 := shiftTermReady_dhPk (hr 5)
  have hpk2 := shiftTermReady_dhPk (hr 10); have hek := shiftTermReady_dhPk (hr 22)
  have hpk4 := shiftTermReady_dhPk (hr 24); have hpk5 := shiftTermReady_dhPk (hr 38)
  have ⟨hct, hss⟩ := shiftTermReady_kemEncap (shiftTermReady_kemPk_16 (P := IsDhSk7003)) (hr 23)
  have hdh1 := shiftTermReady_agree_dhPk (hr 10) (hr 0) (hT 10) (hT 0) (by simp [IsDhSk7003, tRnd, randTerm]) (by simp [IsDhSk7003, tRnd, randTerm])
  have hdh2 := shiftTermReady_agree_dhPk (hr 5) (hr 22) (hT 5) (hT 22) (by simp [IsDhSk7003, tRnd, randTerm]) (by simp [IsDhSk7003, tRnd, randTerm])
  have hdh3 := shiftTermReady_agree_dhPk (hr 10) (hr 22) (hT 10) (hT 22) (by simp [IsDhSk7003, tRnd, randTerm]) (by simp [IsDhSk7003, tRnd, randTerm])
  have hikm : ShiftTermReady IsDhSk7003
      (pqxdhIkm (agree (dhPk (randTerm 10 32)) (randTerm 0 32))
        (agree (dhPk (randTerm 5 32)) (randTerm 22 32))
        (agree (dhPk (randTerm 10 32)) (randTerm 22 32)) none
        (kemEncap (kemPk (randTerm 16 64)) (randTerm 23 32)).2) :=
    shiftTermReady_concat (shiftTermReady_lit _)
      (shiftTermReady_concat hdh1 (shiftTermReady_concat hdh2 (shiftTermReady_concat hdh3 hss)))
  have ⟨hrkI, hckI, hpqrI⟩ := shiftTermReady_pqxdhKdf hikm
  have hmyIkA := shiftTermReady_serializedIk hpk0; have hpeerIkA := shiftTermReady_serializedIk hpk1
  have ⟨hstA0Rk, hstA0Cks⟩ :=
    shiftTermReady_createChain_dhPk hrkI (hr 10) (hr 24) (hT 10) (hT 24) (by simp [IsDhSk7003, tRnd, randTerm]) (by simp [IsDhSk7003, tRnd, randTerm])
  have hstA0Sid := shiftTermReady_concat hpk4 hrkI
  have hstA0Spqr : ShiftTermReady IsDhSk7003 stA0Pure.spqr := shiftTermReady_spqrInit hpqrI (shiftTermReady_lit _)
  have hkey0 : ShiftTermReady IsDhSk7003 key0Pure := shiftTermReady_spqrChainKey hpqrI (shiftTermReady_lit _) (shiftTermReady_lit _)
  have ⟨hstA1Spqr, _, hpqMsg1⟩ := shiftTermReady_spqrSend hstA0Spqr hr32
  have ⟨hstA1Cks, hseedA0⟩ := shiftTermReady_kdfCk hstA0Cks
  have ⟨ha0Ck, ha0Mk, ha0Iv⟩ := shiftTermReady_trMsgKeys hkey0 hseedA0
  have hwire1 : ShiftTermReady IsDhSk7003 (encSig1Pure 64).2.wire :=
    shiftTermReady_trWire hpk4 (shiftTermReady_sym ha0Ck ha0Iv (hr 31)) hpqMsg1
  have hencMsg1 : ShiftTermReady IsDhSk7003 (encMsg1Pure 64) :=
    shiftTermReady_concat hwire1 (shiftTermReady_computeMac ha0Mk hmyIkA hpeerIkA hwire1)
  have ⟨hstB1Rk_raw, hstB1Cks_raw⟩ :=
    shiftTermReady_createChain_dhPk hstA0Rk (hr 24) (hr 38) (hT 24) (hT 38) (by simp [IsDhSk7003, tRnd, randTerm]) (by simp [IsDhSk7003, tRnd, randTerm])
  exact {
    ek := hek, ct := hct, rkInit := hrkI, ckInit := hckI, pqrInit := hpqrI,
    stA0MyIk := hmyIkA, stA0PeerIk := hpeerIkA, stA0Rk := hstA0Rk, stA0Dhs := hr 24,
    stA0Cks := hstA0Cks, stA0Sid := hstA0Sid, stA0Spqr := hstA0Spqr,
    spk := hpk2, pk4 := hpk4, pk5 := hpk5, key0 := hkey0, pqMsg1 := hpqMsg1,
    stA1Cks := hstA1Cks, stA1Spqr := hstA1Spqr, wire1 := hwire1, encMsg1 := hencMsg1,
    seedA0 := hseedA0, stB1MyIk := hpeerIkA, stB1PeerIk := hmyIkA,
    stB1Rk := (stB1Pure_rk_eq 64).symm ▸ hstB1Rk_raw, stB1Dhs := hr 38,
    stB1Cks := (stB1Pure_cks_eq 64).symm ▸ hstB1Cks_raw, stB1Sid := (stB1Pure_sid_eq 64).symm ▸ hstA0Sid,
    stB1Spqr := shiftTermReady_spqrRecvSt (shiftTermReady_spqrInit hpqrI (shiftTermReady_lit _)) hpqMsg1,
    cB'Ck := (cB'Pure_chainKey_eq 64).symm ▸ hstA1Cks
  }

/-! ## 2. TR State Proxy-Root, `noPostPqSt_7003`, & `trialTerms` Readiness -/

private theorem proxyRoots_9_ready {P : Bytes → Prop} (me : DY.Participant) (st : TRState)
    (c : RecvChain) (hrecv : st.toDRState.recv = [c])
    (h1 : ShiftTermReady P st.myIk) (h2 : ShiftTermReady P st.peerIk)
    (h3 : ShiftTermReady P st.rk) (h4 : ShiftTermReady P st.dhs)
    (h5 : ShiftTermReady P st.cks) (h6 : ShiftTermReady P st.sid)
    (h7 : ShiftTermReady P st.spqr) (h8 : ShiftTermReady P c.ratchetKey)
    (h9 : ShiftTermReady P c.chainKey) :
    ∀ u ∈ trStateProxyRoots ⟨me, st⟩, ShiftTermReady P u :=
  shiftTermReady_trStateProxyRoots_oneRecv me st c hrecv fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem stA0_proxyRoots_ready :
    ∀ u ∈ trStateProxyRoots ⟨"alice", stA0Pure⟩, ShiftTermReady IsDhSk7003 u :=
  let tr := base7003TermsReady
  proxyRoots_9_ready "alice" stA0Pure _ rfl tr.stA0MyIk tr.stA0PeerIk tr.stA0Rk tr.stA0Dhs
    tr.stA0Cks tr.stA0Sid tr.stA0Spqr tr.spk tr.ckInit

theorem stA1_proxyRoots_ready :
    ∀ u ∈ trStateProxyRoots ⟨"alice", stA1Pure 64⟩, ShiftTermReady IsDhSk7003 u :=
  let tr := base7003TermsReady
  proxyRoots_9_ready "alice" (stA1Pure 64) _ rfl tr.stA0MyIk tr.stA0PeerIk tr.stA0Rk tr.stA0Dhs
    tr.stA1Cks tr.stA0Sid tr.stA1Spqr tr.spk tr.ckInit

theorem stB1_proxyRoots_ready :
    ∀ u ∈ trStateProxyRoots ⟨"bob", stB1Pure 64⟩, ShiftTermReady IsDhSk7003 u :=
  let tr := base7003TermsReady
  proxyRoots_9_ready "bob" (stB1Pure 64) (cB'Pure 64) rfl tr.stB1MyIk tr.stB1PeerIk tr.stB1Rk
    tr.stB1Dhs tr.stB1Cks tr.stB1Sid tr.stB1Spqr tr.pk4 tr.cB'Ck

private theorem trialTerms_mem_closed {Q : Bytes → Prop} {salts : List Bytes} {msg : TRSignalMsg}
    {ctx : TrialCtx}
    (hmk : ∀ {s sd}, Q s → Q sd →
      Q (trMsgKeys s sd).cipherKey ∧ Q (trMsgKeys s sd).macKey ∧ Q (trMsgKeys s sd).iv)
    (hmac : ∀ {mk p m w}, Q mk → Q p → Q m → Q w → Q (computeMac mk p m w))
    (hextra : ∀ e ∈ ctx.extra, Q e) (hseed : ∀ sd, ctx.seed? = some sd → Q sd)
    (hsalts : ∀ s ∈ salts, Q s) (hpIk : Q ctx.peerIk) (hmIk : Q ctx.myIk) (hwire : Q msg.wire)
    (hdec : ∀ k iv u, u ∈ (DY.SymEnc.symDec k iv msg.ciphertext).toList → Q u) :
    ∀ u ∈ trialTerms salts msg ctx, Q u := fun u hu => by
  unfold trialTerms at hu
  rcases List.mem_append.mp hu with he | hrest
  · exact hextra u he
  · rcases hsd : ctx.seed? with _ | sd <;> rw [hsd] at hrest
    · cases hrest
    · obtain ⟨s, hs, htu⟩ := List.mem_flatMap.mp hrest
      have h := hmk (hsalts s hs) (hseed sd hsd)
      simp only [List.cons_append, List.nil_append, List.mem_cons] at htu
      rcases htu with rfl | rfl | rfl | rfl | hd
      exacts [h.1, h.2.1, h.2.2, hmac h.2.1 hpIk hmIk hwire, hdec _ _ u hd]

theorem shiftTermReady_trialTerms {P : Bytes → Prop} {salts : List Bytes} {msg : TRSignalMsg}
    {ctx : TrialCtx}
    (hextra : ∀ e ∈ ctx.extra, ShiftTermReady P e)
    (hseed : ∀ sd, ctx.seed? = some sd → ShiftTermReady P sd)
    (hsalts : ∀ s ∈ salts, ShiftTermReady P s)
    (hpIk : ShiftTermReady P ctx.peerIk) (hmIk : ShiftTermReady P ctx.myIk)
    (hwire : ShiftTermReady P msg.wire)
    (hdec : ∀ k iv u, u ∈ (DY.SymEnc.symDec k iv msg.ciphertext).toList → ShiftTermReady P u) :
    ∀ u ∈ trialTerms salts msg ctx, ShiftTermReady P u :=
  trialTerms_mem_closed shiftTermReady_trMsgKeys shiftTermReady_computeMac
    hextra hseed hsalts hpIk hmIk hwire hdec

theorem storedSecrets_t4 : storedSecrets t4 = pqSecrets7003 := by
  have h45 : storedSecrets t5 = storedSecrets t4 := by
    unfold t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
    dsimp only; simp only [storedSecrets_append]; repeat erw [List.append_nil]
  exact h45.symm.trans storedSecrets_t5

theorem noPostPqSt_7003 {r0 : ProtocolSetup} {tr0 : ExecTrace}
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpref : setupTrace r0 ≤ tr0) (hsec : storedSecrets tr0 = pqSecrets7003) :
    ∀ i, baseLen false ≤ i → tr0.getLocalStateAt PQXDHState i = none := by
  have hlen4 : (setupTrace r0).length = baseLen false := by
    rw [setupTrace_eq_t4 ha hb hopk, t4_length]; rfl
  have hsec0 : storedSecrets (setupTrace r0) = pqSecrets7003 := by
    rw [setupTrace_eq_t4 ha hb hopk]; exact storedSecrets_t4
  intro i hi
  exact noPostPqSt_of_storedSecrets_len hpref (by rw [hsec, hsec0]) i (hlen4.symm ▸ hi)

theorem not_stepReadsCollision_ev2_7003
    {interp interp' : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {dirA dirB : DirectorySnapshot} {g0 : Ghost}
    {vis₁N : List VisEntry} {saltsN : List Bytes} {inp : HwBytes} {pKg : PreKeyFields}
    (hcompat : KeygenCompatLegacy ks w dirA dirB)
    (hwf2 : DY.Libsignal.Composed.Refinement.StepsWF (ssClean2 64)
      (setupTrace (compRecordsReal interp' w)))
    (hsh2 : StepsShiftOk (ssClean2 64) (setupTrace (compRecordsReal interp' w)))
    (hopk : w.withOpk = false)
    (hparse : parsePreKeyWire inp = some pKg)
    (hNoKyber : ¬ DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen
      interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) pKg
      (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.shiftPreKeyRep
        (baseLen w.withOpk) (extraDelta w.withOpk) (xClean 64))) :
    ¬ StepReadsCollisionOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks
        ((ssClean2 64).map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk))))
      vis₁N saltsN inp (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk) m2Clean) := by
  let r0 := compRecordsReal interp' w
  have ha0 : r0.alice = "alice" := rfl
  have hb0 : r0.bob = "bob" := rfl
  have hopk0 : r0.withOpk = false := hopk
  have hsetupRel := shiftTraceRel_setup ks r0 hcompat.1 hcompat.2.1
    (by simp [r0, compRecordsReal]) hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1
  have hr2 := (sim_steps (ssClean2 64) hsetupRel hwf2 hsh2).2
  have hle56 : t5 ≤ t6Clean 64 := (m1Clean_props 64).2.2.2.2.1
  have hek25 : (runTrace r0 (ssClean2 64)).getMessageSentAt 25 = some (xClean 64).ek := by
    rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact getMessageSentAt_le hle56 t5_sent_25_26.1
  have hct26 : (runTrace r0 (ssClean2 64)).getMessageSentAt 26 = some (xClean 64).ct := by
    rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact getMessageSentAt_le hle56 t5_sent_25_26.2
  have hmsg37 : (runTrace r0 (ssClean2 64)).getMessageSentAt 37 = some (xClean 64).msg := by
    rw [runTrace_ssClean2 ha0 hb0 hopk0]
    have hls := lastSent_t5_t6Clean 64
    unfold DY.Libsignal.Composed.Refinement.lastSent at hls
    rw [t6Clean_length, Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003.if_pos'
      (by rw [t5_length]; omega)] at hls
    exact hls
  exact not_stepReadsCollision_bobStart_of_shift hr2 hparse hek25 hct26 hmsg37 hNoKyber

/-! ## 3. Shared Event-List, `pKg1`, Call-2 `bobStart`, & Read-Collision Combinators -/

@[expose] def evKgAt (tr : List CliEventKg) (i : Nat) : RunEvent :=
  match tr[i]? with
  | some (.run ev) => ev
  | _ => { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

theorem not_infix_of_mem_not_contains {b : BitVec 8} {pt coins : HwBytes}
    (hmem : b ∈ pt) (hnc : !(coins.contains b) = true) : ¬ (pt <:+: coins) := by
  rintro ⟨s, t, rfl⟩
  have hc : (s ++ pt ++ t).contains b = true :=
    List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_append_right _ hmem))
  rw [hc] at hnc; cases hnc

theorem checkEventsCompat_prefix_noClear
    {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {xs ys : List CliEventKg} {xs0 ys0 : List CliEvent}
    (hnc : ∀ e ∈ xs, ∀ p, e ≠ .clear p) (hlen : xs.length = xs0.length)
    (h : checkEventsCompat ks w (xs ++ ys) (xs0 ++ ys0) = true) :
    checkEventsCompat ks w xs xs0 = true :=
  checkEventsCompatAt_prefix_noClear ks w xs ys xs0 ys0 none none hnc hlen h

@[expose] def pKg1AlignBool (pKg : PreKeyFields) (isM2 : Bool) : Bool :=
  (pKg.baseKey == (p1Of isM2).baseKey) &&
  (pKg.kyberCiphertext == (p1Of isM2).kyberCiphertext) &&
  (pKg.message == (p1Of isM2).message) &&
  (pKg.version == (p1Of isM2).version) &&
  (pKg.identityKey == (p1Of isM2).identityKey) &&
  (pKg.inner == (p1Of isM2).inner) &&
  (pKg.signedPreKeyId == 1#32) &&
  (pKg.kyberPreKeyId == some 1#32) &&
  (pKg.preKeyId == none) &&
  ((p1Of isM2).preKeyId == none)

structure PKg1Aligned (pKg : PreKeyFields) (isM2 : Bool) : Prop where
  bk : pKg.baseKey = (p1Of isM2).baseKey
  ct : pKg.kyberCiphertext = (p1Of isM2).kyberCiphertext
  msg : pKg.message = (p1Of isM2).message
  ver : pKg.version = (p1Of isM2).version
  ik : pKg.identityKey = (p1Of isM2).identityKey
  inn : pKg.inner = (p1Of isM2).inner
  spk : pKg.signedPreKeyId = 1#32
  kpk : pKg.kyberPreKeyId = some 1#32
  opkKg : pKg.preKeyId = none
  opk0 : (p1Of isM2).preKeyId = none

theorem pKg1Aligned_of_bool {pKg : PreKeyFields} {isM2 : Bool}
    (h : pKg1AlignBool pKg isM2 = true) : PKg1Aligned pKg isM2 := by
  unfold pKg1AlignBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

noncomputable abbrev interp7003 (interp : ExternInterpretation) (w : PQXDHSpqrSetup) (ks : KeygenSetup) :
    ExternInterpretation :=
  patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)

noncomputable abbrev r0_7003 (interp : ExternInterpretation) (w : PQXDHSpqrSetup) (ks : KeygenSetup) :
    ProtocolSetup :=
  compRecordsReal (interp7003 interp w ks) w

theorem call2_not_nextEventCollides_7003
    {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {w : PQXDHSpqrSetup}
    {evs2Kg : List CliEventKg} {evs2Legacy : List CliEvent} {ev2 : RunEvent}
    {body2 : HwBytes} {pKg1 : PreKeyFields} {isM2 : Bool} {g0 : Ghost}
    {gAdv : Ghost} {ssAdv : List Step} {visAdv : List VisEntry}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hKwf : KeygenSetupWF ks) (hopk : w.withOpk = false)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hEvCompat : checkEventsCompat ks w evs2Kg evs2Legacy = true)
    (hBobBk2 : checkBobBaseKeyConsistent ks evs2Kg = true)
    (hcmd : ∃ peer, ev2.cmd = .recv peer) (hev2_in : ev2.input = wirePrekeyTag :: body2)
    (hparseKg : parsePreKeyWire (wirePrekeyTag :: body2) = some pKg1)
    (hact2 : activeBobBaseKeyKg ks evs2Kg = none) (hAlign : PKg1Aligned pKg1 isM2)
    (hexAdv : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) gAdv ssAdv visAdv evs2Kg)
    (hexClean2 : Explains (interp7003 interp w ks) (r0_7003 interp w ks)
      (bridgeSem interp ks) g0 (ssClean2 64) (visClean2 64) evs2Legacy)
    (hRep0 : xClean 64 ∈ preKeyRepresentationsOn (interp7003 interp w ks) (r0_7003 interp w ks)
      (bridgeSem interp ks) g0 (t6Clean 64)
      (Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.out1Of isM2))
    (hOwn : ∀ own, bobTrials (r0_7003 interp w ks) (t6Clean 64) (p1Of isM2) (xClean 64) (encSig1Pure 64).2 =
      [{ peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
         extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr, stA0Pure.cks, (stA1Pure 64).cks],
         ownSalts := own, seed? := some (kdfCk stA0Pure.cks).2 }] →
      ∀ s ∈ own, s = key0Pure)
    (hM3_eq : ∀ b, IsDhSk7003 b →
      ∀ y ∈ ((prefixTerms (r0_7003 interp w ks) (t6Clean 64) (visClean2 64)).flatMap
              (fun t => (gamma' (interp7003 interp w ks) (bridgeSem interp ks) g0 t).memo)) ++
            (([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
              (bobTrials (r0_7003 interp w ks) (t6Clean 64) (p1Of isM2) (xClean 64) (encSig1Pure 64).2).flatMap
                (trialTerms [zeroKey, key0Pure] (encSig1Pure 64).2)).flatMap
              (fun t => (gamma' (interp7003 interp w ks) (bridgeSem interp ks) g0 t).memo)),
        y.2.2 = gamma (interp7003 interp w ks) (bridgeSem interp ks) g0 (dhPk b) → y.2.1 = dhPk b)
    (hM3_ex : ∀ b, IsDhSk7003 b → ∀ e ∈ shiftExtraLeavesKg ks w.withOpk,
      e.2.2 ≠ gamma (interp7003 interp w ks) (bridgeSem interp ks) g0 (dhPk b))
    (hM3_nb : ∀ b, IsDhSk7003 b →
      let bs := gamma (interp7003 interp w ks) (bridgeSem interp ks) g0 (dhPk b)
      (∀ e ∈ shiftExtraLeavesKg ks w.withOpk, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates (r0_7003 interp w ks) (t6Clean 64),
        ¬ List.IsSuffix
          (gamma (interp7003 interp w ks) (bridgeSem interp ks) g0 (stateAnchorPair ls).1 ++
           gamma (interp7003 interp w ks) (bridgeSem interp ks) g0 (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧ (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb))
    (hM3_inj : ∀ b₁ b₂, IsDhSk7003 b₁ → IsDhSk7003 b₂ →
      gamma (interp7003 interp w ks) (bridgeSem interp ks) g0 (dhPk b₁) =
      gamma (interp7003 interp w ks) (bridgeSem interp ks) g0 (dhPk b₂) → b₁ = b₂)
    (hNoBob0 : ¬ BobSessionStartCollidesOrImplicitRejectsOn (interp7003 interp w ks)
      (r0_7003 interp w ks) (bridgeSem interp ks) g0 (t6Clean 64) (visClean2 64)
      [zeroKey, key0Pure] (p1Of isM2) (xClean 64))
    (hEx2 : ExtraLeavesDisjoint (interp7003 interp w ks) (r0_7003 interp w ks)
      (bridgeSem interp ks) g0 (t6Clean 64) (visClean2 64)
      ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        (bobTrials (r0_7003 interp w ks) (t6Clean 64) (p1Of isM2) (xClean 64) (encSig1Pure 64).2).flatMap
          (trialTerms [zeroKey, key0Pure] (encSig1Pure 64).2))
      (shiftExtraLeavesKg ks w.withOpk)) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
        (realOpaqueSem interp) gAdv ssAdv visAdv evs2Kg ev2 := by
  let interp' := interp7003 interp w ks; let r0 := r0_7003 interp w ks
  have ha0 : r0.alice = "alice" := rfl; have hb0 : r0.bob = "bob" := rfl; have hopk0 : r0.withOpk = false := hopk
  have tr := base7003TermsReady
  have hzeroR := shiftTermReady_lit (P := IsDhSk7003) (ByteArray.mk (Array.replicate 32 0))
  have hpt31R := shiftTermReady_rand_32 (P := IsDhSk7003) 31
  have hNet2 : StepsNetSafe (ssClean2 64) := fun s hs _ hm => by
    simp only [ssClean2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> cases hm
  have hexKg2 := explainsKeygen_of_shift hc hreal hKwf hexAdv.1 hcompat hEvCompat hBobBk2 hNet2 hexClean2
  obtain ⟨hr2, _, hsalts2, hsalts2_ok, hpref0_2, hprefN_2⟩ :=
    shift_context_of_explains hcompat (stepsClean_of_bool (by decide)) hNet2 hexClean2
  have hNoRead2 := not_readCollisionKeygen_of_no_recv_steps
    (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair)
    (ks := ks) (S := realOpaqueSem interp)
    (g := shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
    (L₀ := baseLen w.withOpk) (Δ := extraDelta w.withOpk) (ss0 := ssClean2 64) (evsKg := evs2Kg)
    (fun s hs => by simp only [ssClean2, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> rfl)
  have hparse1 : parseTrSignalMsg (xClean 64).msg = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
  have hrun2 := runTrace_ssClean2 ha0 hb0 hopk0 64
  have hsalts_eq := honestSaltsOf_ssClean2 ha0 hb0 hopk0 64
  have hRep2 := preKeyRep_mem_of_shift hc hcompat hexClean2.1 hr2
    tr.ek.1.2.2.1 tr.ct.1.2.2.1 tr.encMsg1.1.2.2.1
    (fun _ hm => by rw [hparse1] at hm; injection hm with hm; subst hm; exact macLenOk_computeMac ..)
    (fun p0 hp0 _ => by
      erw [parse_out1Of isM2] at hp0; injection hp0 with hp0; subst hp0
      exact ⟨pKg1, hparseKg, hAlign.bk, hAlign.ct, hAlign.msg, hAlign.ver, hAlign.ik, hAlign.inn,
        hAlign.spk, hAlign.kpk, Or.inl ⟨hAlign.opkKg, hAlign.opk0⟩⟩)
    (by rw [hrun2]; exact hRep0)
  have hNoPost2 : ∀ i, baseLen w.withOpk ≤ i →
      (runTrace r0 (ssClean2 64)).getLocalStateAt PQXDHState i = none := by
    rw [hopk]; exact noPostPqSt_7003 ha0 hb0 hopk0 hpref0_2 (by rw [hrun2]; exact storedSecrets_t6Clean 64)
  have hNoBob2 := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_ready
    (pKg := pKg1) (p0 := p1Of isM2) (x0 := xClean 64) (msg0 := (encSig1Pure 64).2) (P := IsDhSk7003)
    hc hreal hexAdv.1 hcompat hexClean2.1 hpref0_2 hprefN_2 hr2 hNoPost2
    hAlign.kpk (Or.inl ⟨hAlign.opkKg, hAlign.opk0⟩) (congrArg (List.take 33) hAlign.bk)
    hAlign.ct hAlign.inn hsalts2_ok tr.ct.1.1 tr.ct.1.2.2.1 tr.encMsg1.1.1 tr.encMsg1.1.2.2.1
    hparse1 (macLenOk_computeMac ..)
    (by
      rw [hrun2]; obtain ⟨own, htrials⟩ := bobTrials_clean2_exists ha0 hb0 hopk0 (t6Clean 64) isM2 64
      have hown := hOwn own htrials; rw [htrials]; intro ctx hctx; rcases List.mem_singleton.mp hctx with rfl
      exact ⟨tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1, tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1,
        fun s hs => by rw [hown s hs]; exact ⟨tr.key0.1.1, tr.key0.1.2.2.1⟩,
        fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedA0.1.1, tr.seedA0.1.2.2.1⟩⟩)
    (by
      rw [hrun2, hsalts_eq]; obtain ⟨own, htrials⟩ := bobTrials_clean2_exists ha0 hb0 hopk0 (t6Clean 64) isM2 64
      rw [htrials]; intro u hu
      rcases List.mem_append.mp hu with hx | ht
      · simp only [xClean, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl; exacts [tr.ek, tr.ct, tr.encMsg1]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ht
        refine shiftTermReady_trialTerms ?_ ?_ ?_ tr.stA0MyIk tr.stA0PeerIk tr.wire1
          (fun _ _ _ h => (symDec_symEnc_mem_eq h).symm ▸ hpt31R) u ht
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl; exacts [tr.rkInit, tr.ckInit, tr.pqrInit, tr.stA0Cks, tr.stA1Cks]
        · intro sd hsd; cases hsd; exact tr.seedA0
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl; exacts [hzeroR, tr.key0])
    (by rw [sendTerms_visClean2 64]; intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl; exacts [tr.ek, tr.ct, tr.encMsg1])
    (by rw [hrun2, storedStates_t6Clean ha0 hb0 hopk0]; intro ls hls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl; exacts [stA0_proxyRoots_ready, stA1_proxyRoots_ready])
    (by rw [plaintextTerms_visClean2 64]; intro u hu; rcases List.mem_singleton.mp hu with rfl; exact hpt31R)
    (by rw [hrun2, hsalts_eq]; exact hM3_eq) hM3_ex (by rw [hrun2]; exact hM3_nb) hM3_inj
    (by rw [hrun2, hsalts_eq]; exact hNoBob0) (by rw [hrun2, hsalts_eq]; exact hEx2)
  rw [← hsalts2] at hNoBob2; obtain ⟨peer, hcmd'⟩ := hcmd
  exact not_nextEventCollidesKeygen_prekey_start hcmd' hev2_in (by decide) hparseKg
    (by rintro ⟨h1, _⟩; rw [hact2] at h1; cases h1) hexKg2 hNoRead2 hRep2 hNoBob2

theorem not_readCollisionKeygen_ev2_split_7003
    {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {w : PQXDHSpqrSetup}
    {g0 : Ghost} {ss0 ssTail : List Step}
    {evsKg : List CliEventKg} {evsLegacy : List CliEvent} {vis0 : List VisEntry}
    {ev2 : RunEvent} {pKg1 : PreKeyFields} {isM2 : Bool}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB) (hopk : w.withOpk = false)
    (hexClean : Explains (interp7003 interp w ks) (r0_7003 interp w ks)
      (bridgeSem interp ks) g0 ss0 vis0 evsLegacy)
    (hsplits : recvSplits ss0 = [(ssClean2 64, m2Clean, ssTail)])
    (hpref_steps : ∃ rest, ss0 = ssClean2 64 ++ rest)
    (hevs_ez : evsKg.all isExitZeroRunKg = true) (hevs_at2 : evsKg[2]? = some (.run ev2))
    (hparse : parsePreKeyWire ev2.input = some pKg1) (hkpk : pKg1.kyberPreKeyId = some 1#32)
    (hct : pKg1.kyberCiphertext = (p1Of isM2).kyberCiphertext)
    (hNoKyber0 : ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn
      (interp7003 interp w ks) (r0_7003 interp w ks)
      (bridgeSem interp ks) g0 (p1Of isM2) (xClean 64)) :
    ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
        (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk))) evsKg := by
  have tr := base7003TermsReady
  refine not_readCollisionKeygen_of_recvSplits fun p hmem evs₁ ev evs₂ _ _ hevs _ _ hcnt _ => ?_
  rw [hsplits, List.mem_singleton] at hmem; subst hmem
  have hlen1 : evs₁.length = 2 := by
    dsimp only at hcnt
    rw [List.filter_eq_self.mpr fun e he => List.all_eq_true.mp hevs_ez e (hevs ▸ List.mem_append_left _ he)] at hcnt
    exact hcnt.symm
  have hev_eq : ev = ev2 := by
    have hget := congrArg (fun l => l[2]?) hevs
    rw [hevs_at2, List.getElem?_append_right (Nat.le_of_eq hlen1), hlen1, Nat.sub_self,
      List.getElem?_cons_zero] at hget
    injection hget with hrun; exact (DY.Libsignal.Composed.Refinement.Keygen.CliEventKg.run.inj hrun).symm
  subst hev_eq; obtain ⟨rest, hss_eq⟩ := hpref_steps
  have hwf := hexClean.2.2.1.2.2.1; have hsh := stepsShiftOk_of_matchesEventsAt hexClean.2.2.2
  rw [hss_eq] at hwf hsh
  exact not_stepReadsCollision_ev2_7003 (interp' := interp7003 interp w ks) hcompat
    ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, trivial⟩
    ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, trivial⟩ hopk hparse
    (not_kyberMismatchOnKeygen_of_shift (pKg := pKg1) (p0 := p1Of isM2) (x0 := xClean 64)
      hc hreal hPub hcompat hexClean.1 hkpk hct tr.ct.1.1 tr.ct.1.2.2.1 hNoKyber0)

theorem storedRatchetKeys_t7_mem {r0 : ProtocolSetup} {msg : TRSignalMsg} {rk : Bytes}
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hrk : rk ∈ storedRatchetKeys r0 (t7Clean 64) msg) :
    rk = dhPk (tRnd 10 32) ∨ rk = dhPk (tRnd 24 32) := by
  rw [storedRatchetKeys_of_noSkippedKeys (tr := t7Clean 64) (noSkippedKeys_t7Clean 64)] at hrk
  have hav : availableStates r0 (t7Clean 64) = [stA0Pure, stA1Pure 64, stB1Pure 64] := by
    unfold availableStates; rw [storedStates_t7Clean ha hb hopk]; rfl
  rw [hav] at hrk
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil, List.map, stA0Pure, stA1Pure, stB1Pure, cB'Pure,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ratchetState,
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.cBPure,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt, o1Pure,
    List.mem_cons, List.not_mem_nil, or_false] at hrk
  rcases hrk with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## 4. Direct `NoRand32_1` Predicate & Combinators -/

/-- Memo invariant excluding `randTerm 32 1` (`dagShape 57`) from `(gamma' interp S g t).memo`. -/
@[expose] def NoRand32_1 (t : Bytes) : Prop :=
  ∀ interp S g, ∀ y ∈ (gamma' interp S g t).memo, y.2.1 ≠ randTerm 32 1

private theorem pack_ne_randTerm {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F Bytes) (hnone : (DY.BytesView.pack x).view? DY.Random.Random = none)
    {ts sz : Nat} : DY.BytesView.pack x ≠ randTerm ts sz := by
  intro heq
  have hv := congrArg (fun b : Bytes => b.view? DY.Random.Random) heq
  rw [hnone] at hv; dsimp only [randTerm] at hv; rw [DY.BytesView.view_pack] at hv; cases hv

private theorem noRand32_1_node {v : HwBytes} {self sh : Bytes}
    {ch : List DY.Libsignal.Composed.Refinement.ConcretizedTerm}
    {y : Bytes × Bytes × HwBytes}
    (hsh : sh ≠ randTerm 32 1)
    (hch : ∀ c ∈ ch, ∀ z ∈ c.memo, z.2.1 ≠ randTerm 32 1)
    (hy : y ∈ (node v self sh ch).memo) : y.2.1 ≠ randTerm 32 1 := by
  simp only [node, List.mem_cons, List.mem_flatMap] at hy
  rcases hy with rfl | ⟨c, hc, hzc⟩
  · exact hsh
  · exact hch c hc y hzc

private theorem noRand32_1_opaque {v : HwBytes}
    {ch : List DY.Libsignal.Composed.Refinement.ConcretizedTerm}
    {y : Bytes × Bytes × HwBytes}
    (hch : ∀ c ∈ ch, ∀ z ∈ c.memo, z.2.1 ≠ randTerm 32 1)
    (hy : y ∈ (opaqueNode v ch).memo) : y.2.1 ≠ randTerm 32 1 := by
  simp only [opaqueNode, List.mem_flatMap] at hy
  obtain ⟨c, hc, hzc⟩ := hy; exact hch c hc y hzc

private theorem mem_ch1 {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ c ∈ [a], P c := fun _ hc => (List.mem_singleton.mp hc) ▸ ha

private theorem mem_ch2 {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ c ∈ [a, b], P c := fun _ hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl; exacts [ha, hb]

private theorem mem_ch3 {α : Type} {P : α → Prop} {a b c : α}
    (ha : P a) (hb : P b) (hc : P c) : ∀ x ∈ [a, b, c], P x := fun _ hx => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl; exacts [ha, hb, hc]

private theorem pack_ne_rand32 {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F Bytes) (hnone : (DY.BytesView.pack x).view? DY.Random.Random = none) :
    DY.BytesView.pack x ≠ randTerm 32 1 := pack_ne_randTerm x hnone

private theorem noRand32_1_node_pack {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    {x : F Bytes} {v : HwBytes} {self : Bytes} {ch : List DY.Libsignal.Composed.Refinement.ConcretizedTerm}
    {y : Bytes × Bytes × HwBytes}
    (hnone : (DY.BytesView.pack x).view? DY.Random.Random = none)
    (hch : ∀ c ∈ ch, ∀ z ∈ c.memo, z.2.1 ≠ randTerm 32 1)
    (hy : y ∈ (node v self (DY.BytesView.pack x) ch).memo) : y.2.1 ≠ randTerm 32 1 :=
  noRand32_1_node (pack_ne_rand32 x hnone) hch hy

theorem noRand32_1_rand {ts sz : Nat} (h : sz ≠ 1) : NoRand32_1 (randTerm ts sz) := fun i S g y hy => by
  change y ∈ (gamma' i S g ({ timestamp := ts, size := sz } : DY.Random.Random Bytes).pack).memo at hy
  unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)] at hy
  dsimp only [concretizeRandom] at hy
  by_cases hz : sz = 0
  · simp only [hz, ↓reduceIte] at hy; cases hy
  · simp only [hz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hy
    subst hy; intro heq
    have hv := congrArg (fun b : Bytes => b.view? DY.Random.Random) heq
    dsimp only [randTerm] at hv; rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
    injection hv with hv'; exact h (congrArg DY.Random.Random.size hv')

theorem noRand32_1_lit (ba : ByteArray) : NoRand32_1 (DY.Literal.literalToBytes ba) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq concretizeLit (concretizeAll i S g)] at hy
  exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _) (by simp) hy

theorem noRand32_1_concat {a b : Bytes} (ha : NoRand32_1 a) (hb : NoRand32_1 b) :
    NoRand32_1 (DY.Concat.concat a b) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g)] at hy
  exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _) (mem_ch2 (ha i S g) (hb i S g)) hy

theorem noRand32_1_dhPk {s : Bytes} (hs : NoRand32_1 s) : NoRand32_1 (dhPk s) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)] at hy
  exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _) (mem_ch1 (hs i S g)) hy

private theorem noRand32_1_dh_pack {p s : Bytes} (hp : NoRand32_1 p) (hs : NoRand32_1 s) :
    NoRand32_1 (({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF Bytes).pack) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)] at hy
  exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _) (mem_ch2 (hp i S g) (hs i S g)) hy

theorem noRand32_1_agree_dhPk {a b : Bytes} (ha : NoRand32_1 a) (hb : NoRand32_1 b) :
    NoRand32_1 (agree (dhPk a) b) := by
  have hnorm : DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
    dsimp only [DY.X25519.normalizeX25519Key, dhPk, DY.DiffieHellman.CanDH.dhPk]
    rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF ({ sk := a } : DY.DiffieHellman.DhPk.SubF Bytes)]
  unfold agree; rw [hnorm]
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
  rw [DY.BytesView.view_pack]; dsimp only; split
  · exact noRand32_1_dh_pack (noRand32_1_dhPk ha) hb
  · exact noRand32_1_dh_pack (noRand32_1_dhPk hb) ha

theorem noRand32_1_kdf {a b : Bytes} (ha : NoRand32_1 a) (hb : NoRand32_1 b) :
    NoRand32_1 (DY.KdfExtract.kdfExtract a b) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g)] at hy
  exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _) (mem_ch2 (ha i S g) (hb i S g)) hy

theorem noRand32_1_sym {k iv m : Bytes} (hk : NoRand32_1 k) (hiv : NoRand32_1 iv)
    (hm : NoRand32_1 m) : NoRand32_1 (DY.SymEnc.symEnc k iv m) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeSym i) (concretizeAll i S g)] at hy
  exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    (mem_ch3 (hk i S g) (hiv i S g) (hm i S g)) hy

theorem noRand32_1_trunc {a : Bytes} (ha : NoRand32_1 a) : NoRand32_1 (DY.Trunc.trunc8 a) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g)] at hy
  exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _) (mem_ch1 (ha i S g)) hy

theorem noRand32_1_kemPk {s : Bytes} (hs : NoRand32_1 s) : NoRand32_1 (kemPk s) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll i S g)] at hy
  exact noRand32_1_opaque (mem_ch1 (hs i S g)) hy

theorem noRand32_1_kemEncap {pk e : Bytes} (hpk : NoRand32_1 pk) (he : NoRand32_1 e) :
    NoRand32_1 (kemEncap pk e).1 ∧ NoRand32_1 (kemEncap pk e).2 :=
  ⟨fun i S g y hy => by
     unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g)] at hy
     dsimp only [concretizeKemEncap] at hy; split at hy
     · exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _) (mem_ch2 (hpk i S g) (he i S g)) hy
     · exact noRand32_1_opaque (mem_ch2 (hpk i S g) (he i S g)) hy,
   fun i S g y hy => by
     unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g)] at hy
     dsimp only [concretizeKemSS] at hy; split at hy
     · exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _) (mem_ch2 (hpk i S g) (he i S g)) hy
     · exact noRand32_1_opaque (mem_ch2 (hpk i S g) (he i S g)) hy⟩

theorem noRand32_1_spqrInit {a p : Bytes} (ha : NoRand32_1 a) (hp : NoRand32_1 p) :
    NoRand32_1 (spqrInit a p) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll i S g)] at hy
  exact noRand32_1_opaque (mem_ch2 (ha i S g) (hp i S g)) hy

theorem noRand32_1_spqrChainKey {a p idx : Bytes} (ha : NoRand32_1 a) (hp : NoRand32_1 p)
    (hi : NoRand32_1 idx) : NoRand32_1 (DY.Spqr.spqrChainKey a p idx) := fun i S g y hy => by
  unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll i S g)] at hy
  exact noRand32_1_opaque (mem_ch3 (ha i S g) (hp i S g) (hi i S g)) hy

theorem noRand32_1_spqrSend {st c : Bytes} (hst : NoRand32_1 st) (hc : NoRand32_1 c) :
    NoRand32_1 (spqrSend st c).1 ∧ NoRand32_1 (spqrSend st c).2.2 :=
  ⟨fun i S g y hy => by
     unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll i S g)] at hy
     exact noRand32_1_opaque (mem_ch2 (hst i S g) (hc i S g)) hy,
   fun i S g y hy => by
     unfold gamma' at hy; erw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll i S g)] at hy
     exact noRand32_1_opaque (mem_ch2 (hst i S g) (hc i S g)) hy⟩

theorem noRand32_1_trWire {v : UInt8} {n p : UInt32} {rk ct pq : Bytes}
    {var : DY.TrWire.EncodingVariation}
    (hrk : NoRand32_1 rk) (hct : NoRand32_1 ct) (hpq : NoRand32_1 pq) :
    NoRand32_1 (DY.TrWire.trWireMsg v rk n p ct pq var) := fun i S g y hy => by
  rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_trWireMsg] at hy
  exact noRand32_1_node_pack (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    (mem_ch3 (hrk i S g) (hct i S g) (hpq i S g)) hy

theorem noRand32_1_kdfCk {ck : Bytes} (h : NoRand32_1 ck) :
    NoRand32_1 (kdfCk ck).1 ∧ NoRand32_1 (kdfCk ck).2 :=
  ⟨noRand32_1_kdf h (noRand32_1_lit _), noRand32_1_kdf h (noRand32_1_lit _)⟩

theorem noRand32_1_hkdf123 {prk info : Bytes} (hp : NoRand32_1 prk) (hi : NoRand32_1 info) :
    NoRand32_1 (hkdfBlock1 prk info) ∧ NoRand32_1 (hkdfBlock2 prk info) ∧
    NoRand32_1 (hkdfBlock3 prk info) :=
  let hb1 := noRand32_1_kdf hp (noRand32_1_concat hi (noRand32_1_lit _))
  let hb2 := noRand32_1_kdf hp (noRand32_1_concat hb1 (noRand32_1_concat hi (noRand32_1_lit _)))
  ⟨hb1, hb2, noRand32_1_kdf hp (noRand32_1_concat hb2 (noRand32_1_concat hi (noRand32_1_lit _)))⟩

theorem noRand32_1_createChain_dhPk {rk a b : Bytes}
    (hrk : NoRand32_1 rk) (ha : NoRand32_1 a) (hb : NoRand32_1 b) :
    NoRand32_1 (createChain rk (dhPk a) b).1 ∧ NoRand32_1 (createChain rk (dhPk a) b).2 :=
  let h := noRand32_1_hkdf123 (noRand32_1_kdf hrk (noRand32_1_agree_dhPk ha hb))
    (noRand32_1_lit "WhisperRatchet".toUTF8)
  ⟨h.1, h.2.1⟩

theorem noRand32_1_trMsgKeys {s m : Bytes} (hs : NoRand32_1 s) (hm : NoRand32_1 m) :
    NoRand32_1 (trMsgKeys s m).cipherKey ∧ NoRand32_1 (trMsgKeys s m).macKey ∧
    NoRand32_1 (trMsgKeys s m).iv :=
  noRand32_1_hkdf123 (noRand32_1_kdf hs hm) (noRand32_1_lit "WhisperMessageKeys".toUTF8)

theorem noRand32_1_computeMac {mk ikS ikR w : Bytes}
    (hmk : NoRand32_1 mk) (hS : NoRand32_1 ikS) (hR : NoRand32_1 ikR) (hw : NoRand32_1 w) :
    NoRand32_1 (computeMac mk ikS ikR w) :=
  noRand32_1_trunc (noRand32_1_kdf hmk (noRand32_1_concat hS (noRand32_1_concat hR hw)))

theorem noRand32_1_pqxdhKdf {ikm : Bytes} (h : NoRand32_1 ikm) :
    NoRand32_1 (pqxdhKdf ikm).rk ∧ NoRand32_1 (pqxdhKdf ikm).ck ∧ NoRand32_1 (pqxdhKdf ikm).pqr :=
  noRand32_1_hkdf123 (noRand32_1_kdf (noRand32_1_lit _) h) (noRand32_1_lit _)

theorem noRand32_1_trialTerms {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ e ∈ ctx.extra, NoRand32_1 e) (hseed : ∀ sd, ctx.seed? = some sd → NoRand32_1 sd)
    (hsalts : ∀ s ∈ salts, NoRand32_1 s) (hpIk : NoRand32_1 ctx.peerIk)
    (hmIk : NoRand32_1 ctx.myIk) (hwire : NoRand32_1 msg.wire)
    (hdec : ∀ k iv u, u ∈ (DY.SymEnc.symDec k iv msg.ciphertext).toList → NoRand32_1 u) :
    ∀ u ∈ trialTerms salts msg ctx, NoRand32_1 u :=
  trialTerms_mem_closed noRand32_1_trMsgKeys noRand32_1_computeMac
    hextra hseed hsalts hpIk hmIk hwire hdec

end BugInjection.Proofs.Binary.Nodes7003Common
