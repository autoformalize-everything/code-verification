/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesCerts
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrReal
import BugInjection.Proofs.Binary.NodesDagShiftKit
import BugInjection.Proofs.Binary.NodesShiftReadyCommon
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma

/-!
# Structural `ShiftOkEv`, `TrialCtxOk`, `hNoPost`, and Anchor Suffixes for `EvictedChainSkippedKey`

Discharges all `NoDhFlip`-free structural shift preconditions uniformly across the 24-call clean
prefix (`ssClean`) for Call 3 (`bobStart`) and every `k ∈ whisperOrReplayIndices` using
`NodesShiftReadyCommon`, `NodesDagShiftKit`, and `RecvMemoRealCheck`:
1. `noPostPqSt_ssClean_3` and `noPostPqSt_ssClean_whisper`;
2. `ShiftOkEv` closed over `allStates24`, `allSalts13`, `cleanSendMsg`, `visClean`,
   `bobTrials`, and `whisperTrials`;
3. `TrialCtxOk` for Call 3 (`bobTrials`) and every `k ∈ whisperOrReplayIndices` (`whisperTrials`);
4. `allStates24_anchor_ends0100` (`[0x01, 0x00] <:+ gamma ... (stateAnchorPair ls).2`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesShiftOk

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemEncap kemPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState agree discontinuity pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState chainKeyAt consumeMessageKey createChain findRecvChain
   kdfCk litByte maxReceiverChains messageVersion parseTrSignalMsg recvChainFor
   setRecvChain skippedSeeds spqrB2A)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup Step TrialCtx VisEntry
   availableStates bobTrials gamma honestSaltsOf ownKeys plaintextTerms randTerm runTrace
   setupTrace storedSecrets storedStates trialTerms whisperTrials)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (setup)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts (allDhTs)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encMsg encSig parse_encMsg ratchetState rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (cB'' dhsA ikA ikB keys1 o1 pqskB seedB0 spkB stA0 t4 t4_length)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
  (pqSecretsList t1Pure t2Pure t3Pure t4Pure t4_eq_pure)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanPreKeyRep cleanRecvTerm ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoSetup
  (setupTrace_r0_eq_t4)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (bobTrials_eq_r0_real cleanPreKeyRep_eq_r0_real cleanRecvTerm_eq_r0_real honestSaltsOf_eq_r0_real
   runTrace_eq_r0_real setupTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
  (decSt0 storedSecrets_append_pub)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (allSalts13 allStates24 bobSkipEntry cleanSendMsg hrConfig hrStates pqKey1 pqKeyOf pqMsgOf
   recvStOf sendMsgOf sendStOf stA1c stA2c stB1c)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (summary_at_3 summary_at_whisperOrReplay whisperTrials_eq_of_skipped)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0 (sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
  (agree_dhPk norm_dhPk)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma (o1_ct_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal (clsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
  (nSendsClean visClean_eq_r0_real visClean_pts_and_sends)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
  (bobCtx3 bobTrials_at_3_or_nil_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (baseLen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 dhNormalized_lit dhNormalized_spqrInit
   dhNormalized_spqrRecvKey dhNormalized_sym dhSkSubterms dhSkSubterms_sym
   noOpaqueInDh_sym noRand11_17_sym shiftSafe_spqrRecvKey transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (dhNormalized_spqrRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk StrictShiftSafe macLenOk_computeMac strictShiftSafe_lit strictShiftSafe_spqrInit
   strictShiftSafe_spqrRecv strictShiftSafe_sym)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (le_runSteps noPostPqSt_of_storedSecrets_len)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol (TrialCtxOk)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady shiftTermReady_bool_ser shiftTermReady_computeMac shiftTermReady_concat
   shiftTermReady_createChain_dhPk shiftTermReady_dhPk shiftTermReady_dh_dhPk
   shiftTermReady_kdfCk shiftTermReady_kemEncap shiftTermReady_kemPk_16 shiftTermReady_lit
   shiftTermReady_pqxdhKdf shiftTermReady_rand shiftTermReady_rand_32 shiftTermReady_recvTailTerm
   shiftTermReady_serializedIk shiftTermReady_slowNat_ser shiftTermReady_slowString_ser
   shiftTermReady_spqrInit shiftTermReady_spqrRecvSt shiftTermReady_spqrSend shiftTermReady_sym
   shiftTermReady_trMsgKeys shiftTermReady_trWire shiftTermReady_uint32_ser)
open BugInjection.Proofs.Binary.NodesDagShiftKit
  (gamma_stateAnchorPair_ends0100 shiftTermReady_trStateProxyRoots shiftTermReady_trialTerms)

/-! ## 1. `hNoPost` (`getLocalStateAt PQXDHState i = none` for `i ≥ 22`) -/

private theorem storedSecrets_t4_eq : storedSecrets t4 = pqSecretsList := by
  have hnil : storedSecrets DY.Trace.nil = [] := by
    unfold storedSecrets; simp [DY.Trace.length_eq_1]
  rw [t4_eq_pure]
  simp only [t4Pure, t3Pure, t2Pure, t1Pure,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr,
    storedSecrets_append_pub, hnil,
    Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace0.length_append,
    DY.Trace.length_eq_1]
  rfl

private theorem noPostPqSt_of_eq_pqSecrets {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {ss : List Step}
    (hfit : evictedCompFitsReal iw r)
    (hsec : storedSecrets (runTrace r0 ss) = pqSecretsList) :
    ∀ i, baseLen setup.withOpk ≤ i → (runTrace r ss).getLocalStateAt PQXDHState i = none := by
  have hsetup_len : (setupTrace r).length = baseLen setup.withOpk := by
    rw [setupTrace_eq_r0_real hfit, setupTrace_r0_eq_t4, t4_length]; rfl
  have hlen : (storedSecrets (runTrace r ss)).length = (storedSecrets (setupTrace r)).length := by
    rw [runTrace_eq_r0_real hfit, setupTrace_eq_r0_real hfit, setupTrace_r0_eq_t4,
        hsec, storedSecrets_t4_eq]
  intro i hi
  exact noPostPqSt_of_storedSecrets_len (le_runSteps ss (setupTrace r)) hlen i (hsetup_len ▸ hi)

theorem noPostPqSt_ssClean_3 {iw : Symbolic.BugInjection.cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) :
    ∀ i, baseLen setup.withOpk ≤ i →
      (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getLocalStateAt PQXDHState i = none :=
  noPostPqSt_of_eq_pqSecrets hfit (summary_at_3 clsReal cleanSpqrIdxs).2.1

theorem noPostPqSt_ssClean_whisper {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {k : Nat}
    (hfit : evictedCompFitsReal iw r) (hk : k ∈ whisperOrReplayIndices) :
    ∀ i, baseLen setup.withOpk ≤ i →
      (runTrace r (ssClean clsReal cleanSpqrIdxs k)).getLocalStateAt PQXDHState i = none :=
  noPostPqSt_of_eq_pqSecrets hfit (summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk).2.1

/-! ## 2. `ShiftOkEv` Bridged to `NodesShiftReadyCommon.ShiftTermReady` -/

/-- Term preconditions for `ShiftLiftGamma.gamma'_memo_shiftTerm` plus bounded DH secret keys in
`allDhTs` (so any flipped M3 `dhPk` entry lands inside `dagBytesReal`). -/
@[expose] def ShiftOkEv (t : Bytes) : Prop :=
  DhNormalized t ∧
  NoOpaqueInDh t ∧
  StrictShiftSafe t ∧
  NoRand11_17 t ∧
  ∀ b ∈ dhSkSubterms t, ∃ ts ∈ allDhTs, b = randTerm ts 32

private abbrev EvDhP (b : Bytes) : Prop := ∃ ts ∈ allDhTs, b = randTerm ts 32

private theorem shiftOkEv_of_ready {t : Bytes} (h : ShiftTermReady EvDhP t) : ShiftOkEv t :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩

private theorem ready_of_shiftOkEv {t : Bytes} (h : ShiftOkEv t) : ShiftTermReady EvDhP t :=
  ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

private theorem rdy_dh_rand {t1 t2 : Nat} (ht1 : t1 ∈ allDhTs) (ht2 : t2 ∈ allDhTs) :
    ShiftTermReady EvDhP (DY.DiffieHellman.dh (dhPk (randTerm t1 32)) (randTerm t2 32)) :=
  shiftTermReady_dh_dhPk (shiftTermReady_rand_32 t1) (shiftTermReady_rand_32 t2)
    ((transparent_randTerm t1 32).mpr (by decide)) ((transparent_randTerm t2 32).mpr (by decide))
    ⟨t1, ht1, rfl⟩ ⟨t2, ht2, rfl⟩

private theorem rdy_createChain_dh {rk : Bytes} {t1 t2 : Nat}
    (hrk : ShiftTermReady EvDhP rk) (ht1 : t1 ∈ allDhTs) (ht2 : t2 ∈ allDhTs) :
    ShiftTermReady EvDhP (createChain rk (dhPk (randTerm t1 32)) (randTerm t2 32)).1 ∧
    ShiftTermReady EvDhP (createChain rk (dhPk (randTerm t1 32)) (randTerm t2 32)).2 :=
  shiftTermReady_createChain_dhPk hrk (shiftTermReady_rand_32 t1) (shiftTermReady_rand_32 t2)
    ((transparent_randTerm t1 32).mpr (by decide)) ((transparent_randTerm t2 32).mpr (by decide))
    ⟨t1, ht1, rfl⟩ ⟨t2, ht2, rfl⟩

private theorem rdy_chainKeyAt : ∀ (k : Nat) {ck : Bytes},
    ShiftTermReady EvDhP ck → ShiftTermReady EvDhP (chainKeyAt ck k)
  | 0, _, hck => hck
  | k + 1, _, hck => rdy_chainKeyAt k (shiftTermReady_kdfCk hck).1

private theorem rdy_consumeMessageKey {c : RecvChain} {n : UInt32} {sd : Bytes} {c' : RecvChain}
    (hck : ShiftTermReady EvDhP c.chainKey) (h : consumeMessageKey c n = some (sd, c')) :
    ShiftTermReady EvDhP sd ∧ ShiftTermReady EvDhP c'.chainKey := by
  unfold consumeMessageKey at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · injection h with hpair
        have hs := congrArg Prod.fst hpair
        have hc := congrArg Prod.snd hpair
        dsimp only at hs hc; subst hs; subst hc
        have hcat := rdy_chainKeyAt (n.toNat - c.index.toNat) hck
        exact ⟨(shiftTermReady_kdfCk hcat).2, (shiftTermReady_kdfCk hcat).1⟩

private theorem rdy_skippedSeeds {c : RecvChain} {n : UInt32}
    (hck : ShiftTermReady EvDhP c.chainKey) :
    ∀ s ∈ skippedSeeds c n, ShiftTermReady EvDhP s := by
  unfold skippedSeeds; intro s hs
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
  exact (shiftTermReady_kdfCk (rdy_chainKeyAt k hck)).2

/-! ## 3. Structural Handshake Base & Uniform `CleanStateShiftOk` Over `allStates24` -/

private theorem ev_handshake_base_rdy :
    ShiftTermReady EvDhP o1.ek ∧
    ShiftTermReady EvDhP o1.ct ∧
    ShiftTermReady EvDhP keys1.rk ∧
    ShiftTermReady EvDhP keys1.ck ∧
    ShiftTermReady EvDhP keys1.pqr ∧
    ShiftTermReady EvDhP stA0.myIk ∧
    ShiftTermReady EvDhP stA0.peerIk ∧
    ShiftTermReady EvDhP stA0.rk ∧
    ShiftTermReady EvDhP stA0.dhs ∧
    ShiftTermReady EvDhP stA0.cks ∧
    ShiftTermReady EvDhP stA0.sid ∧
    ShiftTermReady EvDhP stA0.spqr := by
  have hek_eq : o1.ek = dhPk (randTerm 22 32) := by
    dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    rw [t4_length]; rfl
  have hkem := shiftTermReady_kemEncap (P := EvDhP) shiftTermReady_kemPk_16 (shiftTermReady_rand_32 23)
  have hikm : ShiftTermReady EvDhP
      (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (randTerm 22 32))
        (agree (dhPk spkB) (randTerm 22 32)) none (kemEncap (kemPk pqskB) (randTerm 23 32)).2) := by
    unfold pqxdhIkm discontinuity
    rw [show randTerm 22 32 = rnd 22 32 from rfl,
        agree_dhPk spkB ikA, agree_dhPk ikB (rnd 22 32), agree_dhPk spkB (rnd 22 32)]
    exact shiftTermReady_concat (shiftTermReady_lit _)
      (shiftTermReady_concat (rdy_dh_rand (t1 := 10) (t2 := 0) (by decide) (by decide))
        (shiftTermReady_concat (rdy_dh_rand (t1 := 5) (t2 := 22) (by decide) (by decide))
          (shiftTermReady_concat (rdy_dh_rand (t1 := 10) (t2 := 22) (by decide) (by decide)) hkem.2)))
  have hkeys_eq : keys1 = pqxdhKdf
      (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (randTerm 22 32))
        (agree (dhPk spkB) (randTerm 22 32)) none (kemEncap (kemPk pqskB) (randTerm 23 32)).2) := by
    dsimp only [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [t4_length]; rfl
  have hkeys := shiftTermReady_pqxdhKdf hikm
  have hrk : ShiftTermReady EvDhP keys1.rk := hkeys_eq ▸ hkeys.1
  have hck : ShiftTermReady EvDhP keys1.ck := hkeys_eq ▸ hkeys.2.1
  have hpqr : ShiftTermReady EvDhP keys1.pqr := hkeys_eq ▸ hkeys.2.2
  have hcc := rdy_createChain_dh hrk (t1 := 10) (t2 := 24) (by decide) (by decide)
  exact ⟨hek_eq ▸ shiftTermReady_dhPk (shiftTermReady_rand_32 22), o1_ct_eq ▸ hkem.1,
    hrk, hck, hpqr,
    shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 0)),
    shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 5)),
    hcc.1, shiftTermReady_rand_32 24, hcc.2,
    shiftTermReady_concat (shiftTermReady_dhPk (shiftTermReady_rand_32 24)) hrk,
    shiftTermReady_spqrInit hpqr (shiftTermReady_lit _)⟩

private structure CleanStateShiftOk (st : TRState) : Prop where
  myIk : ShiftTermReady EvDhP st.myIk
  peerIk : ShiftTermReady EvDhP st.peerIk
  rk : ShiftTermReady EvDhP st.rk
  dhs : ∃ ts ∈ allDhTs, st.dhs = randTerm ts 32
  cks : ShiftTermReady EvDhP st.cks
  sid : ShiftTermReady EvDhP st.sid
  spqr : ShiftTermReady EvDhP st.spqr
  recv_ne : st.recv ≠ []
  recv_ok : ∀ c ∈ st.recv,
    (∃ ts ∈ allDhTs, c.ratchetKey = dhPk (randTerm ts 32)) ∧
    ShiftTermReady EvDhP c.chainKey ∧
    1 ≤ c.rIdx

private theorem cleanStateShiftOk_stA0 : CleanStateShiftOk stA0 := by
  have hb := ev_handshake_base_rdy
  refine ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, ⟨24, by decide, rfl⟩,
    hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    by decide, fun c hc => ?_⟩
  change c ∈ [{ ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 }] at hc
  rw [List.mem_singleton] at hc; subst hc
  exact ⟨⟨10, by decide, rfl⟩, hb.2.2.2.1, by decide⟩

private theorem cleanStateShiftOk_sendStOf {st : TRState} {cl curLen : Nat}
    (hst : CleanStateShiftOk st) (hlen : 22 ≤ curLen) :
    CleanStateShiftOk (sendStOf st cl curLen) :=
  ⟨hst.myIk, hst.peerIk, hst.rk, hst.dhs, (shiftTermReady_kdfCk hst.cks).1, hst.sid,
   (shiftTermReady_spqrSend hst.spqr (shiftTermReady_rand (Or.inr (by omega)) (by omega))).1,
   hst.recv_ne, hst.recv_ok⟩

private theorem cleanStateShiftOk_pqKeyOf {st : TRState} {cl curLen : Nat}
    (hst : CleanStateShiftOk st) (hlen : 22 ≤ curLen) :
    ShiftTermReady EvDhP (pqKeyOf st cl curLen) :=
  (shiftTermReady_spqrSend hst.spqr (shiftTermReady_rand (Or.inr (by omega)) (by omega))).2.1

private theorem cleanStateShiftOk_pqMsgOf {st : TRState} {cl curLen : Nat}
    (hst : CleanStateShiftOk st) (hlen : 22 ≤ curLen) :
    ShiftTermReady EvDhP (pqMsgOf st cl curLen) :=
  (shiftTermReady_spqrSend hst.spqr (shiftTermReady_rand (Or.inr (by omega)) (by omega))).2.2

private theorem cleanStateShiftOk_sendMsgOf {st : TRState} {cl curLen : Nat}
    (hst : CleanStateShiftOk st) (hlen : 22 ≤ curLen) :
    ShiftTermReady EvDhP (sendMsgOf st cl curLen) := by
  unfold sendMsgOf encMsg
  obtain ⟨ts, _, hdhs⟩ := hst.dhs
  have hmk := shiftTermReady_trMsgKeys
    (cleanStateShiftOk_pqKeyOf (cl := cl) hst hlen) (shiftTermReady_kdfCk hst.cks).2
  have hct := shiftTermReady_sym hmk.1 hmk.2.2 (shiftTermReady_rand_32 curLen)
  have hwire : ShiftTermReady EvDhP
      (encSig st (rnd (curLen + 1) cl) (pqKeyOf st cl curLen) (rnd curLen 32)).wire :=
    shiftTermReady_trWire (hdhs ▸ shiftTermReady_dhPk (shiftTermReady_rand_32 ts))
      hct (cleanStateShiftOk_pqMsgOf (cl := cl) hst hlen)
  exact shiftTermReady_concat hwire (shiftTermReady_computeMac hmk.2.1 hst.myIk hst.peerIk hwire)

private theorem cleanStateShiftOk_stA1c : CleanStateShiftOk (stA1c clsReal) :=
  cleanStateShiftOk_sendStOf cleanStateShiftOk_stA0 (by decide)

private theorem cleanStateShiftOk_stA2c : CleanStateShiftOk (stA2c clsReal) :=
  cleanStateShiftOk_sendStOf cleanStateShiftOk_stA1c (by decide)

private theorem cleanStateShiftOk_stB1c : CleanStateShiftOk (stB1c clsReal) := by
  have hb := ev_handshake_base_rdy
  have hcc1 := rdy_createChain_dh hb.2.2.1 (t1 := 24) (t2 := 10) (by decide) (by decide)
  have hcc2 := rdy_createChain_dh hcc1.1 (t1 := 24) (t2 := 45) (by decide) (by decide)
  have hsid : ShiftTermReady EvDhP (stB1c clsReal).sid := by
    have hsid_eq : (stB1c clsReal).sid = stA0.sid := by
      show DY.Concat.concat (DY.X25519.normalizeX25519Key (dhPk dhsA)) keys1.rk = _
      rw [norm_dhPk dhsA]; rfl
    rw [hsid_eq]; exact hb.2.2.2.2.2.2.2.2.2.2.1
  have hspqr : ShiftTermReady EvDhP (stB1c clsReal).spqr :=
    shiftTermReady_spqrRecvSt (shiftTermReady_spqrInit hb.2.2.2.2.1 (shiftTermReady_lit _))
      (cleanStateShiftOk_pqMsgOf cleanStateShiftOk_stA1c (by decide))
  refine ⟨shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 5)),
    shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 0)),
    hcc2.1, ⟨45, by decide, rfl⟩, hcc2.2, hsid, hspqr, by decide, fun c hc => ?_⟩
  change c ∈ [cB''] at hc; rw [List.mem_singleton] at hc; subst hc
  exact ⟨⟨24, by decide, rfl⟩, (shiftTermReady_kdfCk (shiftTermReady_kdfCk hcc1.2).1).1, by decide⟩

private theorem cleanStateShiftOk_recvStOf {rSt sSt : TRState} {cl curLen : Nat}
    (hr : CleanStateShiftOk rSt) (hs : CleanStateShiftOk sSt)
    (hlen : 22 ≤ curLen) (hnewTs : curLen + 7 ∈ allDhTs) :
    CleanStateShiftOk (recvStOf rSt sSt cl curLen) := by
  obtain ⟨tsR, htsR, hdhsR⟩ := hr.dhs
  obtain ⟨tsS, htsS, hdhsS⟩ := hs.dhs
  have hcc1 := rdy_createChain_dh hr.rk htsS htsR
  have hcc2 := rdy_createChain_dh hcc1.1 htsS hnewTs
  have hrecv_ne : (recvStOf rSt sSt cl curLen).recv ≠ [] := by
    unfold recvStOf decSt0 setRecvChain ratchetState
    dsimp only [DY.Libsignal.TripleRatchet.pushRecvChain]
    intro hnil; have hlen_eq := congrArg List.length hnil
    simp only [List.length_map, List.length_drop, List.length_append, List.length_singleton,
      List.length_nil] at hlen_eq
    have hmax : maxReceiverChains = 5 := rfl; omega
  refine ⟨hr.myIk, hr.peerIk, ?_, ⟨curLen + 7, hnewTs, rfl⟩, ?_, hr.sid, ?_, hrecv_ne, ?_⟩
  · change ShiftTermReady EvDhP (createChain (createChain rSt.rk (dhPk sSt.dhs) rSt.dhs).1
      (dhPk sSt.dhs) (rnd (curLen + 7) 32)).1
    rw [hdhsR, hdhsS]; exact hcc2.1
  · change ShiftTermReady EvDhP (createChain (createChain rSt.rk (dhPk sSt.dhs) rSt.dhs).1
      (dhPk sSt.dhs) (rnd (curLen + 7) 32)).2
    rw [hdhsR, hdhsS]; exact hcc2.2
  · exact shiftTermReady_spqrRecvSt hr.spqr (cleanStateShiftOk_pqMsgOf (cl := cl) hs hlen)
  · intro c hc
    unfold recvStOf decSt0 setRecvChain ratchetState at hc
    dsimp only [DY.Libsignal.TripleRatchet.pushRecvChain] at hc
    obtain ⟨y, hy_drop, rfl⟩ := List.mem_map.mp hc
    have hy := List.mem_of_mem_drop hy_drop
    split_ifs
    · refine ⟨⟨tsS, htsS, by rw [hdhsS]⟩, ?_, by dsimp only; omega⟩
      dsimp only; rw [hdhsR, hdhsS]; exact (shiftTermReady_kdfCk hcc1.2).1
    · rcases List.mem_append.mp hy with hy_old | hy_new
      · exact hr.recv_ok y hy_old
      · rw [List.mem_singleton] at hy_new; subst hy_new
        refine ⟨⟨tsS, htsS, by rw [hdhsS]⟩, ?_, by dsimp only; omega⟩
        dsimp only; rw [hdhsR, hdhsS]; exact hcc1.2

private theorem hr_newDhsTs_mem {h : Nat} (hh : h < 10) : 55 + 14 * h + 7 ∈ allDhTs := by
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 by
    omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hrConfig_shiftOk :
    ∀ h ≤ 10,
      CleanStateShiftOk (hrConfig clsReal h).2.2.1 ∧
      CleanStateShiftOk (hrConfig clsReal h).2.2.2
  | 0, _ => ⟨cleanStateShiftOk_stB1c, cleanStateShiftOk_stA2c⟩
  | h + 1, hh => by
    obtain ⟨hs, hr⟩ := hrConfig_shiftOk h (by omega)
    unfold hrConfig
    rcases hrc : hrConfig clsReal h with ⟨me, peer, sSt, rSt⟩
    rw [hrc] at hs hr
    exact ⟨cleanStateShiftOk_recvStOf hr hs (by omega) (hr_newDhsTs_mem (by omega)),
           cleanStateShiftOk_sendStOf hs (by omega)⟩

private theorem allStates24_cleanShiftOk :
    ∀ ls ∈ allStates24 clsReal, CleanStateShiftOk ls.state := by
  intro ls hls; unfold allStates24 at hls
  rcases List.mem_append.mp hls with hinit | hhr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
    rcases hinit with rfl | rfl | rfl | rfl
    · exact cleanStateShiftOk_stA0
    · exact cleanStateShiftOk_stA1c
    · exact cleanStateShiftOk_stA2c
    · exact cleanStateShiftOk_stB1c
  · obtain ⟨h, hh_mem, hls_h⟩ := List.mem_flatMap.mp hhr
    have hh : h < 10 := List.mem_range.mp hh_mem
    obtain ⟨hs, hr⟩ := hrConfig_shiftOk h (by omega)
    unfold hrStates at hls_h
    rcases hrc : hrConfig clsReal h with ⟨me, peer, sSt, rSt⟩
    rw [hrc] at hs hr hls_h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls_h
    rcases hls_h with rfl | rfl
    · exact cleanStateShiftOk_sendStOf hs (by omega)
    · exact cleanStateShiftOk_recvStOf hr hs (by omega) (hr_newDhsTs_mem hh)

theorem allStates24_trStateProxyRoots_shiftOk {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls ∈ allStates24 clsReal) :
    ∀ r ∈ trStateProxyRoots ls, ShiftOkEv r := by
  have hok := allStates24_cleanShiftOk ls hls
  obtain ⟨ts, _, hdhs⟩ := hok.dhs
  intro r hr
  exact shiftOkEv_of_ready (shiftTermReady_trStateProxyRoots hok.myIk hok.peerIk hok.rk
    (hdhs ▸ shiftTermReady_rand_32 ts) hok.cks hok.sid hok.spqr (fun c hc => by
      obtain ⟨⟨ts_c, _, hrk_c⟩, hck_c, _⟩ := hok.recv_ok c hc
      exact ⟨hrk_c ▸ shiftTermReady_dhPk (shiftTermReady_rand_32 ts_c), hck_c⟩) r hr)

private theorem allSalts13_rdy : ∀ s ∈ allSalts13 clsReal, ShiftTermReady EvDhP s := by
  intro s hs; unfold allSalts13 at hs
  rcases List.mem_append.mp hs with hinit | hhr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
    rcases hinit with rfl | rfl | rfl
    · exact shiftTermReady_lit _
    · exact cleanStateShiftOk_pqKeyOf cleanStateShiftOk_stA0 (by decide)
    · exact cleanStateShiftOk_pqKeyOf cleanStateShiftOk_stA1c (by decide)
  · obtain ⟨h, hh_mem, rfl⟩ := List.mem_map.mp hhr
    have hh : h < 10 := List.mem_range.mp hh_mem
    obtain ⟨hs_st, _⟩ := hrConfig_shiftOk h (by omega)
    exact cleanStateShiftOk_pqKeyOf hs_st (by omega)

theorem allSalts13_shiftOk : ∀ s ∈ allSalts13 clsReal, ShiftOkEv s := fun s hs =>
  shiftOkEv_of_ready (allSalts13_rdy s hs)

private theorem cleanSendMsg_rdy {j : Nat} (hj : j < 12) :
    ShiftTermReady EvDhP (cleanSendMsg clsReal j) := by
  unfold cleanSendMsg
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte]; exact cleanStateShiftOk_sendMsgOf cleanStateShiftOk_stA0 (by decide)
  · by_cases hj1 : j = 1
    · simp only [hj1, ↓reduceIte]; exact cleanStateShiftOk_sendMsgOf cleanStateShiftOk_stA1c (by decide)
    · simp only [hj0, hj1, ↓reduceIte]
      obtain ⟨hs_st, _⟩ := hrConfig_shiftOk (j - 2) (by omega)
      exact cleanStateShiftOk_sendMsgOf hs_st (by omega)

theorem cleanSendMsg_shiftOk {j : Nat} (hj : j < 12) :
    ShiftOkEv (cleanSendMsg clsReal j) :=
  shiftOkEv_of_ready (cleanSendMsg_rdy hj)

theorem visClean_sends_and_pts_shiftOk {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {k : Nat}
    (hfit : evictedCompFitsReal iw r) (hk : k ≤ 24) :
    (∀ u ∈ ((visClean r clsReal k).filter (·.kind == .send)).flatMap (·.terms), ShiftOkEv u) ∧
    (∀ u ∈ plaintextTerms (visClean r clsReal k), ShiftOkEv u) := by
  rw [visClean_eq_r0_real hfit]
  obtain ⟨hpts, hsends⟩ := visClean_pts_and_sends k hk
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rcases hsends u hu with rfl | rfl | ⟨j, hj, rfl⟩
    · exact shiftOkEv_of_ready ev_handshake_base_rdy.1
    · exact shiftOkEv_of_ready ev_handshake_base_rdy.2.1
    · have hj12 : j < 12 := by
        unfold nSendsClean at hj; split at hj <;> (try split at hj) <;> omega
      exact cleanSendMsg_shiftOk hj12
  · rw [hpts] at hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    exact shiftOkEv_of_ready (shiftTermReady_rand_32 (sendPtTs j))

/-! ## 4. `bobTrials` & `whisperTrials` `ShiftOkEv` + `TrialCtxOk` -/

theorem cleanPreKeyRep_at_3_shift_props {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {p : PreKeyFields}
    (hfit : evictedCompFitsReal iw r) (hpId : p.preKeyId = none) :
    let x0 := cleanPreKeyRep r clsReal cleanSpqrIdxs
    let msg1 := encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)
    let tr0 := runTrace r (ssClean clsReal cleanSpqrIdxs 3)
    let salts0 := honestSaltsOf r (ssClean clsReal cleanSpqrIdxs 3)
    ShiftOkEv x0.ek ∧
    ShiftOkEv x0.ct ∧
    ShiftOkEv x0.msg ∧
    parseTrSignalMsg x0.msg = some msg1 ∧
    MacLenOk msg1.mac ∧
    (∀ u ∈ [x0.ek, x0.ct, x0.msg] ++ (bobTrials r tr0 p x0 msg1).flatMap (trialTerms salts0 msg1),
      ShiftOkEv u) ∧
    (∀ ctx ∈ bobTrials r tr0 p x0 msg1, TrialCtxOk ctx) := by
  have hx_eq : cleanPreKeyRep r clsReal cleanSpqrIdxs = ⟨o1.ek, o1.ct, cleanSendMsg clsReal 1⟩ :=
    (cleanPreKeyRep_eq_r0_real hfit clsReal cleanSpqrIdxs).trans
      (summary_at_3 clsReal cleanSpqrIdxs).2.2.2
  have htr_eq : runTrace r (ssClean clsReal cleanSpqrIdxs 3) =
      runTrace r0 (ssClean clsReal cleanSpqrIdxs 3) := runTrace_eq_r0_real hfit _
  have hsalts_eq : honestSaltsOf r (ssClean clsReal cleanSpqrIdxs 3) = (allSalts13 clsReal).take 3 :=
    (honestSaltsOf_eq_r0_real hfit _).trans (summary_at_3 clsReal cleanSpqrIdxs).2.2.1
  have hb := ev_handshake_base_rdy
  have hmsg_ok := cleanSendMsg_rdy (j := 1) (by decide)
  have hparse : parseTrSignalMsg (cleanSendMsg clsReal 1) =
      some (encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)) :=
    parse_encMsg _ _ _ _
  have hbt := bobTrials_at_3_or_nil_real clsReal (runTrace r0 (ssClean clsReal cleanSpqrIdxs 3)) p hpId
  have hst1 := cleanStateShiftOk_stA1c
  have hpqm1 := cleanStateShiftOk_pqMsgOf (cl := clsReal 1) (curLen := 38) hst1 (by decide)
  refine ⟨hx_eq ▸ shiftOkEv_of_ready hb.1, hx_eq ▸ shiftOkEv_of_ready hb.2.1,
    hx_eq ▸ shiftOkEv_of_ready hmsg_ok, hx_eq ▸ hparse, macLenOk_computeMac _ _ _ _, ?_, ?_⟩
  · intro u hu
    rw [hx_eq, bobTrials_eq_r0_real hfit, htr_eq, hsalts_eq] at hu
    rcases List.mem_append.mp hu with hhead | hflat
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with rfl | rfl | rfl
      · exact shiftOkEv_of_ready hb.1
      · exact shiftOkEv_of_ready hb.2.1
      · exact shiftOkEv_of_ready hmsg_ok
    · rcases hbt with hnil | hsingle
      · rw [hnil] at hflat; cases hflat
      · rw [hsingle] at hflat
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hflat
        have hmk1 := shiftTermReady_trMsgKeys
          (cleanStateShiftOk_pqKeyOf (cl := clsReal 1) (curLen := 38) hst1 (by decide))
          (shiftTermReady_kdfCk hst1.cks).2
        have hct1 := shiftTermReady_sym hmk1.1 hmk1.2.2 (shiftTermReady_rand_32 38)
        have hwire1 : ShiftTermReady EvDhP
            (encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)).wire :=
          shiftTermReady_trWire (shiftTermReady_dhPk (shiftTermReady_rand_32 24)) hct1 hpqm1
        refine shiftOkEv_of_ready (shiftTermReady_trialTerms
          hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 ?_
          (fun s hs => allSalts13_rdy s (List.mem_of_mem_take hs))
          ?_ hwire1 hct1 u hflat)
        · intro e he; dsimp only [bobCtx3] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hb.2.2.1
          · exact hb.2.2.2.1
          · exact hb.2.2.2.2.1
          · exact hb.2.2.2.2.2.2.2.2.2.1
          · exact cleanStateShiftOk_stA2c.cks
          · exact (shiftTermReady_kdfCk hb.2.2.2.2.2.2.2.2.2.1).2
        · intro sd hsd; dsimp only [bobCtx3] at hsd
          injection hsd with hsd; subst hsd; exact (shiftTermReady_kdfCk hst1.cks).2
  · intro ctx hctx
    rw [hx_eq, bobTrials_eq_r0_real hfit, htr_eq] at hctx
    rcases hbt with hnil | hsingle
    · rw [hnil] at hctx; cases hctx
    · rw [hsingle, List.mem_singleton] at hctx; subst hctx
      have hsd1 := (shiftTermReady_kdfCk hst1.cks).2
      refine ⟨hb.2.2.2.2.2.1.1.1, hb.2.2.2.2.2.1.1.2.2.1,
        hb.2.2.2.2.2.2.1.1.1, hb.2.2.2.2.2.2.1.1.2.2.1, ?_, fun sd hsd => ?_⟩
      · intro k hk; dsimp only [bobCtx3] at hk
        obtain ⟨res, hres, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hk)
        have hinit_dh : DhNormalized (DY.Spqr.spqrInit keys1.pqr spqrB2A) :=
          (dhNormalized_spqrInit (x := { authKey := keys1.pqr, params := spqrB2A })).mpr
            ⟨hb.2.2.2.2.1.1.1, dhNormalized_lit _⟩
        have hinit_s : StrictShiftSafe (DY.Spqr.spqrInit keys1.pqr spqrB2A) :=
          strictShiftSafe_spqrInit hb.2.2.2.2.1.1.2.2.1 (strictShiftSafe_lit _)
        exact ⟨(dhNormalized_spqrRecv hinit_dh hpqm1.1.1 hres).2,
               (strictShiftSafe_spqrRecv hinit_s hpqm1.1.2.2.1 hres).2⟩
      · dsimp only [bobCtx3] at hsd; injection hsd with hsd; subst hsd
        exact ⟨hsd1.1.1, hsd1.1.2.2.1⟩

private theorem chain_ctx_rdy {ls_st : TRState} {ls_ok : CleanStateShiftOk ls_st} {c : RecvChain} {ctr : UInt32}
    {own : List Bytes} {hown_ok : ∀ s ∈ own, DhNormalized s ∧ StrictShiftSafe s}
    (hck_ok : ShiftTermReady EvDhP c.chainKey) :
    let ctx : TrialCtx :=
      match consumeMessageKey c ctr with
      | none => { peerIk := ls_st.peerIk, myIk := ls_st.myIk, extra := [c.chainKey],
                  ownSalts := [], seed? := none }
      | some (sd, c') =>
          { peerIk := ls_st.peerIk, myIk := ls_st.myIk,
            extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c ctr,
            ownSalts := own, seed? := some sd }
    ShiftTermReady EvDhP ctx.peerIk ∧ ShiftTermReady EvDhP ctx.myIk ∧
    (∀ e ∈ ctx.extra, ShiftTermReady EvDhP e) ∧
    (∀ s ∈ ctx.ownSalts, DhNormalized s ∧ StrictShiftSafe s) ∧
    (∀ sd, ctx.seed? = some sd → ShiftTermReady EvDhP sd) := by
  dsimp only
  cases hcmk : consumeMessageKey c ctr with
  | none =>
    exact ⟨ls_ok.peerIk, ls_ok.myIk,
      (fun e he => by rw [List.mem_singleton] at he; subst he; exact hck_ok),
      (fun _ hs => by cases hs), (fun _ hs => by cases hs)⟩
  | some sc =>
    obtain ⟨sd, c'⟩ := sc
    obtain ⟨hsd_ok, hc'_ok⟩ := rdy_consumeMessageKey hck_ok hcmk
    refine ⟨ls_ok.peerIk, ls_ok.myIk, fun e he => ?_, hown_ok,
      fun sd' hs => by injection hs with hs; subst hs; exact hsd_ok⟩
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · exact hck_ok
      · exact hc'_ok
    · exact rdy_skippedSeeds hck_ok e h2

theorem cleanRecvTerm_whisper_shift_props {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hk : k ∈ whisperOrReplayIndices) :
    let t0 := cleanRecvTerm r clsReal cleanSpqrIdxs k
    let tr0 := runTrace r (ssClean clsReal cleanSpqrIdxs k)
    let salts0 := honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k)
    ∃ msg0 : TRSignalMsg,
      ShiftOkEv t0 ∧
      parseTrSignalMsg t0 = some msg0 ∧
      MacLenOk msg0.mac ∧
      (∀ u ∈ t0 :: (whisperTrials interp r S g tr0 msg0).flatMap (trialTerms salts0 msg0),
        ShiftOkEv u) ∧
      (∀ ctx ∈ whisperTrials interp r S g tr0 msg0, TrialCtxOk ctx) := by
  have hsum := summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk
  set j := if k = 24 then 0 else (k - 5) / 2 + 2
  have hj12 : j < 12 := by
    simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ht0_eq : cleanRecvTerm r clsReal cleanSpqrIdxs k = cleanSendMsg clsReal j :=
    (cleanRecvTerm_eq_r0_real hfit clsReal cleanSpqrIdxs k).trans hsum.2.2.2.2
  have htr_eq : runTrace r (ssClean clsReal cleanSpqrIdxs k) =
      runTrace r0 (ssClean clsReal cleanSpqrIdxs k) := runTrace_eq_r0_real hfit _
  have hsalts_eq : honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k) =
      (allSalts13 clsReal).take (if k = 24 then 13 else (k - 5) / 2 + 4) :=
    (honestSaltsOf_eq_r0_real hfit _).trans hsum.2.2.2.1
  obtain ⟨sSt, curLen, hsSt_ok, hcur_ge, hsend_eq⟩ :
      ∃ (sSt : TRState) (curLen : Nat),
        CleanStateShiftOk sSt ∧ 22 ≤ curLen ∧
        cleanSendMsg clsReal j = sendMsgOf sSt (clsReal j) curLen := by
    by_cases hk24 : k = 24
    · have hj0 : j = 0 := by simp [j, hk24]
      exact ⟨stA0, 31, cleanStateShiftOk_stA0, by decide, by rw [hj0]; rfl⟩
    · have hj_ge : 2 ≤ j := by dsimp only [j]; simp only [hk24, ↓reduceIte]; omega
      obtain ⟨hs_st, _⟩ := hrConfig_shiftOk (j - 2) (by omega)
      refine ⟨(hrConfig clsReal (j - 2)).2.2.1, 55 + 14 * (j - 2), hs_st, by omega, ?_⟩
      unfold cleanSendMsg
      simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
      rw [show 2 + (j - 2) = j by omega]
  let msg0 := encSig sSt (rnd (curLen + 1) (clsReal j))
    (pqKeyOf sSt (clsReal j) curLen) (rnd curLen 32)
  have hparse : parseTrSignalMsg (cleanRecvTerm r clsReal cleanSpqrIdxs k) = some msg0 := by
    rw [ht0_eq, hsend_eq]; exact parse_encMsg _ _ _ _
  have ht0_ok : ShiftTermReady EvDhP (cleanRecvTerm r clsReal cleanSpqrIdxs k) :=
    ht0_eq ▸ cleanSendMsg_rdy hj12
  obtain ⟨tsM, htsM, hdhsM⟩ := hsSt_ok.dhs
  have hpqmM := cleanStateShiftOk_pqMsgOf (cl := clsReal j) (curLen := curLen) hsSt_ok hcur_ge
  have hmkM := shiftTermReady_trMsgKeys
    (cleanStateShiftOk_pqKeyOf (cl := clsReal j) (curLen := curLen) hsSt_ok hcur_ge)
    (shiftTermReady_kdfCk hsSt_ok.cks).2
  have hctM := shiftTermReady_sym hmkM.1 hmkM.2.2 (shiftTermReady_rand_32 curLen)
  have hwireM : ShiftTermReady EvDhP msg0.wire :=
    shiftTermReady_trWire (hdhsM ▸ shiftTermReady_dhPk (shiftTermReady_rand_32 tsM)) hctM hpqmM
  have htr_w : whisperTrials interp r S g (runTrace r (ssClean clsReal cleanSpqrIdxs k)) msg0 =
      whisperTrials interp r0 S g (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)) msg0 := by
    unfold whisperTrials ownKeys availableStates storedStates
    rw [htr_eq, setupTrace_eq_r0_real hfit]
  have hctx_all : ∀ ctx ∈ whisperTrials interp r S g (runTrace r (ssClean clsReal cleanSpqrIdxs k)) msg0,
      ShiftTermReady EvDhP ctx.peerIk ∧ ShiftTermReady EvDhP ctx.myIk ∧
      (∀ e ∈ ctx.extra, ShiftTermReady EvDhP e) ∧
      (∀ s ∈ ctx.ownSalts, DhNormalized s ∧ StrictShiftSafe s) ∧
      (∀ sd, ctx.seed? = some sd → ShiftTermReady EvDhP sd) := by
    intro ctx hctx
    rw [htr_w, whisperTrials_eq_of_skipped] at hctx
    have hver : msg0.version = messageVersion := rfl
    simp only [hver, ↓reduceIte] at hctx
    obtain ⟨st, hst_avail, hctx_st⟩ := List.mem_flatMap.mp hctx
    unfold availableStates at hst_avail
    obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst_avail
    rw [hsum.1] at hls_mem
    have hls_ok := allStates24_cleanShiftOk ls (List.mem_of_mem_take hls_mem)
    have hown_ok : ∀ s ∈ ownKeys r0 (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)) ls.state msg0,
        DhNormalized s ∧ StrictShiftSafe s := by
      intro s hs; unfold ownKeys at hs
      obtain ⟨st', hst'_f, rfl⟩ := List.mem_map.mp hs
      have hst'_a := (List.mem_filter.mp hst'_f).1
      unfold availableStates at hst'_a
      obtain ⟨ls', hls'_m, rfl⟩ := List.mem_map.mp hst'_a
      rw [hsum.1] at hls'_m
      have hls'_ok := allStates24_cleanShiftOk ls' (List.mem_of_mem_take hls'_m)
      exact ⟨(dhNormalized_spqrRecvKey (x := { st := ls'.state.spqr, msg := msg0.pqRatchet })).mpr
               ⟨hls'_ok.spqr.1.1, hpqmM.1.1⟩,
             fun i ks g' =>
               (shiftSafe_spqrRecvKey i ks g' (x := { st := ls'.state.spqr, msg := msg0.pqRatchet })).mpr
                 ⟨hls'_ok.spqr.1.2.2.1 i ks g', hpqmM.1.2.2.1 i ks g'⟩⟩
    rw [List.map_append] at hctx_st
    rcases List.mem_append.mp hctx_st with hchains | hskip_c
    · rcases List.mem_append.mp hchains with hexist | hnew
      · obtain ⟨c, hc_filt, rfl⟩ := List.mem_map.mp hexist
        exact chain_ctx_rdy (ls_ok := hls_ok) (hown_ok := hown_ok)
          (hls_ok.recv_ok c (List.mem_filter.mp hc_filt).1).2.1
      · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hnew
        refine chain_ctx_rdy (ls_ok := hls_ok) (hown_ok := hown_ok) ?_
        unfold recvChainFor at hc_mem
        cases hfind : findRecvChain ls.state.toDRState.recv msg0.ratchetKey with
        | some _ => rw [hfind] at hc_mem; cases hc_mem
        | none =>
          rw [hfind] at hc_mem; dsimp only at hc_mem
          cases hlo : DY.X25519.x25519LowOrder msg0.ratchetKey with
          | true => rw [hlo] at hc_mem; cases hc_mem
          | false =>
            rw [hlo] at hc_mem; simp only [Bool.false_eq_true, ↓reduceIte] at hc_mem
            rw [List.mem_singleton] at hc_mem; subst hc_mem; dsimp only
            obtain ⟨tsL, htsL, hdhsL⟩ := hls_ok.dhs
            change ShiftTermReady EvDhP (createChain ls.state.rk (dhPk sSt.dhs) ls.state.dhs).2
            rw [hdhsM, hdhsL]; exact (rdy_createChain_dh hls_ok.rk htsM htsL).2
    · rw [hsum.2.2.1] at hskip_c
      obtain ⟨entry, hentry, hsome⟩ := List.mem_filterMap.mp hskip_c
      rw [List.mem_singleton] at hentry; subst hentry
      unfold bobSkipEntry at hsome; dsimp only at hsome
      split at hsome
      · injection hsome with hctx_eq; subst hctx_eq
        have hseedB0_ok : ShiftTermReady EvDhP seedB0 :=
          (shiftTermReady_kdfCk (rdy_createChain_dh ev_handshake_base_rdy.2.2.1
            (t1 := 24) (t2 := 10) (by decide) (by decide)).2).2
        refine ⟨hls_ok.peerIk, hls_ok.myIk, (fun _ he => by cases he), fun s hs => ?_,
          fun sd' hs => by injection hs with hs; subst hs; exact hseedB0_ok⟩
        split at hs
        · exact hown_ok s hs
        · cases hs
      · cases hsome
  have hsalts_ok : ∀ s ∈ honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k), ShiftTermReady EvDhP s := by
    rw [hsalts_eq]; intro s hs; exact allSalts13_rdy s (List.mem_of_mem_take hs)
  refine ⟨msg0, shiftOkEv_of_ready ht0_ok, hparse, macLenOk_computeMac _ _ _ _,
    fun u hu => ?_, fun ctx hctx => ?_⟩
  · rcases List.mem_cons.mp hu with rfl | hflat
    · exact shiftOkEv_of_ready ht0_ok
    · obtain ⟨ctx, hctx, hu_t⟩ := List.mem_flatMap.mp hflat
      obtain ⟨hpIk, hmIk, hextra, _, hsd⟩ := hctx_all ctx hctx
      exact shiftOkEv_of_ready (shiftTermReady_trialTerms hpIk hmIk hextra hsalts_ok hsd hwireM hctM u hu_t)
  · obtain ⟨hpIk, hmIk, _, hown, hsd⟩ := hctx_all ctx hctx
    exact ⟨hpIk.1.1, hpIk.1.2.2.1, hmIk.1.1, hmIk.1.2.2.1, hown,
      fun sd hs => ⟨(hsd sd hs).1.1, (hsd sd hs).1.2.2.1⟩⟩

/-! ## 5. Anchor `[0x01, 0x00]` Suffix Property on `allStates24` -/

theorem allStates24_anchor_ends0100 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ls : DY.PersistentLocalState.LocalState TRState} (hls : ls ∈ allStates24 clsReal) :
    [0x01#8, 0x00#8] <:+
      gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2 := by
  have hok := allStates24_cleanShiftOk ls hls
  cases hl : ls.state.recv.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hok.recv_ne
  | some cLast =>
    exact gamma_stateAnchorPair_ends0100 hl (hok.recv_ok cLast (List.mem_of_getLast? hl)).2.2

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesShiftOk
