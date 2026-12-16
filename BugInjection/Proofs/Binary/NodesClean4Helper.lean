/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
public import BugInjection.Proofs.Binary.NodesMemoCommon
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.RealSafeMemoKit
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA1
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
Shared `keygen` shift-lift helper for witnesses riding the 4-call clean prefix (`ss3Clean 64 64` /
`ss4Clean 64 64` / `tr5Clean 64 64` from `SyntheticSkippedKeyReplay.RealStep2`), namely
`SkippedKeyReplay`, `N20SkippedMessageKeyFindWithoutRemove`, `WeakState`, and
`PromotedPrekeyHeaders`.

Provides:
1. Pure computable forms (`oCleanPure..stB4CleanPure`) and combined `ShiftBothOk` (`ShiftTermOk ∧
   DhFlipKeysOk`) bundles for `dhKeysClean5` and `dhKeysClean6`.
2. Direct `SafeMemoReal → ExtraLeavesDisjoint ∧ DhKeysDisjoint` bridge using
   `RealStep2.safeMemoReal_c2_clean_bundle`, `RealStep2.safeMemoReal_c1_clean_bundle`, and
   `RealStep2.cleanShapeFn_dhPk_eq` (covering both `dhKeysClean5` and `dhKeysClean6` unconditionally).
3. Shared trace-lookup utilities (`noPostPqSt_tr3Clean..tr5Clean`, `tr3Clean_net_25_26_44`,
   `rk_inj_c1_real`).
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Binary.NodesClean4Helper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (AliceHandshakeOut PQXDHState)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac createChain kdfCk litByte spqrA2B spqrB2A)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup OpaqueSymbolSemantics ProtocolSetup TrialCtx VisEntry
   availableStates bobTrials gamma gamma' honestSaltsOf plaintextTerms prefixTerms randTerm
   runTrace setupTrace storedRatchetKeys storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_concat gamma_dhPk_real gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered gamma_litByte_eq gamma_literalToBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux (memo_entry_inv)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSig)
open BugInjection.Proofs.Binary.NodesMemoCommon
  (ShiftBothOk eq_false_of_not_eq_true shiftBothOk_agree_rand shiftBothOk_computeMac
   shiftBothOk_concat shiftBothOk_createChain_rand shiftBothOk_dhPk shiftBothOk_kdfCk
   shiftBothOk_kemEncap shiftBothOk_kemPk_16 shiftBothOk_lit shiftBothOk_mono shiftBothOk_pqxdhIkm
   shiftBothOk_pqxdhKdf shiftBothOk_rand shiftBothOk_rand_ge18 shiftBothOk_serializedIk
   shiftBothOk_spqrInit shiftBothOk_spqrRecvSt shiftBothOk_spqrSend shiftBothOk_sym
   shiftBothOk_trHonestWireMsg shiftBothOk_trMsgKeys shiftBothOk_trStateProxyRoots
   shiftBothOk_trialTerms)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesDisjointBool shiftPqxdhSerNameBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_dhPk dhFlipKeysOk_dh_pack
   dhFlipKeysOk_hkdfBlock1 dhFlipKeysOk_hkdfBlock2 dhFlipKeysOk_hmac dhFlipKeysOk_lit
   dhFlipKeysOk_mono dhFlipKeysOk_randTerm dhFlipKeysOk_trStateProxyRoots)

/-! ## 1. Pure-Computable Clean Terms & Combined `ShiftBothOk` Bundles -/

/-- 5 DH secret keys appearing in Call 3 (`ev3`) clean terms (and Calls 4–5 when `¬ dhsB ≤ dhsA`). -/
@[expose] def dhKeysClean5 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32]

/-- 6 DH secret keys appearing across Calls 3–5 (`dhKeysClean5 ++ [dhsBClean]`). -/
@[expose] def dhKeysClean6 : List DY.Bytes :=
  dhKeysClean5 ++ [dhsBClean]

private def oCleanPure : AliceHandshakeOut :=
  let ek := randTerm 22 32
  let e := randTerm 23 32
  let res := DY.Libsignal.PQXDH.aliceAgreement ikASkClean ek ikBPkClean spkBPkClean pqpkBClean none e
  { ikA := dhPk ikASkClean, ikB := ikBPkClean, spk := spkBPkClean, pqpk := pqpkBClean,
    opk := none, ek := dhPk ek, ct := res.1, keys := res.2 }

private theorem oClean_eq_pure : oClean = oCleanPure := by
  unfold oClean oCleanPure Symbolic.Swarm.COMPOSED.CompTrace.aliceOut
    Symbolic.Swarm.COMPOSED.CompTrace.mkRand
  dsimp only; rw [setupTrace_r0_len]; rfl

private def stA0CleanPure : TRState :=
  let dhs := randTerm 24 32
  let (rk, cks) := createChain oCleanPure.keys.rk oCleanPure.spk dhs
  { peer := "bob", myIk := DY.Libsignal.PQXDH.serializedIk oCleanPure.ikA,
    peerIk := DY.Libsignal.PQXDH.serializedIk oCleanPure.ikB,
    rk, dhs, cks, ns := 0, pn := 0, sid := DY.Concat.concat (dhPk dhs) oCleanPure.keys.rk,
    initiator := true, rIdx := 1,
    recv := [{ ratchetKey := oCleanPure.spk, chainKey := oCleanPure.keys.ck, index := 0, rIdx := 1 }],
    spqr := DY.Spqr.spqrInit oCleanPure.keys.pqr spqrA2B }

private theorem stA0Clean_eq_pure : stA0Clean = stA0CleanPure := by
  unfold stA0Clean stA0CleanPure localAliceStartState; dsimp only
  rw [setupTrace_r0_len, oClean_eq_pure]

private def spqrA1Pure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (randTerm 32 64)).1
private def salt1Pure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (randTerm 32 64)).2.1
private def pqm1Pure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (randTerm 32 64)).2.2
private def stA1Pure : TRState := localEncState stA0CleanPure (randTerm 32 64)
private def msg1Pure : TRSignalMsg := encSig stA0CleanPure (randTerm 32 64) salt1Pure (randTerm 31 32)
private def m1Pure : DY.Bytes := localEncMsg stA0CleanPure (randTerm 32 64) salt1Pure (randTerm 31 32)
private def spqrA2Pure : DY.Bytes := (DY.Spqr.spqrSend spqrA1Pure (randTerm 39 64)).1
private def salt2Pure : DY.Bytes := (DY.Spqr.spqrSend spqrA1Pure (randTerm 39 64)).2.1
private def pqm2Pure : DY.Bytes := (DY.Spqr.spqrSend spqrA1Pure (randTerm 39 64)).2.2
private def stA2Pure : TRState := localEncState stA1Pure (randTerm 39 64)
private def msg2Pure : TRSignalMsg := encSig stA1Pure (randTerm 39 64) salt2Pure (randTerm 38 32)
private def m2Pure : DY.Bytes := localEncMsg stA1Pure (randTerm 39 64) salt2Pure (randTerm 38 32)
private def spqrB0Pure : DY.Bytes := DY.Spqr.spqrInit oCleanPure.keys.pqr spqrB2A
private def spqrB3Pure : DY.Bytes :=
  ({ st := spqrB0Pure, msg := pqm2Pure } : DY.Spqr.RecvState.SubF DY.Bytes).pack
private def spqrB4Pure : DY.Bytes :=
  ({ st := spqrB3Pure, msg := pqm1Pure } : DY.Spqr.RecvState.SubF DY.Bytes).pack
private def rkB3Pure : DY.Bytes := (createChain stA0CleanPure.rk (dhPk stA0CleanPure.dhs) dhsBClean).1
private def cksB3Pure : DY.Bytes := (createChain stA0CleanPure.rk (dhPk stA0CleanPure.dhs) dhsBClean).2
private def stB3Pure : TRState :=
  { peer := "alice", myIk := stA0CleanPure.peerIk, peerIk := stA0CleanPure.myIk,
    rk := rkB3Pure, dhs := dhsBClean, cks := cksB3Pure, ns := 0, pn := 0,
    sid := stA0CleanPure.sid, initiator := false, rIdx := 2,
    recv := [{ ratchetKey := dhPk stA0CleanPure.dhs, chainKey := stA2Pure.cks, index := 2, rIdx := 2 }],
    spqr := spqrB3Pure }
private def stB4Pure : TRState := { stB3Pure with spqr := spqrB4Pure }

private theorem pure_eqs :
    salt1Clean 64 = salt1Pure ∧ salt2Clean 64 64 = salt2Pure ∧
    stA1Clean 64 = stA1Pure ∧ stA2Clean 64 64 = stA2Pure ∧
    msg1Clean 64 = msg1Pure ∧ msg2Clean 64 64 = msg2Pure ∧
    m1Clean 64 = m1Pure ∧ m2Clean 64 64 = m2Pure ∧
    stB3Clean 64 64 = stB3Pure ∧ stB4Clean 64 64 = stB4Pure := by
  have h1 : salt1Clean 64 = salt1Pure := by
    unfold salt1Clean salt1Pure coins1Clean; rw [stA0Clean_eq_pure]
  have hsp1 : spqrA1Clean 64 = spqrA1Pure := by
    unfold spqrA1Clean spqrA1Pure coins1Clean; rw [stA0Clean_eq_pure]
  have h2 : salt2Clean 64 64 = salt2Pure := by
    unfold salt2Clean salt2Pure coins2Clean; rw [hsp1]
  have hpqm1 : pqm1Clean 64 = pqm1Pure := by
    unfold pqm1Clean pqm1Pure coins1Clean; rw [stA0Clean_eq_pure]
  have hpqm2 : pqm2Clean 64 64 = pqm2Pure := by
    unfold pqm2Clean pqm2Pure coins2Clean; rw [hsp1]
  have ha1 : stA1Clean 64 = stA1Pure := by
    unfold stA1Clean stA1Pure coins1Clean; rw [stA0Clean_eq_pure]
  have ha2 : stA2Clean 64 64 = stA2Pure := by
    unfold stA2Clean stA2Pure coins2Clean; rw [ha1]
  have hb3 : stB3Clean 64 64 = stB3Pure := by
    unfold stB3Clean stB3Pure rkB3Clean rkB3Pure cksB3Clean cksB3Pure recvChainB3Clean
      spqrB3Clean spqrB3Pure spqrB0Clean spqrB0Pure
    rw [oClean_eq_pure, stA0Clean_eq_pure, ha2, hpqm2]
  refine ⟨h1, h2, ha1, ha2, ?_, ?_, ?_, ?_, hb3, ?_⟩
  · unfold msg1Clean msg1Pure coins1Clean; rw [stA0Clean_eq_pure, h1]
  · unfold msg2Clean msg2Pure coins2Clean; rw [ha1, h2]
  · unfold m1Clean m1Pure coins1Clean; rw [stA0Clean_eq_pure, h1]
  · unfold m2Clean m2Pure coins2Clean; rw [ha1, h2]
  · unfold stB4Clean stB4Pure spqrB4Clean spqrB4Pure spqrB3Clean spqrB3Pure spqrB0Clean spqrB0Pure
    rw [hb3, oClean_eq_pure, hpqm1, hpqm2]

private theorem shiftBothOk_localEncSig {P : DY.Bytes → Prop} {st : TRState}
    {coins salt pt : DY.Bytes}
    (hmy : ShiftBothOk P st.myIk) (hpeer : ShiftBothOk P st.peerIk)
    (hdhs : ShiftBothOk P st.dhs) (hcks : ShiftBothOk P st.cks)
    (hspqr : ShiftBothOk P st.spqr) (hcoins : ShiftBothOk P coins)
    (hsalt : ShiftBothOk P salt) (hpt : ShiftBothOk P pt) :
    ShiftBothOk P (encSig st coins salt pt).wire ∧
    ShiftBothOk P (encSig st coins salt pt).ciphertext ∧
    ShiftBothOk P (encSig st coins salt pt).mac ∧
    ShiftBothOk P (localEncMsg st coins salt pt) := by
  have hmk := shiftBothOk_trMsgKeys hsalt (shiftBothOk_kdfCk hcks).2
  have hct := shiftBothOk_sym hmk.1 hmk.2.2 hpt
  have hw := shiftBothOk_trHonestWireMsg st.ns st.pn (shiftBothOk_dhPk hdhs) hct
    (shiftBothOk_spqrSend hspqr hcoins).2.2
  have hmac := shiftBothOk_computeMac hmk.2.1 hmy hpeer hw
  exact ⟨hw, hct, hmac, shiftBothOk_concat hw hmac⟩

private theorem dhFlipKeysOk_createChain_dhPk_of_not_le {P : DY.Bytes → Prop} {rk a b : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (ha : DhFlipKeysOk P a) (hb : DhFlipKeysOk P b)
    (ha_in : P a) (hnle : ¬ (b ≤ a)) :
    DhFlipKeysOk P (createChain rk (dhPk a) b).1 ∧
    DhFlipKeysOk P (createChain rk (dhPk a) b).2 := by
  have hagr : DhFlipKeysOk P (DY.Libsignal.PQXDH.agree (dhPk a) b) := by
    unfold DY.Libsignal.PQXDH.agree; rw [x25519Key_dhPk_eq]
    simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
      DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack, hnle, ↓reduceIte]
    exact dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => ha_in, dhFlipKeysOk_dhPk.mpr hb, ha⟩
  have hprk := dhFlipKeysOk_hmac hrk hagr
  exact ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

theorem clean4_bothOk_all :
    let P := (· ∈ dhKeysClean5)
    let P6 := (· ∈ dhKeysClean6)
    ShiftBothOk P oClean.ek ∧ ShiftBothOk P oClean.ct ∧
    ShiftBothOk P (m1Clean 64) ∧ ShiftBothOk P (m2Clean 64 64) ∧
    ShiftBothOk P (randTerm 31 32) ∧ ShiftBothOk P (randTerm 38 32) ∧
    (∀ ownS, ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)
        { peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
          extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                    stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
          ownSalts := ownS, seed? := some (kdfCk (stA1Clean 64).cks).2 },
      ShiftBothOk P u) ∧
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
        ShiftBothOk P u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩, ⟨"alice", stA2Clean 64 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftBothOk P r) ∧
    (∀ ls ∈ ([⟨"bob", stB3Clean 64 64⟩, ⟨"bob", stB4Clean 64 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftBothOk P6 r) ∧
    (¬ (dhsBClean ≤ stA0Clean.dhs) →
      ∀ ls ∈ ([⟨"bob", stB3Clean 64 64⟩, ⟨"bob", stB4Clean 64 64⟩] :
          List (DY.PersistentLocalState.LocalState TRState)),
        ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk P r) := by
  intro P P6
  obtain ⟨hs1, hs2, ha1, ha2, hmg1, hmg2, hm1, hm2, hb3, hb4⟩ := pure_eqs
  have hP56 : ∀ {t : DY.Bytes}, ShiftBothOk P t → ShiftBothOk P6 t :=
    shiftBothOk_mono fun _ h => by simp [P, P6, dhKeysClean5, dhKeysClean6] at h ⊢; tauto
  have hikA : ShiftBothOk P ikASkClean := shiftBothOk_rand (by decide)
  have hikB : ShiftBothOk P ikBSkClean := shiftBothOk_rand (by decide)
  have hspkB : ShiftBothOk P spkBSkClean := shiftBothOk_rand (by decide)
  have hr22 : ShiftBothOk P (randTerm 22 32) := shiftBothOk_rand_ge18 (by decide)
  have hr23 : ShiftBothOk P (randTerm 23 32) := shiftBothOk_rand_ge18 (by decide)
  have hr24 : ShiftBothOk P (randTerm 24 32) := shiftBothOk_rand_ge18 (by decide)
  have hr31 : ShiftBothOk P (randTerm 31 32) := shiftBothOk_rand_ge18 (by decide)
  have hc1 : ShiftBothOk P (randTerm 32 64) := shiftBothOk_rand_ge18 (by decide)
  have hr38 : ShiftBothOk P (randTerm 38 32) := shiftBothOk_rand_ge18 (by decide)
  have hc2 : ShiftBothOk P (randTerm 39 64) := shiftBothOk_rand_ge18 (by decide)
  have hdhsB : ShiftBothOk P6 dhsBClean := shiftBothOk_rand_ge18 (by decide)
  have hpkSpk : ShiftBothOk P spkBPkClean := shiftBothOk_dhPk hspkB
  have hpk24 := shiftBothOk_dhPk hr24
  have hserA := shiftBothOk_serializedIk (shiftBothOk_dhPk hikA)
  have hserB : ShiftBothOk P (DY.Libsignal.PQXDH.serializedIk ikBPkClean) :=
    shiftBothOk_serializedIk (shiftBothOk_dhPk hikB)
  have hkem := shiftBothOk_kemEncap (P := P) shiftBothOk_kemPk_16 hr23
  have hkeys := shiftBothOk_pqxdhKdf (shiftBothOk_pqxdhIkm (d4 := none)
    (shiftBothOk_agree_rand hspkB hikA (by simp [P, dhKeysClean5]) (by simp [P, dhKeysClean5]))
    (shiftBothOk_agree_rand hikB hr22 (by simp [P, dhKeysClean5]) (by simp [P, dhKeysClean5]))
    (shiftBothOk_agree_rand hspkB hr22 (by simp [P, dhKeysClean5]) (by simp [P, dhKeysClean5]))
    (fun _ h => by cases h) hkem.2)
  have hrk0 : ShiftBothOk P oCleanPure.keys.rk := hkeys.1
  have hck0 : ShiftBothOk P oCleanPure.keys.ck := hkeys.2.1
  have hpqr0 : ShiftBothOk P oCleanPure.keys.pqr := hkeys.2.2
  have hchA0 := shiftBothOk_createChain_rand hrk0 hspkB hr24
    (by simp [P, dhKeysClean5]) (by simp [P, dhKeysClean5])
  have hstA0_rk : ShiftBothOk P stA0CleanPure.rk := hchA0.1
  have hstA0_cks : ShiftBothOk P stA0CleanPure.cks := hchA0.2
  have hstA0_sid : ShiftBothOk P stA0CleanPure.sid := shiftBothOk_concat hpk24 hrk0
  have hstA0_spqr : ShiftBothOk P stA0CleanPure.spqr := shiftBothOk_spqrInit hpqr0 (shiftBothOk_lit _)
  have hspqrS1 := shiftBothOk_spqrSend hstA0_spqr hc1
  have hspqrA1 : ShiftBothOk P spqrA1Pure := hspqrS1.1
  have hsalt1 : ShiftBothOk P salt1Pure := hspqrS1.2.1
  have hpqm1 : ShiftBothOk P pqm1Pure := hspqrS1.2.2
  have hstA1_cks : ShiftBothOk P stA1Pure.cks := (shiftBothOk_kdfCk hstA0_cks).1
  have hspqrS2 := shiftBothOk_spqrSend hspqrA1 hc2
  have hsalt2 : ShiftBothOk P salt2Pure := hspqrS2.2.1
  have hpqm2 : ShiftBothOk P pqm2Pure := hspqrS2.2.2
  have hstA2_cks : ShiftBothOk P stA2Pure.cks := (shiftBothOk_kdfCk hstA1_cks).1
  have hstA2_spqr : ShiftBothOk P stA2Pure.spqr := hspqrS2.1
  have henc1 := shiftBothOk_localEncSig hserA hserB hr24 hstA0_cks hstA0_spqr hc1 hsalt1 hr31
  have henc2 := shiftBothOk_localEncSig hserA hserB hr24 hstA1_cks hspqrA1 hc2 hsalt2 hr38
  have hchB3 := shiftBothOk_createChain_rand (hP56 hstA0_rk) (hP56 hr24) hdhsB
    (by simp [P6, dhKeysClean5, dhKeysClean6])
    (by show dhsBClean ∈ dhKeysClean6; simp [dhKeysClean6])
  have hspqrB3 : ShiftBothOk P spqrB3Pure :=
    shiftBothOk_spqrRecvSt (shiftBothOk_spqrInit hpqr0 (shiftBothOk_lit _)) hpqm2
  have hspqrB4 : ShiftBothOk P spqrB4Pure := shiftBothOk_spqrRecvSt hspqrB3 hpqm1
  have hselfCh := shiftBothOk_createChain_rand hstA0_rk hr24 hr24
    (by simp [P, dhKeysClean5]) (by simp [P, dhKeysClean5])
  have hsalts_ok : ∀ s ∈ [DY.Spqr.zeroKey, salt1Pure, salt2Pure], ShiftBothOk P s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> first | exact shiftBothOk_lit _ | exact hsalt1 | exact hsalt2
  refine ⟨oClean_eq_pure ▸ shiftBothOk_dhPk hr22, oClean_eq_pure ▸ hkem.1,
    hm1 ▸ henc1.2.2.2, hm2 ▸ henc2.2.2.2, hr31, hr38, ?_, ?_, ?_, ?_, ?_⟩
  · intro ownS u hu
    rw [hs1, hs2, hmg2, oClean_eq_pure, stA0Clean_eq_pure, ha1, ha2] at hu
    refine shiftBothOk_trialTerms hsalts_ok henc2.1 henc2.2.1 hserA hserB ?_ ?_ u hu
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hrk0 | exact hck0 | exact hpqr0 | exact hstA0_cks | exact hstA2_cks
              | exact (shiftBothOk_kdfCk hstA0_cks).2
    · intro sd hsd; injection hsd with hsd; subst hsd; exact (shiftBothOk_kdfCk hstA1_cks).2
  · intro ctx hctx u hu
    rw [hs1, hs2, hmg1] at hu; rw [stA0Clean_eq_pure, ha2, hmg1] at hctx
    rcases hctx with ⟨hp, hm, hex1 | hex2, hs⟩ | ⟨hex, _, hs⟩ | ⟨hp, hm, hex, hs⟩
    · refine shiftBothOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u hu
      · intro e he; rw [hex1] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          first | exact hselfCh.1 | exact hselfCh.2 | exact (shiftBothOk_kdfCk hselfCh.2).1
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (shiftBothOk_kdfCk hselfCh.2).2
    · refine shiftBothOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u hu
      · intro e he; rw [hex2] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl; exact hselfCh.2; exact (shiftBothOk_kdfCk hselfCh.2).1
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (shiftBothOk_kdfCk hselfCh.2).2
    · unfold trialTerms at hu; rw [hex, hs] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at hu
      subst hu; exact hstA2_cks
    · refine shiftBothOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserA) (hm ▸ hserB) ?_ ?_ u hu
      · intro e he; rw [hex] at he; cases he
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (shiftBothOk_kdfCk hstA0_cks).2
  · intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · rw [stA0Clean_eq_pure]
      exact shiftBothOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA0_cks hstA0_sid hstA0_spqr
        fun c hc => by dsimp only [stA0CleanPure] at hc; rw [List.mem_singleton] at hc
                       subst hc; exact ⟨hpkSpk, hck0⟩
    · rw [ha1]
      exact shiftBothOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA1_cks hstA0_sid hspqrA1
        fun c hc => by dsimp only [stA1Pure, localEncState, stA0CleanPure] at hc
                       rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩
    · rw [ha2]
      exact shiftBothOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA2_cks hstA0_sid hstA2_spqr
        fun c hc => by dsimp only [stA2Pure, stA1Pure, localEncState, stA0CleanPure] at hc
                       rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩
  · intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · rw [hb3]
      exact shiftBothOk_trStateProxyRoots _ (hP56 hserB) (hP56 hserA) hchB3.1 hdhsB hchB3.2
        (hP56 hstA0_sid) (hP56 hspqrB3) fun c hc => by
          dsimp only [stB3Pure] at hc; rw [List.mem_singleton] at hc
          subst hc; exact ⟨hP56 hpk24, hP56 hstA2_cks⟩
    · rw [hb4]
      exact shiftBothOk_trStateProxyRoots _ (hP56 hserB) (hP56 hserA) hchB3.1 hdhsB hchB3.2
        (hP56 hstA0_sid) (hP56 hspqrB4) fun c hc => by
          dsimp only [stB4Pure, stB3Pure] at hc; rw [List.mem_singleton] at hc
          subst hc; exact ⟨hP56 hpk24, hP56 hstA2_cks⟩
  · intro hnle ls hls
    have hnle' : ¬ (dhsBClean ≤ stA0CleanPure.dhs) := by rw [← stA0Clean_eq_pure]; exact hnle
    have hccB3 := dhFlipKeysOk_createChain_dhPk_of_not_le hstA0_rk.2 hr24.2
      (dhFlipKeysOk_randTerm P 45 32) (by simp [P, dhKeysClean5]) hnle'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · rw [hb3]
      exact dhFlipKeysOk_trStateProxyRoots _ hserB.2 hserA.2 hccB3.1
        (dhFlipKeysOk_randTerm P 45 32) hccB3.2 hstA0_sid.2 hspqrB3.2 fun c hc => by
          dsimp only [stB3Pure] at hc; rw [List.mem_singleton] at hc
          subst hc; exact ⟨hpk24.2, hstA2_cks.2⟩
    · rw [hb4]
      exact dhFlipKeysOk_trStateProxyRoots _ hserB.2 hserA.2 hccB3.1
        (dhFlipKeysOk_randTerm P 45 32) hccB3.2 hstA0_sid.2 hspqrB4.2 fun c hc => by
          dsimp only [stB4Pure, stB3Pure] at hc; rw [List.mem_singleton] at hc
          subst hc; exact ⟨hpk24.2, hstA2_cks.2⟩

theorem shiftBothOk_newTerms_ev3 {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∀ u ∈ [oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)),
      ShiftBothOk (· ∈ dhKeysClean5) u := by
  have h := clean4_bothOk_all
  intro u hu
  rw [bobTrials_c2_eq hp] at hu
  simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | ht
  · exact h.1
  · exact h.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.2.2.1 [spqrKeyC2TrialClean] u ht

theorem shiftBothOk_newTerms_c1 {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ∀ u ∈ m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)),
      ShiftBothOk (· ∈ dhKeysClean5) u := by
  have h := clean4_bothOk_all
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hspk_ne :
      gamma interp S (gClean g) oClean.spk ≠ gamma interp S (gClean g) (msg1Clean 64).ratchetKey := by
    rw [show gamma interp S (gClean g) oClean.spk = dagBytes 33 from hb.spkBPk.1,
        show gamma interp S (gClean g) (msg1Clean 64).ratchetKey = dagBytes 73 from hb.dhsAPk.1]
    decide +kernel
  have hcases := whisperTrials_c1_cases hp hspk_ne havail hsk
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hmem
  · exact h.2.2.1
  · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hmem
    refine h.2.2.2.2.2.2.2.1 ctx ?_ u hu_ctx
    rcases hcases ctx hctx with ⟨a, b, c, d, _⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d, _⟩
    · exact Or.inl ⟨a, b, c, d⟩
    · exact Or.inr (Or.inl ⟨a, b, c⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d⟩)

/-! ## 2. Direct `SafeMemoReal → ExtraLeavesDisjoint ∧ DhKeysDisjoint` Bridge -/

@[expose] def forceCandList : List CandEntry → (List CandEntry → Bool) → Bool
  | [], k => k []
  | c :: rest, k =>
    forceListBV8 c.bytes fun bs =>
    forceCandList rest fun rest' => k ({ c with bytes := bs } :: rest')

theorem forceCandList_eq :
    ∀ (xs : List CandEntry) (k : List CandEntry → Bool), forceCandList xs k = k xs
  | [], _ => rfl
  | c :: rest, k => by unfold forceCandList; rw [forceListBV8_eq, forceCandList_eq]

private def pkCands6 : List CandEntry :=
  [mkAi 13 lit_ikAPk, mkAi 14 lit_ikBPk, mkAi 15 lit_spkBPk,
   mkAi 16 lit_ekPk, mkAi 17 lit_dhsAPk, mkAi 18 lit_dhsBPk]

private theorem cert_clean4_pk_uniq_forced :
    (forceCandList cleanMasterCsLit fun ms =>
      pkCands6.all fun p =>
        (p.bytes.length == 32) &&
        (!(p.bytes.drop 30 == [0x01#8, 0x00#8])) &&
        (ms.all fun c => (c.bytes != p.bytes) || (c.shapeTag == p.shapeTag)) &&
        (ms.any fun c => (c.bytes == p.bytes) && c.ai) &&
        (pkCands6.all fun q => (q.shapeTag == p.shapeTag) || (q.bytes != p.bytes))) = true := by
  rfl_kernel

private theorem cert_clean4_pk_uniq :
    ∀ p ∈ pkCands6,
      p.bytes.length = 32 ∧
      ¬ ([0x01#8, 0x00#8] <:+ p.bytes) ∧
      (∀ c ∈ cleanMasterCsLit, c.bytes = p.bytes → c.shapeTag = p.shapeTag) ∧
      (∃ c ∈ cleanMasterCsLit, c.bytes = p.bytes ∧ c.ai = true) ∧
      (∀ q ∈ pkCands6, q.bytes = p.bytes → q.shapeTag = p.shapeTag) := by
  have h := cert_clean4_pk_uniq_forced
  rw [forceCandList_eq] at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    List.any_eq_true] at h
  intro p hp
  obtain ⟨⟨⟨⟨hlen, hdrop⟩, hall⟩, ⟨c, hc, hcb, hai⟩⟩, hpair⟩ := h p hp
  refine ⟨hlen, fun hsuf => ?_, fun c' hc' hcb' => ?_, ⟨c, hc, hcb, hai⟩, fun q hq hqb => ?_⟩
  · obtain ⟨_, hd⟩ := suffix_drop_eq hsuf
    rw [hlen] at hd
    have hf := eq_false_of_not_eq_true hdrop
    rw [beq_eq_false_iff_ne] at hf; exact hf hd
  · rcases hall c' hc' with hne | heq; exact absurd hcb' hne; exact heq
  · rcases hpair q hq with heq | hne; exact heq; exact absurd hqb hne

private theorem gamma_concatPrefixes_append {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      gamma interp S0 g (_root_.Comparse.concatPrefixes ps tail) =
        (ps.flatMap (gamma interp S0 g)) ++ gamma interp S0 g tail
  | [], tail => by rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]; simp
  | p :: ps, tail => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons,
        gamma_concat, gamma_concatPrefixes_append ps tail, List.flatMap_cons, List.append_assoc]

private theorem suffix_0100_of_stateAnchorPair {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost}
    {ls : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hlast : ls.state.recv.getLast? = some cLast) (hr : 1 ≤ cLast.rIdx) :
    [0x01#8, 0x00#8] <:+
      (gamma interp S0 g (stateAnchorPair ls).1 ++ gamma interp S0 g (stateAnchorPair ls).2) := by
  have hanch : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair; rw [hlast]
  rw [hanch]; unfold recvTailTerm
  rw [gamma_concatPrefixes_append, List.flatMap_append]
  have hempty : gamma interp S0 g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] := by
    change gamma interp S0 g (DY.Literal.literalToBytes ByteArray.empty) = []
    rw [gamma_literalToBytes_eq]; rfl
  rw [hempty, List.append_nil]
  obtain ⟨mid, hmid⟩ := slowNat_pos_split (cLast.rIdx - 1)
  have hne : cLast.rIdx = (cLast.rIdx - 1) + 1 := by omega
  have h01 : [0x01#8, 0x00#8] <:+
      (((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize
        cLast.rIdx).flatMap (gamma interp S0 g)) := by
    rw [hne, hmid, List.flatMap_append]
    have htail : ([litByte 1, litByte 0] : List DY.Bytes).flatMap (gamma interp S0 g) =
        [0x01#8, 0x00#8] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, gamma_litByte_eq]; rfl
    rw [htail]; exact List.suffix_append _ _
  exact List.IsSuffix.trans h01 (List.IsSuffix.trans (List.suffix_append _ _) (List.suffix_append _ _))

private theorem dhMap_clean6 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    {dhKeys : List DY.Bytes} (hsub : ∀ s ∈ dhKeys, s ∈ dhKeysClean6) :
    ∀ s ∈ dhKeys, ∃ p ∈ pkCands6,
      p.shapeTag ≠ 0 ∧
      gamma interp S (gClean g) (dhPk s) = p.bytes ∧
      (gamma' interp S (gClean g) (dhPk s)).shape = cleanShapeFn interp S g p.shapeTag := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hsh := cleanShapeFn_dhPk_eq interp S g
  have hlenA : (gamma interp S (gClean g) ikASkClean).length = 32 := by rw [hb.ikASk.1]; decide +kernel
  have hlenB : (gamma interp S (gClean g) ikBSkClean).length = 32 := by rw [hb.ikBSk.1]; decide +kernel
  have hlenS : (gamma interp S (gClean g) spkBSkClean).length = 32 := by rw [hb.spkBSk.1]; decide +kernel
  have hlen22 : (gamma interp S (gClean g) (randTerm 22 32)).length = 32 := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; change (dagBytes 67).length = 32; decide +kernel
  have hlen24 : (gamma interp S (gClean g) (randTerm 24 32)).length = 32 := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; change (dagBytes 72).length = 32; decide +kernel
  have hlen45 : (gamma interp S (gClean g) dhsBClean).length = 32 := by rw [hb.dhsBSk.1]; decide +kernel
  intro s hs
  have hs6 := hsub s hs
  simp only [dhKeysClean6, dhKeysClean5, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hs6
  rcases hs6 with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkAi 13 lit_ikAPk, by simp [pkCands6], by decide, ?_, hsh.1.symm⟩
    rw [gamma_dhPk_real S (gClean g) hReal hlenA, hb.ikASk.1]; exact cert_ikAPk
  · refine ⟨mkAi 14 lit_ikBPk, by simp [pkCands6], by decide, ?_, hsh.2.1.symm⟩
    rw [gamma_dhPk_real S (gClean g) hReal hlenB, hb.ikBSk.1]; exact cert_ikBPk
  · refine ⟨mkAi 15 lit_spkBPk, by simp [pkCands6], by decide, ?_, hsh.2.2.1.symm⟩
    rw [gamma_dhPk_real S (gClean g) hReal hlenS, hb.spkBSk.1]; exact cert_spkBPk
  · refine ⟨mkAi 16 lit_ekPk, by simp [pkCands6], by decide, ?_, hsh.2.2.2.1.symm⟩
    rw [gamma_dhPk_real S (gClean g) hReal hlen22,
        gamma_randTerm_nz interp S (gClean g) (by decide)]; exact cert_ekPk
  · refine ⟨mkAi 17 lit_dhsAPk, by simp [pkCands6], by decide, ?_, hsh.2.2.2.2.1.symm⟩
    rw [gamma_dhPk_real S (gClean g) hReal hlen24,
        gamma_randTerm_nz interp S (gClean g) (by decide)]; exact cert_dhsAPk
  · refine ⟨mkAi 18 lit_dhsBPk, by simp [pkCands6], by decide, ?_, hsh.2.2.2.2.2.symm⟩
    rw [gamma_dhPk_real S (gClean g) hReal hlen45, hb.dhsBSk.1]; exact cert_dhsBPk

theorem extraAndDhDisjoint_of_safeMemoReal
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 dhKeys : List DY.Bytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hDisj : shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]] extraLeaves = true)
    (hLen8 : extraLeaves.all (fun e => decide (8 ≤ e.2.2.length)) = true)
    (hPref : ∀ t ∈ prefixTerms r tr0 vis0,
      SafeMemoReal interp S (gClean g) cleanPts (cleanShapeFn interp S g) cleanMasterCs t)
    (hNew : ∀ t ∈ newTerms0,
      SafeMemoReal interp S (gClean g) cleanPts (cleanShapeFn interp S g) cleanMasterCs t)
    (hStsAnchor : ∀ ls ∈ storedStates r tr0,
      ∃ cLast, ls.state.recv.getLast? = some cLast ∧ 1 ≤ cLast.rIdx)
    (hDhSub : ∀ s ∈ dhKeys, s ∈ dhKeysClean6) :
    ExtraLeavesDisjoint interp r S (gClean g) tr0 vis0 newTerms0 extraLeaves ∧
    DhKeysDisjoint interp r S (gClean g) tr0 vis0 newTerms0 extraLeaves dhKeys := by
  have hDhMap := dhMap_clean6 hc hReal hSpqr hp hsetup hDhSub
  unfold shiftExtraLeavesDisjointBool at hDisj
  simp only [Bool.and_eq_true, List.all_eq_true] at hDisj hLen8
  obtain ⟨⟨⟨⟨hExCs, hExAnc⟩, hExPair⟩, hExLit⟩, hCsInj⟩ := hDisj
  have hExGe8 : ∀ e ∈ extraLeaves, 8 ≤ e.2.2.length := fun e he => of_decide_eq_true (hLen8 e he)
  have hExNo0100 : ∀ e ∈ extraLeaves, ¬ ([0x01#8, 0x00#8] <:+ e.2.2) := by
    intro e he hsub
    have h1 := eq_false_of_not_eq_true (hExAnc e he [0x01#8, 0x00#8] List.mem_cons_self)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h1; exact h1 hdrop
  have hSafeDisj : ∀ {t : DY.Bytes},
      SafeMemoReal interp S (gClean g) cleanPts (cleanShapeFn interp S g) cleanMasterCs t →
      ∀ y ∈ (gamma' interp S (gClean g) t).memo, ∀ e ∈ extraLeaves, e.2.2 ≠ y.2.2 := by
    intro t ht y hy e he heq
    rcases ht y hy with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨c, hc_m, hcov⟩
    · have := hExGe8 e he; rw [heq] at this; omega
    · have := hExGe8 e he; rw [heq] at this; omega
    · exact hExNo0100 e he (heq ▸ hsfx)
    · rw [cleanMasterCs_eq_lit] at hc_m
      exact bne_iff_ne.mp (hExCs e he c hc_m) (heq.trans hcov.1.symm)
  have hCandDisj : ∀ {c : CandEntry}, c ∈ cleanMasterCsLit → c.ai = true →
      (∀ e ∈ extraLeaves, ¬ (e.2.2 <:+ c.bytes)) ∧
      (∀ ls ∈ storedStates r tr0,
        ¬ ((gamma interp S (gClean g) (stateAnchorPair ls).1 ++
            gamma interp S (gClean g) (stateAnchorPair ls).2) <:+ c.bytes)) ∧
      c.bytes.length ≠ 1 ∧ (∀ lb ∈ shiftPqxdhSerNameBytes, c.bytes ≠ lb) := by
    intro c hc_m hai
    have h1 := hCsInj c hc_m
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_,
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
    · have h2 := eq_false_of_not_eq_true (h1.1.1.1 e he)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2; exact h2 hdrop
    · obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
      have h01 := List.IsSuffix.trans
        (suffix_0100_of_stateAnchorPair (interp := interp) (S0 := S) (g := gClean g) hlast hr) hsub
      have h2 := eq_false_of_not_eq_true (h1.1.1.2 [0x01#8, 0x00#8] List.mem_cons_self)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq h01
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2; exact h2 hdrop
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro e he y hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref; exact hSafeDisj (hPref t ht) y hmy e he
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new; exact hSafeDisj (hNew t ht) y hmy e he
  · intro e he ls hls hsub
    obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
    exact hExNo0100 e he (List.IsSuffix.trans
      (suffix_0100_of_stateAnchorPair (interp := interp) (S0 := S) (g := gClean g) hlast hr) hsub)
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := hExPair e₁ he₁ e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      have hf := eq_false_of_not_eq_true h
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at hf; exact absurd hdrop hf
  · intro e he; have h1 := hExLit e he
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
  · intro y hy hinj
    obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    have hcand : ∃ c ∈ cleanMasterCsLit, c.bytes = y.2.2 ∧ c.ai = true := by
      rcases hNew t ht y hmy with ⟨hpt_mem, _⟩ | ⟨hnai, _⟩ | ⟨c, hc_m, hcov⟩
      · obtain ⟨hgam_y, _⟩ := memo_entry_inv interp S (gClean g) t y.1 y.2.1 y.2.2 hmy
        simp only [cleanPts, List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
        rcases hpt_mem with h31 | h38
        · refine ⟨mkPt 11 bs_pt1, by simp [cleanMasterCsLit, csRands], ?_, rfl⟩
          rw [hgam_y, h31, gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
        · refine ⟨mkPt 12 bs_pt2, by simp [cleanMasterCsLit, csRands], ?_, rfl⟩
          rw [hgam_y, h38, gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
      · rw [hinj] at hnai; cases hnai
      · rw [cleanMasterCs_eq_lit] at hc_m; exact ⟨c, hc_m, hcov.1, hcov.2.1 hinj⟩
    obtain ⟨c, hc_m, hcb, hai⟩ := hcand; rw [← hcb]; exact hCandDisj hc_m hai
  · intro s hs y hy hbytes
    obtain ⟨p, hp_mem, htag_nz, hγ, hsh⟩ := hDhMap s hs
    obtain ⟨hlen, hno0100, huniq, _, _⟩ := cert_clean4_pk_uniq p hp_mem
    have hy_safe : Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.SafeEntryReal
        cleanPts (cleanShapeFn interp S g) cleanMasterCs y := by
      rw [List.flatMap_append] at hy
      rcases List.mem_append.mp hy with hy_pref | hy_new
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref; exact hPref t ht y hmy
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new; exact hNew t ht y hmy
    rcases hy_safe with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨c, hc_m, hcov⟩
    · rw [← hbytes, hγ, hlen] at hlt; omega
    · rw [← hbytes, hγ, hlen] at hlt; omega
    · rw [← hbytes, hγ] at hsfx; exact absurd hsfx hno0100
    · rw [cleanMasterCs_eq_lit] at hc_m
      have hteq : c.shapeTag = p.shapeTag := huniq c hc_m (hcov.1.trans (hbytes.symm.trans hγ))
      exact hsh.trans (hteq ▸ hcov.2.2.1 (hteq ▸ htag_nz)).symm
  · intro s₁ hs₁ s₂ hs₂ hbytes
    obtain ⟨p₁, hp₁, _, hγ₁, hsh₁⟩ := hDhMap s₁ hs₁
    obtain ⟨p₂, hp₂, _, hγ₂, hsh₂⟩ := hDhMap s₂ hs₂
    have hteq : p₂.shapeTag = p₁.shapeTag :=
      (cert_clean4_pk_uniq p₁ hp₁).2.2.2.2 p₂ hp₂ (hγ₂.symm.trans (hbytes.symm.trans hγ₁))
    exact hsh₁.trans (hteq ▸ hsh₂.symm)
  · intro s hs
    obtain ⟨p, hp_mem, _, hγ, _⟩ := hDhMap s hs
    obtain ⟨_, _, _, ⟨c, hc_m, hcb, hai⟩, _⟩ := cert_clean4_pk_uniq p hp_mem
    rw [hγ, ← hcb]; exact hCandDisj hc_m hai

private theorem clean_states_anchor {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
           ls = ⟨"bob", stB4Clean 64 64⟩) :
    ∃ cLast, ls.state.recv.getLast? = some cLast ∧ 1 ≤ cLast.rIdx := by
  rcases hls with rfl | rfl | rfl | rfl | rfl
  · exact ⟨{ ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 }, rfl, by decide⟩
  · exact ⟨{ ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 }, rfl, by decide⟩
  · exact ⟨{ ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 }, rfl, by decide⟩
  · exact ⟨recvChainB3Clean 64 64, rfl, by decide⟩
  · exact ⟨recvChainB3Clean 64 64, rfl, by decide⟩

theorem extraAndDhDisjoint_clean4_call3
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hDisj : shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]] extraLeaves = true)
    (hLen8 : extraLeaves.all (fun e => decide (8 ≤ e.2.2.length)) = true) :
    ExtraLeavesDisjoint interp r S (gClean g) (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (runTrace r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩
          (msg2Clean 64 64)).flatMap
          (trialTerms (honestSaltsOf r (ss3Clean 64 64)) (msg2Clean 64 64))) extraLeaves ∧
    DhKeysDisjoint interp r S (gClean g) (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (runTrace r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩
          (msg2Clean 64 64)).flatMap
          (trialTerms (honestSaltsOf r (ss3Clean 64 64)) (msg2Clean 64 64)))
      extraLeaves dhKeysClean5 := by
  obtain ⟨hPref, hNew⟩ := safeMemoReal_c2_clean_bundle hc hReal hSpqr hp hsetup
  refine extraAndDhDisjoint_of_safeMemoReal hc hReal hSpqr hp hsetup hDisj hLen8 hPref hNew ?_
    (fun s hs => List.mem_append_left _ hs)
  intro ls hls
  rw [runTrace_ss3Clean hp, storedStates_eq_of_parties hp.ha hp.hb hp.hopk,
      storedStates_tr3Clean_eq] at hls
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl
  · exact clean_states_anchor (Or.inl rfl)
  · exact clean_states_anchor (Or.inr (Or.inl rfl))
  · exact clean_states_anchor (Or.inr (Or.inr (Or.inl rfl)))

theorem extraAndDhDisjoint_clean4_c1
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis : List VisEntry} {extraLeaves : List (Nat × Nat × HwBytes)}
    {dhKeys : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hDisj : shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]] extraLeaves = true)
    (hLen8 : extraLeaves.all (fun e => decide (8 ≤ e.2.2.length)) = true)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2)
    (hDhSub : ∀ s ∈ dhKeys, s ∈ dhKeysClean6) :
    ExtraLeavesDisjoint interp r S (gClean g) tr vis
      (m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)))
      extraLeaves ∧
    DhKeysDisjoint interp r S (gClean g) tr vis
      (m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)))
      extraLeaves dhKeys := by
  obtain ⟨hPref, hNew⟩ :=
    safeMemoReal_c1_clean_bundle hc hReal hSpqr hp hsetup hpt hsend hst hsec_eq havail hsk
  refine extraAndDhDisjoint_of_safeMemoReal hc hReal hSpqr hp hsetup hDisj hLen8 hPref hNew ?_ hDhSub
  intro ls hls
  rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk] at hls
  exact clean_states_anchor (hst ls hls)

/-! ## 3. Shared Trace-Lookup & Ratchet-Key Injectivity Helpers -/

private theorem pqSt_append_ne {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (i : Nat)
    (hnone : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (hne : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none) :
    ((tr.append e).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
  by_cases hi : i < tr.length
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt tr e hi]; exact hnone
  · by_cases heq : i = tr.length
    · rw [at?_append_eq_of_eq tr e heq]; exact hne
    · exact Symbolic.Swarm.CREF.at?_ge_length (tr.append e) (by rw [length_append_entry]; omega)

private theorem pqSt_localEncTr_none (tr : ExecTrace) (me : DY.Participant)
    (stIdx cl : Nat) (st : TRState) (pqSalt : DY.Bytes) (i : Nat)
    (hnone : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none) :
    ((localEncTr tr me stIdx cl st pqSalt).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
  unfold localEncTr
  exact pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
    (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
      (pqSt_append_ne _ _ i hnone rfl) rfl) rfl) rfl) rfl) rfl) rfl

theorem noPostPqSt_tr3Clean (cl1 cl2 : Nat) (i : Nat) (hi : 22 ≤ i) :
    (tr3Clean cl1 cl2).getLocalStateAt PQXDHState i = none := by
  have h0 : ((setupTrace r0).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none :=
    Symbolic.Swarm.CREF.at?_ge_length _ (by rw [setupTrace_r0_len]; exact hi)
  have h1 : (tr1Clean.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr1Clean localAliceStartTr
    exact pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
      (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
        (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i h0 rfl) rfl)
          rfl) rfl) rfl) rfl) rfl) rfl) rfl
  have h3 : ((tr3Clean cl1 cl2).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none :=
    pqSt_localEncTr_none _ _ _ _ _ _ i (pqSt_localEncTr_none _ _ _ _ _ _ i h1)
  unfold DY.ExecTrace.getLocalStateAt; rw [h3]; rfl

theorem noPostPqSt_tr4Clean (cl1 cl2 : Nat) (i : Nat) (hi : 22 ≤ i) :
    (tr4Clean cl1 cl2).getLocalStateAt PQXDHState i = none := by
  have h3 : ((tr3Clean cl1 cl2).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    have h := noPostPqSt_tr3Clean cl1 cl2 i hi
    unfold DY.ExecTrace.getLocalStateAt at h
    cases hq : ((tr3Clean cl1 cl2).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rfl
    | some _ => rw [hq] at h; cases h
  have h4 : ((tr4Clean cl1 cl2).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr4Clean; dsimp only
    exact pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
      (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
        (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
          (pqSt_append_ne _ _ i h3 rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl
  unfold DY.ExecTrace.getLocalStateAt; rw [h4]; rfl

theorem noPostPqSt_tr5Clean (cl1 cl2 : Nat) (i : Nat) (hi : 22 ≤ i) :
    (tr5Clean cl1 cl2).getLocalStateAt PQXDHState i = none := by
  have h4 : ((tr4Clean cl1 cl2).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    have h := noPostPqSt_tr4Clean cl1 cl2 i hi
    unfold DY.ExecTrace.getLocalStateAt at h
    cases hq : ((tr4Clean cl1 cl2).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rfl
    | some _ => rw [hq] at h; cases h
  have h5 : ((tr5Clean cl1 cl2).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr5Clean; dsimp only
    exact pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
      (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i h4 rfl) rfl) rfl) rfl) rfl
  unfold DY.ExecTrace.getLocalStateAt; rw [h5]; rfl

theorem tr3Clean_net_25_26_44 :
    (tr3Clean 64 64).getMessageSentAt 25 = some oClean.ek ∧
    (tr3Clean 64 64).getMessageSentAt 26 = some oClean.ct ∧
    (tr3Clean 64 64).getMessageSentAt 44 = some (m2Clean 64 64) := by
  have liftEnc : ∀ {tr : ExecTrace} {me : DY.Participant} {stIdx cl : Nat}
      {st : TRState} {pqSalt : DY.Bytes} {i : Nat} {e : DY.Network.ExecEntryT},
      (tr.at? i : Option DY.Network.ExecEntryT) = some e →
      ((localEncTr tr me stIdx cl st pqSalt).at? i : Option DY.Network.ExecEntryT) = some e := by
    intro tr me stIdx cl st pqSalt i e h; unfold localEncTr
    exact at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
        (at?_append_of_some_loc h))))))
  have hat25_1 : (tr1Clean.at? 25 : Option DY.Network.ExecEntryT) =
      some (Symbolic.Swarm.COMPOSED.CompTrace.NetE oClean.ek) := by
    unfold tr1Clean localAliceStartTr
    refine at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc (at?_append_of_some_loc ?_))))
    exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
  have hat26_1 : (tr1Clean.at? 26 : Option DY.Network.ExecEntryT) =
      some (Symbolic.Swarm.COMPOSED.CompTrace.NetE oClean.ct) := by
    unfold tr1Clean localAliceStartTr
    refine at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc ?_)))
    exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [DY.Trace.getMessageSentAt_eq_1]; unfold tr3Clean tr2Clean; rw [liftEnc (liftEnc hat25_1)]
  · rw [DY.Trace.getMessageSentAt_eq_1]; unfold tr3Clean tr2Clean; rw [liftEnc (liftEnc hat26_1)]
  · rw [DY.Trace.getMessageSentAt_eq_1]
    have h44 : 44 = (tr2Clean 64).length + 6 := by rw [tr2Clean_len]
    have h39 : 39 = (tr2Clean 64).length + 1 := by rw [tr2Clean_len]
    have h38 : 38 = (tr2Clean 64).length := (tr2Clean_len 64).symm
    rw [h44]; unfold tr3Clean m2Clean coins2Clean; rw [h39, h38]; unfold localEncTr
    rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]), proj_inj_netE]

theorem rk_inj_c1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ∀ rk ∈ storedRatchetKeys r tr (msg1Clean 64),
      gamma interp S (gClean g) rk = gamma interp S (gClean g) (msg1Clean 64).ratchetKey →
      rk = (msg1Clean 64).ratchetKey := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hγ_spk : gamma interp S (gClean g) oClean.spk = dagBytes 33 := hb.spkBPk.1
  have hγ_dhs : gamma interp S (gClean g) (dhPk stA0Clean.dhs) = dagBytes 73 := hb.dhsAPk.1
  have hmsg_rk : (msg1Clean 64).ratchetKey = dhPk stA0Clean.dhs := rfl
  intro rk hrk_mem hγ_eq
  rw [storedRatchetKeys_eq_of_parties hp.ha hp.hb hp.hopk] at hrk_mem
  unfold storedRatchetKeys at hrk_mem
  rcases List.mem_append.mp hrk_mem with hrk_av | hrk_sk
  · obtain ⟨st, hst_mem, hrk_recv⟩ := List.mem_flatMap.mp hrk_av
    rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
    · simp only [stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stA1Clean, localEncState, stA0Clean, localAliceStartState, List.map_cons, List.map_nil,
        List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stA2Clean, stA1Clean, localEncState, stA0Clean, localAliceStartState, List.map_cons,
        List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      exact hrk_recv.trans hmsg_rk.symm
    · simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      exact hrk_recv.trans hmsg_rk.symm
  · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hrk_sk
    cases hev : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi_eq; cases hi_eq
    | some ev =>
      rw [hev] at hi_eq
      cases ev with
      | SkippedKeyStored s pk n seed rIdx srcIdx =>
        dsimp only at hi_eq
        split at hi_eq
        · injection hi_eq with hrk_pk
          have ⟨hpk, _, _⟩ := hsk i (List.mem_range.mp hi_mem) s pk n seed rIdx srcIdx hev
          exact hrk_pk.symm.trans (hpk.trans hmsg_rk.symm)
        · cases hi_eq
      | _ => cases hi_eq

end BugInjection.Proofs.Binary.NodesClean4Helper
