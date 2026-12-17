/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4PrefixAux -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.AuxA
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Inv0to2
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.TR.Leaks
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQLeak
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.Nonvacuity
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Shared Real-Primitive Trace-Peeling & Bob-Leak Inversion Kit

Consolidates the shared real-primitive disproof infrastructure used by
`Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof` and
`Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof`:

1. Real-primitive label, HKDF, `createChain`, and Kyber-1024 decapsulation bridges.
2. `OnlyBobPq` (derived directly from `PkiUnchanged`) and `NoThreatOrAliceDoneExcept`
   preservation across setup, network, `aliceStart`, `messageEncrypt`, and `bobStart`.
3. Call-0 `aliceStart` + Kyber entropy pinning (`peel_init_aliceStart`), `NoPartyState "bob"`
   decrypt refutation, and Call-2/3 `bobStart` witness + `SpqrInv` ciphertext pinning
   (`bobStart_witness_pin`).
4. Unified `BobLeakInv`, exhaustive 7-constructor `.env (.leak "bob" k)` inversion
   (`bob_leak_forces_spqr`), and double-leak contradiction (`bob_double_leak_contradiction`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.NaturalRealCommon.RealPeelKit

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace ExecTraceTypes Participant Trace TraceEntryHas Traceful)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (AliceHandshakeOut KeyKind PQXDHEvent PQXDHState)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction)
open DY.Libsignal.TripleRatchet
  (RecvChain TREvent TRSignalMsg TRState createChain findRecvChain isCurrentSnapshot
   isSkippedChainCurrent messageDecrypt messageDecryptSkipped receiverKeyUsedB)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch Ghost GhostAndSemMatchSetup GhostWF
   MatchesEventsAt Move OpaqueSymbolSemantics OutputsMatch PreKeyFields ProtocolSetup
   ReadsFaithfully RunMatches RunRejected Step StepsWF VisEntry bobOpkPk bobVis clamp
   exposures gamma kyberCoinEntries kyberDecapsBytes kyberKey nextBundleIds ofByteArray
   parsePreKeyWire randTerm received receivedPlaintext rngEntry runSteps runWrapped
   secretBytes setupSecret setupTrace stepView)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberSk)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (aliceVis_iniAliceStartTr getEventAt_pq_iniAliceStartTr iniAliceStartTr)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (pqxdhLabelBytes utf8HwBytes whisperRatchetBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hkdfBlock1Fast hkdfBlock2Fast hmacSha256Fast hmacSha256Fast_eq_real interp_x25519Dh_real
   x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (NoPartyState NoSkippedKeyStored PQEvEntry PkiUnchanged exposures_kind_leak pki_pin_reg
   pki_pin_st split_vis_recv_rng step_next_bobStart step_ok_decrypt step_ok_decryptSkipped
   t1_t2_t3_t4_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
  (clamp_length step_next_exposeKey step_next_exposeSpqr stepsWF_append_right)
open Symbolic.Proofs.Swarm.UA.BI.Step (next_network)
open Symbolic.Proofs.Swarm.UA.XlateSteps
  (aliceStart_ok_trOfOut run_bind_pure_snd stepIn_next)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (logEvent_snd_eq setupPublic_6_bridge storeLocalState_tr_snd_eq)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB pqskB spkB t4)
open Symbolic.Swarm.COMPOSED.CompInv (spqrInv_of_reachable)
open Symbolic.Swarm.COMPOSED.CompTrace
  (NetE PQEvE PQXDHStEntry Preserves RndE TREntry TREvE TRStE aliceOut
   at?_append_cases eventLoggedAt_here eventLoggedAt_mono getLocalState_pq_fst
   getLocalState_pq_snd proj_inj_eq run_bind_fst run_bind_snd)
open Symbolic.Swarm.CREF
  (BobStartOk StOpt aliceStartTrOfOut aliceStart_next_cases b5_aliceStart_next
   bks_getEventAt_of_le bks_stored_of_getLocalState bobStartPreSkipTr bobStartTr
   exposures_aliceStartTrOfOut length_iniAliceStartTr rpkT_bobStart_inv
   rpkT_getMessageSentAt_of_at?)
open Symbolic.Swarm.CREF.CliPure (newRandoms_bobStartTr receivedPlaintext_bobStartTr)
open Symbolic.Swarm.CREF.TR
  (AppendsOnlyExposure Runs compromise_vis createChainKeyBytes dhAgreeBytes ekBytes
   exposeKey_next_eq exposeSpqr_appendsOnlyExposure exposeSpqr_next_eq gamma_agree
   gamma_createChain_snd gamma_hkdfBlock1 gamma_hmac gamma_rand gamma_setupSecret
   gamma_whisperRatchet getLocalState_fst_of_appendsOnlyExposure getLocalState_snd
   hkdfBlock1Bytes hkdfBlock2Bytes isCurrentSnapshot_of_appendsOnlyExposure
   setupSecret_eq visOf_exposeKey_ckr visOf_exposeKey_cks visOf_exposeKey_dhs
   visOf_exposeKey_rk visOf_exposeSpqr)
open Symbolic.Swarm.CREF.TR.RecvDec (at?_eq_none_of_le getEventAt_append_non_entry)

/-! ## 1. Label, HKDF, `createChain`, and Kyber Decapsulation Bridges -/

theorem ofByteArray_toUTF8_eq (s : String) :
    ofByteArray s.toUTF8 = utf8HwBytes s := by
  unfold ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

theorem tr_pqxdhLabelBytes_eq :
    Symbolic.Swarm.CREF.TR.pqxdhLabelBytes = pqxdhLabelBytes :=
  ofByteArray_toUTF8_eq "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"

theorem tr_whisperRatchetBytes_eq :
    Symbolic.Swarm.CREF.TR.whisperRatchetBytes = whisperRatchetBytes :=
  ofByteArray_toUTF8_eq "WhisperRatchet"

theorem hkdfBlock1Bytes_eq_fast {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (prk info : HwBytes) :
    hkdfBlock1Bytes (sha256CompressFunction interp) prk info = hkdfBlock1Fast prk info := by
  unfold hkdfBlock1Bytes hkdfBlock1Fast
  exact hmacSha256Fast_eq_real hReal _ _

theorem hkdfBlock2Bytes_eq_fast {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (prk info : HwBytes) :
    hkdfBlock2Bytes (sha256CompressFunction interp) prk info = hkdfBlock2Fast prk info := by
  unfold hkdfBlock2Bytes hkdfBlock2Fast
  rw [forceListBV8_eq, hkdfBlock1Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal]

theorem gamma_createChain_fst_real {interp : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes)
    (hOur : (gamma interp S g ourSk).length = 32)
    (hTheir : (gamma interp S g theirPk).length = 32) :
    gamma interp S g (createChain rk theirPk ourSk).1 =
      hkdfBlock1Fast
        (hmacSha256Fast (gamma interp S g rk)
          (x25519DhBytesFast (gamma interp S g ourSk) (gamma interp S g theirPk)))
        whisperRatchetBytes := by
  unfold createChain DY.Libsignal.TripleRatchet.kdfRk
  dsimp only
  rw [gamma_hkdfBlock1, hkdfBlock1Bytes_eq_fast hReal, gamma_hmac,
    hmacSha256Fast_eq_real hReal, gamma_agree interp hEq,
    interp_x25519Dh_real hReal hOur hTheir, gamma_whisperRatchet,
    tr_whisperRatchetBytes_eq]

theorem gamma_createChain_snd_real {interp : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes)
    (hOur : (gamma interp S g ourSk).length = 32)
    (hTheir : (gamma interp S g theirPk).length = 32) :
    gamma interp S g (createChain rk theirPk ourSk).2 =
      hkdfBlock2Fast
        (hmacSha256Fast (gamma interp S g rk)
          (x25519DhBytesFast (gamma interp S g ourSk) (gamma interp S g theirPk)))
        whisperRatchetBytes := by
  rw [gamma_createChain_snd interp hEq]
  unfold createChainKeyBytes dhAgreeBytes
  rw [hkdfBlock2Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal,
    interp_x25519Dh_real hReal hOur hTheir, tr_whisperRatchetBytes_eq]

theorem kyberDecaps_compKyberCt_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {ct ss : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hsk : r.kyberSecB.drop 1 = compKyberSk)
    (hct_len : ct.length = 1568)
    (hdec_eq : CryptoGames.MLKEM.kyber1024Decaps compKyberSk ct = ss) :
    (kyberDecapsBytes interp r ct).getD [] = ss := by
  have hsk_len : (r.kyberSecB.drop 1).length = 3168 := by
    rw [hsk]; decide +kernel
  let skV : List.Vector (BitVec 8) 3168 := ⟨r.kyberSecB.drop 1, hsk_len⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨ct, hct_len⟩
  have hdec := hReal.2.2.2.2.2.2 skV ctV
  change interp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol [r.kyberSecB.drop 1, ct] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec
  have hdec_vec : (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList = ss := by
    change CryptoGames.MLKEM.kyber1024Decaps (r.kyberSecB.drop 1) ct = ss
    rw [hsk]; exact hdec_eq
  unfold kyberDecapsBytes
  rw [hdec, hdec_vec]
  rfl

/-! ## 2. `OnlyBobPq` and `NoThreatOrAliceDoneExcept` -/

@[expose] def OnlyBobPq (r : ProtocolSetup) (tr : ExecTrace) : Prop :=
  ∀ idx st, (tr.at? idx : Option PQXDHStEntry) = some ⟨⟨"bob", st⟩⟩ →
    st = { kind := .identity, sk := setupSecret r 1 } ∨
    st = { kind := .signedPrekey, sk := setupSecret r 2 } ∨
    st = { kind := .pqPrekey, sk := setupSecret r 4 }

theorem onlyBobPq_of_pkiUnchanged {r : ProtocolSetup} {tr : ExecTrace}
    (hNe : r.alice ≠ r.bob) (hpki : PkiUnchanged tr) : OnlyBobPq r tr := by
  have hsec := setupSecret_eq r hNe
  intro idx kst hat
  rcases pki_pin_st hpki hat with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
  · exact absurd hp (by decide)
  · rw [hsec.2.1]; exact Or.inl hk
  · rw [hsec.2.2.1]; exact Or.inr (Or.inl hk)
  · rw [hsec.2.2.2.1]; exact Or.inr (Or.inr hk)

theorem onlyBobPq_append_other {E : Type} [ExecTraceTypes.Has E] {r : ProtocolSetup}
    {tr : ExecTrace} (h : OnlyBobPq r tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQXDHStEntry) = none) :
    OnlyBobPq r (tr.append e) := by
  intro idx st hat
  rcases at?_append_cases hat with ⟨_, hat₀⟩ | ⟨_, hproj⟩
  · exact h idx st hat₀
  · rw [hnone] at hproj; cases hproj

private theorem onlyBobPq_exposeSpqr {r : ProtocolSetup} {stateIdx : Nat} {tr : ExecTrace}
    (h : OnlyBobPq r tr) :
    OnlyBobPq r ((DY.Libsignal.TripleRatchet.exposeSpqr "bob" stateIdx).run tr).2.val := by
  have hact : Preserves (OnlyBobPq r) (DY.Libsignal.TripleRatchet.exposeSpqr "bob" stateIdx) := by
    unfold DY.Libsignal.TripleRatchet.exposeSpqr
    refine Preserves.bind (Preserves.getLocalState_tr "bob" stateIdx) fun st =>
      Preserves.bind ?_ fun _ => ?_
    · intro t ht; rw [logEvent_snd_eq]; exact onlyBobPq_append_other ht _ rfl
    · intro t ht; rw [(Runs.sendMessage t st.spqr).2]; exact onlyBobPq_append_other ht _ rfl
  exact hact tr h

@[expose] def NoThreatOrAliceDoneExcept (d0 : Option Nat) (tr : ExecTrace) : Prop :=
  (∀ i p ik, tr.getEventAt PQXDHEvent i ≠ some (.CompromisedIK p ik)) ∧
  (∀ i b spk, tr.getEventAt PQXDHEvent i ≠ some (.CompromisedSPK b spk)) ∧
  (∀ i, tr.getEventAt PQXDHEvent i ≠ some .BrokenDH) ∧
  (∀ i a b ik1 ik2 spk pq opk ek ct keys,
    tr.getEventAt PQXDHEvent i = some (.AliceDone a b ik1 ik2 spk pq opk ek ct keys) →
    d0 = some i)

theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem getEventAt_eq_none_of_le (Ev : Type)
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) {i : Nat} (hi : tr.length ≤ i) :
    tr.getEventAt Ev i = none := by
  rw [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le tr hi]

theorem noThreat_nil : NoThreatOrAliceDoneExcept none Trace.nil := by
  have hnone (i : Nat) : (Trace.nil : ExecTrace).getEventAt PQXDHEvent i = none :=
    getEventAt_eq_none_of_le PQXDHEvent Trace.nil (by rw [DY.Trace.length_eq_1]; omega)
  exact ⟨fun i _ _ => by rw [hnone]; rintro ⟨⟩,
    fun i _ _ => by rw [hnone]; rintro ⟨⟩,
    fun i => by rw [hnone]; rintro ⟨⟩,
    fun i _ _ _ _ _ _ _ _ _ _ h => by rw [hnone] at h; cases h⟩

theorem noThreat_append_non {E : Type} [ExecTraceTypes.Has E]
    {d0 : Option Nat} {tr : ExecTrace} (h : NoThreatOrAliceDoneExcept d0 tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQEvEntry) = none) :
    NoThreatOrAliceDoneExcept d0 (tr.append e) := by
  refine ⟨fun i p ik => ?_, fun i b spk => ?_, fun i => ?_,
    fun i a b ik1 ik2 spk pq opk ek ct keys hget => ?_⟩
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.1 i p ik
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.2.1 i b spk
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.2.2.1 i
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i] at hget
    exact h.2.2.2 i a b ik1 ik2 spk pq opk ek ct keys hget

theorem noThreat_append_pqEv {d0 : Option Nat} {tr : ExecTrace}
    (h : NoThreatOrAliceDoneExcept d0 tr) (ev : PQXDHEvent)
    (hncik : ∀ p ik, ev ≠ .CompromisedIK p ik)
    (hncspk : ∀ b spk, ev ≠ .CompromisedSPK b spk)
    (hnbdh : ev ≠ .BrokenDH)
    (hnad : ∀ a b ik1 ik2 spk pq opk ek ct keys,
      ev ≠ .AliceDone a b ik1 ik2 spk pq opk ek ct keys) :
    NoThreatOrAliceDoneExcept d0 (tr.append (PQEvE ev)) := by
  have unpack_ev : ∀ {i : Nat} {ev' : PQXDHEvent},
      (tr.append (PQEvE ev)).getEventAt PQXDHEvent i = some ev' →
      tr.getEventAt PQXDHEvent i = some ev' ∨ ev = ev' := by
    intro i ev' hget
    simp only [DY.Trace.getEventAt_eq_1] at hget ⊢
    rcases hat : ((tr.append (PQEvE ev)).at? i : Option PQEvEntry) with _ | ⟨⟨x⟩⟩
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; injection hget with hx; subst hx
      rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
      · rw [hat0]; exact Or.inl rfl
      · simp only [PQEvE, proj_inj_eq, Option.some.injEq] at hproj
        injection hproj with hev; exact Or.inr hev
  refine ⟨fun i p ik hg => ?_, fun i b spk hg => ?_, fun i hg => ?_,
    fun i a b ik1 ik2 spk pq opk ek ct keys hg => ?_⟩
  · rcases unpack_ev hg with hg0 | heq; exact h.1 i p ik hg0; exact hncik p ik heq
  · rcases unpack_ev hg with hg0 | heq; exact h.2.1 i b spk hg0; exact hncspk b spk heq
  · rcases unpack_ev hg with hg0 | heq; exact h.2.2.1 i hg0; exact hnbdh heq
  · rcases unpack_ev hg with hg0 | heq
    · exact h.2.2.2 i a b ik1 ik2 spk pq opk ek ct keys hg0
    · exact False.elim (hnad a b ik1 ik2 spk pq opk ek ct keys heq)

theorem noThreat_t4 : NoThreatOrAliceDoneExcept none t4 := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := t1_t2_t3_t4_eq
  rw [ht4]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl
  rw [ht3]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl
  rw [ht2]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non ?_ _ rfl
  rw [ht1]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  exact noThreat_append_non noThreat_nil _ rfl

theorem noThreat_runSteps_network {d0 : Option Nat} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      NoThreatOrAliceDoneExcept d0 tr → NoThreatOrAliceDoneExcept d0 (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, tr, hnet, h => by
    obtain ⟨m, rfl⟩ := hnet s List.mem_cons_self
    have hm : NoThreatOrAliceDoneExcept d0 ((Step.network m).next tr) := by
      rw [next_network]; exact noThreat_append_non h (NetE m) rfl
    exact noThreat_runSteps_network pre (fun x hx => hnet x (List.mem_cons_of_mem _ hx)) hm

theorem noThreat_iniAliceStartTr {tr : ExecTrace} {a b : Participant}
    {o : AliceHandshakeOut} (h0 : NoThreatOrAliceDoneExcept none tr) :
    NoThreatOrAliceDoneExcept (some (tr.length + 5)) (iniAliceStartTr tr a b o) := by
  have hle : tr ≤ iniAliceStartTr tr a b o := by
    unfold iniAliceStartTr; dsimp only
    iterate 8 refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)
    exact DY.Trace.append_le _ _
  have hlen : (iniAliceStartTr tr a b o).length = tr.length + 9 :=
    length_iniAliceStartTr tr a b o
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := getEventAt_pq_iniAliceStartTr tr a b o
  have hcase : ∀ {i : Nat} {ev : PQXDHEvent},
      (iniAliceStartTr tr a b o).getEventAt PQXDHEvent i = some ev →
      tr.getEventAt PQXDHEvent i = some ev ∨
        (i = tr.length + 5 ∧
          ev = .AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) := by
    intro i ev hget
    by_cases hlt : i < tr.length
    · rw [bks_getEventAt_of_le PQXDHEvent hle hlt] at hget; exact Or.inl hget
    · by_cases hgt : tr.length + 9 ≤ i
      · rw [getEventAt_eq_none_of_le PQXDHEvent _ (by omega)] at hget; cases hget
      · have hi : i = tr.length + 0 ∨ i = tr.length + 1 ∨ i = tr.length + 2 ∨
            i = tr.length + 3 ∨ i = tr.length + 4 ∨ i = tr.length + 5 ∨
            i = tr.length + 6 ∨ i = tr.length + 7 ∨ i = tr.length + 8 := by omega
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [Nat.add_zero, hp0] at hget; cases hget
        · rw [hp1] at hget; cases hget
        · rw [hp2] at hget; cases hget
        · rw [hp3] at hget; cases hget
        · rw [hp4] at hget; cases hget
        · rw [hp5] at hget; injection hget with hev; exact Or.inr ⟨rfl, hev.symm⟩
        · rw [hp6] at hget; cases hget
        · rw [hp7] at hget; cases hget
        · rw [hp8] at hget; cases hget
  refine ⟨fun i p ik hg => ?_, fun i b' spk hg => ?_, fun i hg => ?_,
    fun i a' b' ik1 ik2 spk pq opk ek ct keys hg => ?_⟩
  · rcases hcase hg with hg0 | ⟨_, hev⟩; exact h0.1 i p ik hg0; cases hev
  · rcases hcase hg with hg0 | ⟨_, hev⟩; exact h0.2.1 i b' spk hg0; cases hev
  · rcases hcase hg with hg0 | ⟨_, hev⟩; exact h0.2.2.1 i hg0; cases hev
  · rcases hcase hg with hg0 | ⟨hi, _⟩
    · have := h0.2.2.2 i a' b' ik1 ik2 spk pq opk ek ct keys hg0; cases this
    · exact congrArg some hi.symm

theorem noThreat_messageEncrypt {d0 : Option Nat} {tr : ExecTrace}
    {me : Participant} {stateIdx cl pq : Nat}
    (h0 : NoThreatOrAliceDoneExcept d0 tr) :
    NoThreatOrAliceDoneExcept d0 ((Step.messageEncrypt me stateIdx cl pq).next tr) := by
  have hact : Preserves (NoThreatOrAliceDoneExcept d0)
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq) := by
    have hlogTR : ∀ ev : TREvent,
        Preserves (NoThreatOrAliceDoneExcept d0) (DY.ProtocolEvent.logEvent ev) :=
      fun ev t h => by rw [logEvent_snd_eq]; exact noThreat_append_non h (TREvE ev) rfl
    have hstoreTR : ∀ p (st : TRState),
        Preserves (NoThreatOrAliceDoneExcept d0) (DY.PersistentLocalState.storeLocalState p st) :=
      fun p st t h => by rw [storeLocalState_tr_snd_eq]; exact noThreat_append_non h (TRStE p st) rfl
    have hgen : ∀ n, Preserves (NoThreatOrAliceDoneExcept d0)
        (DY.Random.genRand n : Traceful DY.Bytes) :=
      fun n t h => (Runs.genRand t n).2.symm ▸ noThreat_append_non h (RndE n) rfl
    have hsend : ∀ m, Preserves (NoThreatOrAliceDoneExcept d0) (DY.Network.sendMessage m) :=
      fun m t h => (Runs.sendMessage t m).2.symm ▸ noThreat_append_non h (NetE m) rfl
    have hlmk : ∀ s dir seed pqSalt n r par st,
        Preserves (NoThreatOrAliceDoneExcept d0)
          (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n r par st) :=
      fun _ _ _ _ _ _ _ st => Preserves.bind (hlogTR _) fun _ => hstoreTR me st
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    dsimp only at *
    repeat (first
      | with_reducible apply Preserves.bind | with_reducible apply hgen
      | with_reducible apply hsend | with_reducible apply hlogTR
      | with_reducible apply Preserves.getLocalState_tr | with_reducible apply Preserves.receiveMessage
      | with_reducible apply Preserves.guardP | with_reducible apply hlmk
      | with_reducible intro)
  dsimp only [Step.next, Step.toInput]
  erw [stepIn_next]; exact hact tr h0

private theorem preserves_logSkippedKeys_noThreat {d0 : Option Nat}
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (pk : DY.Bytes)
    (rIdx src : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat) :
    Preserves (NoThreatOrAliceDoneExcept d0)
      (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k) := by
  have hlogTR : ∀ ev : TREvent,
      Preserves (NoThreatOrAliceDoneExcept d0) (DY.ProtocolEvent.logEvent ev) :=
    fun ev t h => by rw [logEvent_snd_eq]; exact noThreat_append_non h (TREvE ev) rfl
  induction k generalizing ck n with
  | zero => exact Preserves.pure _
  | succ k ih => exact Preserves.bind (hlogTR _) fun _ => ih _ _

theorem noThreat_and_bobDone_bobStartTr {d0 : Option Nat} {tr : ExecTrace}
    {b a : Participant} {o : DY.Libsignal.PQXDH.BobHandshakeOut} {msg : TRSignalMsg}
    {c' : RecvChain} {spqr' key seed pqSalt m : DY.Bytes}
    (h0 : NoThreatOrAliceDoneExcept d0 tr) (hopk : o.opk = none) :
    let tr' := bobStartTr tr b a o msg c' spqr' key seed pqSalt m
    NoThreatOrAliceDoneExcept d0 tr' ∧
    tr'.EventLoggedAt
      (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
      (tr.length + 2) := by
  have hpre : NoThreatOrAliceDoneExcept d0 (bobStartPreSkipTr tr b a o msg key) ∧
      (bobStartPreSkipTr tr b a o msg key).EventLoggedAt
        (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
        (tr.length + 2) := by
    unfold bobStartPreSkipTr; dsimp only
    rw [hopk]; dsimp only
    set t_send := (tr.append (RndE 32)).append (NetE key)
    have hlen_send : t_send.length = tr.length + 2 := by simp only [t_send, append_len]
    set t_done := t_send.append
      (PQEvE (.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys))
    have hnt_done : NoThreatOrAliceDoneExcept d0 t_done :=
      noThreat_append_pqEv (noThreat_append_non (noThreat_append_non h0 _ rfl) _ rfl) _
        (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
    have hat_done : t_done.EventLoggedAt
        (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
        (tr.length + 2) := by
      rw [← hlen_send]; exact eventLoggedAt_here t_send _
    refine ⟨?_, eventLoggedAt_mono (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))) hat_done⟩
    iterate 3 apply noThreat_append_non _ _ rfl
    exact hnt_done
  unfold bobStartTr; dsimp only
  set runSk := (DY.Libsignal.TripleRatchet.logSkippedKeys _ _ _ _ _ _ _).run
    (bobStartPreSkipTr tr b a o msg key)
  have hsk_nt : NoThreatOrAliceDoneExcept d0 runSk.2.val :=
    preserves_logSkippedKeys_noThreat _ _ _ _ _ _ _ _ hpre.1
  have hsk_le : bobStartPreSkipTr tr b a o msg key ≤ runSk.2.val := runSk.2.property
  refine ⟨?_, eventLoggedAt_mono (DY.Trace.le_trans _ _ _ hsk_le
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)))) hpre.2⟩
  iterate 3 apply noThreat_append_non _ _ rfl
  exact hsk_nt

/-! ## 3. Entropy Pinning, Trace Peeling & `bobStart` Witness Extraction -/

theorem forall₂_append_inv {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys₁ ys₂ : List β}
    (h : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    xs.take ys₁.length ++ xs.drop ys₁.length = xs ∧
    List.Forall₂ R (xs.take ys₁.length) ys₁ ∧
    List.Forall₂ R (xs.drop ys₁.length) ys₂ := by
  refine ⟨List.take_append_drop _ _, ?_⟩
  induction ys₁ generalizing xs with
  | nil => exact ⟨.nil, by simpa using h⟩
  | cons y ys₁ ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases h with
      | cons hx hxs =>
        obtain ⟨h1, h2⟩ := ih hxs
        exact ⟨.cons hx h1, h2⟩

theorem flatten_len_of_all_4 :
    ∀ {xs : List HwBytes}, (∀ x ∈ xs, x.length = 4) → xs.flatten.length = 4 * xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := flatten_len_of_all_4 (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hx, hxs]; omega

theorem flatten_drop_4mul_head? {xs : List HwBytes}
    (h4 : ∀ x ∈ xs, x.length = 4) :
    ∀ {j : Nat} (hj : j < xs.length), (xs.flatten.drop (4 * j)).head? = xs[j].head? := by
  induction xs with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    have hx4 : x.length = 4 := h4 x List.mem_cons_self
    have hxs4 : ∀ y ∈ xs, y.length = 4 := fun y hy => h4 y (List.mem_cons_of_mem _ hy)
    cases j with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      cases x with | nil => simp at hx4 | cons _ _ => rfl
    | succ j' =>
      have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show 4 * (j' + 1) = x.length + 4 * j' by omega,
        List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
        List.nil_append, Nat.add_sub_cancel_left]
      exact ih hxs4 hj'

theorem ev0_kyberEnt_pin {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll : List VisEntry} {ts0 : Nat} {anc : Option Nat}
    {coins coinsLit entLit : HwBytes}
    (hcoins : coins = coinsLit)
    (hchk : (decide (coinsLit.length = 192) &&
      decide (entLit.length = 32) &&
      ((List.range 32).all fun j =>
        (coinsLit.drop (32 + 4 * j)).head? == entLit[j]?)) = true)
    (hgwf : GhostWF g visAll)
    (hsub : ∀ w ∈ (rngEntry (randTerm ts0 32) ::
        kyberCoinEntries (randTerm (ts0 + 1) 32) ++
        [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }]), w ∈ visAll)
    (hdr : DrawsMatch interp r S g
      (rngEntry (randTerm ts0 32) ::
        kyberCoinEntries (randTerm (ts0 + 1) 32) ++
        [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }])
      coins) :
    gamma interp S g (randTerm (ts0 + 1) 32) = entLit := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hc_len192, hent_len32⟩, hc_idx⟩ := hchk
  rw [hcoins] at hdr
  obtain ⟨pieces, _, hpref, hrel⟩ := hdr
  simp only [List.cons_append] at hrel hsub
  cases pieces with
  | nil => cases hrel
  | cons p0 ps1 =>
    cases hrel with
    | cons h0 hrel1 =>
      have hp0_eq : gamma interp S g (randTerm ts0 32) = p0 := by simpa [rngEntry] using h0.2
      have hp0_len : p0.length = 32 := by
        have hmem0 : rngEntry (randTerm ts0 32) ∈ visAll := hsub _ List.mem_cons_self
        have hsig := hgwf.1 _ hmem0 rfl ts0 32 (by decide) (by simp [rngEntry])
        rw [← hp0_eq]; unfold randTerm; rw [gamma_rand]; simpa using hsig
      obtain ⟨hps1_split, hrel_kem, hrel_last⟩ := forall₂_append_inv hrel1
      have hkem_len : (kyberCoinEntries (randTerm (ts0 + 1) 32)).length = 32 := by
        simp [kyberCoinEntries]
      set ps_kem := ps1.take 32
      have hps_kem_eq : ps1.take (kyberCoinEntries (randTerm (ts0 + 1) 32)).length = ps_kem := by
        rw [hkem_len]
      rw [hps_kem_eq] at hrel_kem hps1_split
      rw [hkem_len] at hrel_last hps1_split
      cases hdrop : ps1.drop 32 with
      | nil => rw [hdrop] at hrel_last; cases hrel_last
      | cons p33 ps_rem =>
        rw [hdrop] at hrel_last hps1_split
        cases hrel_last with
        | cons hlast hrem =>
          cases ps_rem with
          | cons _ _ => cases hrem
          | nil =>
            have hp33_eq : gamma interp S g (randTerm (ts0 + 2) 32) = p33 := by
              simpa [rngEntry] using hlast.2
            have hp33_len : p33.length = 32 := by
              have hmem33 : { rngEntry (randTerm (ts0 + 2) 32) with anchor := anc } ∈ visAll :=
                hsub _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
              have hsig := hgwf.1 _ hmem33 rfl (ts0 + 2) 32 (by decide) (by simp [rngEntry])
              rw [← hp33_eq]; unfold randTerm; rw [gamma_rand]; simpa using hsig
            have hps_kem_len : ps_kem.length = 32 := hrel_kem.length_eq.trans hkem_len
            have hkem_item : ∀ (j : Nat) (hj : j < 32),
                (ps_kem[j]'(by omega)).length = 4 ∧
                (gamma interp S g (randTerm (ts0 + 1) 32)).length = 32 ∧
                (ps_kem[j]'(by omega)).head? =
                  (gamma interp S g (randTerm (ts0 + 1) 32))[j]? := by
              intro j hj
              have hget := (List.forall₂_iff_get.mp hrel_kem).2 j
                (by omega) (by rw [hkem_len]; exact hj)
              simp only [List.get_eq_getElem, kyberCoinEntries, List.getElem_map,
                List.getElem_range] at hget
              obtain ⟨_, hlen4, t, ht_eq, hlen32, hhead⟩ := hget
              simp only [List.cons.injEq, and_true] at ht_eq; subst ht_eq
              exact ⟨hlen4, hlen32, hhead⟩
            have hall4 : ∀ q ∈ ps_kem, q.length = 4 := by
              intro q hq; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
              exact (hkem_item j (by omega)).1
            have hflat_kem_len : ps_kem.flatten.length = 128 := by
              rw [flatten_len_of_all_4 hall4, hps_kem_len]
            have hflat_eq : (p0 :: ps1).flatten = p0 ++ (ps_kem.flatten ++ p33) := by
              rw [← hps1_split]; simp [List.flatten_cons, List.flatten_append]
            obtain ⟨tail_rem, hcoins_eq⟩ := hpref
            rw [hflat_eq] at hcoins_eq
            have htail_nil : tail_rem = [] := by
              have hlen := congrArg List.length hcoins_eq
              simp only [List.length_append, hp0_len, hflat_kem_len, hp33_len,
                hc_len192] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            rw [htail_nil, List.append_nil] at hcoins_eq
            have hlen_e1 : (gamma interp S g (randTerm (ts0 + 1) 32)).length = 32 :=
              (hkem_item 0 (by decide)).2.1
            apply List.ext_getElem?; intro j
            by_cases hj : j < 32
            · have hhead_j := (hkem_item j hj).2.2
              have hdrop_kem := flatten_drop_4mul_head? hall4 (j := j) (by omega)
              have hcoins_drop : (coinsLit.drop (32 + 4 * j)).head? =
                  (ps_kem.flatten.drop (4 * j)).head? := by
                rw [← hcoins_eq, show 32 + 4 * j = p0.length + 4 * j by omega,
                  List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
                  List.nil_append, Nat.add_sub_cancel_left, List.drop_append]
                cases hdk : ps_kem.flatten.drop (4 * j) with
                | nil =>
                  have hlen_dk := congrArg List.length hdk
                  simp only [List.length_drop, List.length_nil, hflat_kem_len] at hlen_dk; omega
                | cons _ _ => rfl
              have he1_j := beq_iff_eq.mp (List.all_eq_true.mp hc_idx j (List.mem_range.mpr hj))
              rw [← hhead_j, ← hdrop_kem, ← hcoins_drop, he1_j]
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem drawsMatch_single_pin {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll rest : List VisEntry} {ts : Nat} {coins : HwBytes}
    (hgwf : GhostWF g visAll)
    (hmem : rngEntry (randTerm ts 32) ∈ visAll)
    (hdr : DrawsMatch interp r S g (rngEntry (randTerm ts 32) :: rest) coins) :
    gamma interp S g (randTerm ts 32) = coins.take 32 := by
  obtain ⟨pieces, _, hpref, hfa⟩ := hdr
  cases hfa with
  | @cons p _ ps _ hbm _ =>
    obtain ⟨_, hp_map⟩ := hbm
    dsimp only [rngEntry, List.map] at hp_map
    have hp_eq : gamma interp S g (randTerm ts 32) = p := List.singleton_inj.mp hp_map
    have hlen32 : (gamma interp S g (randTerm ts 32)).length = 32 := by
      unfold randTerm; rw [gamma_rand]
      simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact hgwf.1 (rngEntry (randTerm ts 32)) hmem rfl ts 32 (by decide)
        (List.mem_singleton_self _)
    obtain ⟨suf, hsuf⟩ := hpref
    simp only [List.flatten_cons, List.append_assoc] at hsuf
    rw [← hsuf, ← hp_eq, List.take_left' hlen32]

theorem recv_outputs_accept {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {e : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hexit : ∃ out, e.exit = some (0, out))
    (hcmd : ∃ peer, e.cmd = .recv peer)
    (hout : OutputsMatch interp r S g e outs initIds) :
    ∃ w_out, outs = [w_out] ∧ w_out.kind = .accept := by
  obtain ⟨out, hexit⟩ := hexit
  obtain ⟨peer, hcmd⟩ := hcmd
  unfold OutputsMatch at hout
  rw [hexit, hcmd] at hout
  obtain ⟨w_out, rfl, hk, _⟩ := hout
  exact ⟨w_out, rfl, hk.symm⟩

theorem stOpt_opk_none_of_pkiUnchanged {tr : ExecTrace} {b : Participant}
    {opkIdx : Option Nat} {opk : Option DY.Bytes}
    (hpki : PkiUnchanged tr) (hopk : StOpt tr b opkIdx opk) :
    opkIdx = none ∧ opk = none := by
  cases opkIdx with
  | none =>
    cases opk with
    | none => exact ⟨rfl, rfl⟩
    | some _ => cases hopk
  | some idx =>
    cases opk with
    | none => cases hopk
    | some _ =>
      exfalso
      rcases pki_pin_st hpki hopk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        (injection h with h'; cases h')

theorem step_invisible_eq_network {s : Step} (h : s.cls = .invisible) :
    ∃ msg, s = .network msg := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem reachable_runSteps_of_stepsWF :
    ∀ (pre : List Step) {ss : List Step} {tr : ExecTrace},
      tr.Reachable reachability →
      StepsWF (pre ++ ss) tr →
      (runSteps pre tr).Reachable reachability ∧ StepsWF ss (runSteps pre tr)
  | [], _, _, hr, hwf => ⟨hr, hwf⟩
  | s :: pre, _, _, hr, ⟨hpre, _, hwf⟩ =>
    reachable_runSteps_of_stepsWF pre (.Step s.toInput hpre hr) hwf

theorem matchesEventsAt_run_peel {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis visAll : List VisEntry}
    (hnotRej : ¬ RunRejected ev)
    (hreach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis)
    (hsub : ∀ w ∈ vis, w ∈ visAll) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧
      (s.next (runSteps pre tr)).Reachable reachability ∧
      StepsWF ss' (s.next (runSteps pre tr)) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      (∀ w ∈ v, w ∈ visAll) ∧
      (∀ w ∈ vs, w ∈ visAll) ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | @run0 _ _ _ _ _ _ _ _ hrej => exact False.elim (hnotRej hrej)
  | @run1 _ _ pre s ss' _ _ v vs hpre hrm hrest =>
    obtain ⟨hreach_pre, hpre_s, _, hwf'⟩ := reachable_runSteps_of_stepsWF pre hreach hwf
    exact ⟨pre, s, ss', v, vs, rfl,
      fun x hx => step_invisible_eq_network (hpre x hx),
      .Step s.toInput hpre_s hreach_pre,
      hwf', hrm,
      fun w hw => hsub w (List.mem_append_left _ hw),
      fun w hw => hsub w (List.mem_append_right _ hw),
      hrest⟩

theorem setupTrace_eq_t4_of_names {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = t4 := by
  unfold setupTrace; rw [ha, hb, hopk]
  exact Symbolic.Proofs.Tests.Nonvacuity.keySetupTrace_eq

/-- Peels an Alice `init` Call 0 (`RunMatches ... s0 ev0 v0 ...`), yielding `o_gen` with
`s0.next tr0_pre = iniAliceStartTr tr0_pre "alice" "bob" o_gen`, `NoThreatOrAliceDoneExcept`, and
the pinned Kyber encapsulation entropy `gamma (randTerm (tr0_pre.length + 1) 32) = entLit`. -/
theorem peel_init_aliceStart {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr0_pre : ExecTrace} {s0 : Step} {ev0 : RunEvent} {v0 visAll : List VisEntry}
    {initIds : Option BundlePreKeyIds} {peer : CryptoVerification.SignalSession.Address}
    {dir : String} {coinsLit entLit : HwBytes}
    (hbob : r.bob = "bob")
    (hparty : ev0.party = "alice") (hcmd : ev0.cmd = .init peer dir)
    (hexit : ev0.exit = some (0, []))
    (hcoins : ev0.coins = coinsLit)
    (hchk : (decide (coinsLit.length = 192) && decide (entLit.length = 32) &&
      ((List.range 32).all fun j =>
        (coinsLit.drop (32 + 4 * j)).head? == entLit[j]?)) = true)
    (hgwf : GhostWF g visAll)
    (hrm0 : RunMatches interp r S g tr0_pre s0 ev0 v0 initIds)
    (hsub_v0 : ∀ w ∈ v0, w ∈ visAll)
    (hnt0_pre : NoThreatOrAliceDoneExcept none tr0_pre) :
    ∃ o_gen : AliceHandshakeOut,
      s0.next tr0_pre = iniAliceStartTr tr0_pre "alice" "bob" o_gen ∧
      NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s0.next tr0_pre) ∧
      gamma interp S g (randTerm (tr0_pre.length + 1) 32) = entLit := by
  obtain ⟨_, hparty0, hfits0, hpeer0, hok0, _, hvis0_eq,
    inp0, drs0, outs0, hv0_split, _, hdr0, hout0, _, _⟩ := hrm0
  rw [hparty] at hparty0; rw [hcmd] at hfits0
  cases hs0 : s0 with
  | aliceStart a b idIdx regB bh =>
    rw [hs0] at hparty0 hpeer0 hok0 hvis0_eq
    have ha0 : a = "alice" := Option.some.inj hparty0; subst ha0
    have hb0 : b = "bob" := by simpa [Step.MatchesSetupPeer, hbob] using hpeer0
    subst hb0
    have hnext0_mv : (Step.aliceStart "alice" "bob" idIdx regB bh).next tr0_pre =
        (Move.aliceStart "alice" "bob" idIdx regB bh 35).next tr0_pre := by
      rw [b5_aliceStart_next]; dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    obtain ⟨o0_ok, ho0_ok⟩ := aliceStart_ok_trOfOut hok0
    have hlen_o0 : (aliceStartTrOfOut tr0_pre "alice" "bob" o0_ok).length = tr0_pre.length + 9 :=
      length_iniAliceStartTr tr0_pre "alice" "bob" o0_ok
    rcases aliceStart_next_cases "alice" "bob" idIdx regB bh 35 tr0_pre with
      h0 | h1 | ⟨ik_a, ik_b, _, spk0, _, pqpk0, _, opk0, _, _, _, _, _, _, _, _, h3⟩
    · have := (congrArg DY.Trace.length (h0.symm.trans ho0_ok)).trans hlen_o0; omega
    · have := (append_len tr0_pre (RndE 32)).symm.trans
        ((congrArg DY.Trace.length (h1.symm.trans ho0_ok)).trans hlen_o0); omega
    · let o_gen := aliceOut tr0_pre ik_a ik_b spk0 pqpk0 opk0
      have htr0_next : (Step.aliceStart "alice" "bob" idIdx regB bh).next tr0_pre =
          iniAliceStartTr tr0_pre "alice" "bob" o_gen := hnext0_mv.trans h3
      have hout0_nil : outs0 = [] := by
        unfold OutputsMatch at hout0; rw [hexit, hcmd] at hout0; exact hout0
      rw [hout0_nil, List.append_nil] at hv0_split
      have hvis0_full : v0 =
          { kind := .recv,
            terms := received tr0_pre ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
            layout := .bundle, anchor := none } ::
          rngEntry (randTerm tr0_pre.length 32) ::
          (kyberCoinEntries (randTerm (tr0_pre.length + 1) 32) ++
            [{ rngEntry (randTerm (tr0_pre.length + 2) 32) with
                 anchor := some (tr0_pre.length + 5) }]) := by
        rw [hvis0_eq]; unfold stepView; simp only [hok0, ↓reduceIte, htr0_next]
        rw [show exposures tr0_pre (iniAliceStartTr tr0_pre "alice" "bob" o_gen) = [] from
          exposures_aliceStartTrOfOut tr0_pre "alice" "bob" o_gen, List.append_nil]
        exact aliceVis_iniAliceStartTr tr0_pre "alice" "bob" o_gen bh
      have hdrs0_eq : drs0 =
          rngEntry (randTerm tr0_pre.length 32) ::
          (kyberCoinEntries (randTerm (tr0_pre.length + 1) 32) ++
            [{ rngEntry (randTerm (tr0_pre.length + 2) 32) with
                 anchor := some (tr0_pre.length + 5) }]) :=
        (List.cons.inj (hv0_split.symm.trans hvis0_full)).2
      have hsub_drs0 : ∀ w ∈ drs0, w ∈ visAll :=
        fun w hw => hsub_v0 w (hv0_split ▸ List.mem_cons_of_mem _ hw)
      rw [hdrs0_eq] at hdr0 hsub_drs0
      exact ⟨o_gen, htr0_next, htr0_next ▸ noThreat_iniAliceStartTr hnt0_pre,
        ev0_kyberEnt_pin hcoins hchk hgwf hsub_drs0 hdr0⟩
  | _ => rw [hs0] at hfits0; cases hfits0

theorem not_decrypt_of_noPartyState_bob {tr : ExecTrace} {stateIdx msgIdx pq : Nat} {spqr : UInt32}
    (hnoBob : NoPartyState "bob" tr)
    (hok : (Step.messageDecrypt "bob" stateIdx msgIdx pq spqr).ok tr = true) : False := by
  rw [step_ok_decrypt] at hok; unfold messageDecrypt at hok; rw [run_bind_fst] at hok
  rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
      Traceful TRState).run tr).1 with _ | st
  · rw [hst] at hok; cases hok
  · exact hnoBob stateIdx st (bks_stored_of_getLocalState hst)

theorem not_decryptSkipped_of_noPartyState_bob {tr : ExecTrace}
    {stateIdx msgIdx sk pq : Nat} {spqr : UInt32}
    (hnoBob : NoPartyState "bob" tr)
    (hok : (Step.messageDecryptSkipped "bob" stateIdx msgIdx sk pq spqr).ok tr = true) : False := by
  rw [step_ok_decryptSkipped] at hok; unfold messageDecryptSkipped at hok; rw [run_bind_fst] at hok
  rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
      Traceful TRState).run tr).1 with _ | st
  · rw [hst] at hok; cases hok
  · exact hnoBob stateIdx st (bks_stored_of_getLocalState hst)

/-- Extracts and pins the `BobStartOk` witness from a `Step.bobStart "bob" "alice"` match under
`PkiUnchanged`, `NoThreatOrAliceDoneExcept (some (tr0_len + 5))`, and `parsePreKeyWire ev.input = some p`. -/
theorem bobStart_witness_pin {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqr : UInt32}
    {ev : RunEvent} {v visAll : List VisEntry} {initIds : Option BundlePreKeyIds}
    {p : PreKeyFields} {ctBytes : HwBytes} {tr0_len : Nat}
    (hNe : r.alice ≠ r.bob)
    (hgwf : GhostWF g visAll)
    (hrm : RunMatches interp r S g tr (.bobStart "bob" "alice" kh regA mh pqIdx spqr) ev v initIds)
    (hsub_v : ∀ w ∈ v, w ∈ visAll)
    (hexit : ∃ out, ev.exit = some (0, out))
    (hcmd : ∃ peer, ev.cmd = .recv peer)
    (hparse : parsePreKeyWire ev.input = some p)
    (hct_p : p.kyberCiphertext = some (kyberKey ctBytes))
    (hpki : PkiUnchanged tr)
    (hnt : NoThreatOrAliceDoneExcept (some (tr0_len + 5)) tr)
    (hreach : ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr).Reachable reachability) :
    ∃ w : BobStartOk tr "bob" "alice" kh regA mh pqIdx spqr,
      (Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr =
        bobStartTr tr "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m ∧
      gamma interp S g (randTerm tr.length 32) = ev.coins.take 32 ∧
      w.ikB = ikB ∧ w.spk = spkB ∧ w.pqsk = pqskB ∧ w.opk = none ∧ w.ikAPk = dhPk ikA ∧
      gamma interp S g w.ek = ekBytes p ∧
      gamma interp S g w.ct = ctBytes ∧
      w.msg.counter.toNat = p.inner.counter.toNat ∧
      gamma interp S g w.msg.ratchetKey = p.inner.senderRatchetKey.bytes.toList ∧
      w.ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm (tr0_len + 1) 32)).1 := by
  obtain ⟨_, _, _, _, hok, _, hvis_eq, inp, drs, outs, hv_split, _, hdr, hout, hrf, _⟩ := hrm
  obtain ⟨w_out, rfl, hw_accept⟩ := recv_outputs_accept hexit hcmd hout
  have hnext_mv := step_next_bobStart "bob" "alice" kh regA mh pqIdx spqr tr
  have hview : stepView (.bobStart "bob" "alice" kh regA mh pqIdx spqr) tr (runWrapped ev) =
      bobVis tr ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr)
        mh (bobOpkPk "bob" kh tr) ++
      exposures tr ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr) := by
    unfold stepView; simp only [hok, ↓reduceIte]; rw [hnext_mv]
  have hpt_some : ∃ pt,
      receivedPlaintext tr ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr) =
        some pt := by
    rcases hpt : receivedPlaintext tr
        ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr) with _ | pt
    · exfalso
      have hw_mem : w_out ∈ v := by rw [hv_split]; simp
      rw [hvis_eq, hview, List.mem_append] at hw_mem
      rcases hw_mem with hw_bob | hw_exp
      · simp only [bobVis, hpt, Option.map_none, Option.toList_none, List.append_nil,
          List.mem_cons, List.mem_map] at hw_bob
        rcases hw_bob with rfl | ⟨_, _, rfl⟩ <;> simp [rngEntry] at hw_accept
      · have := exposures_kind_leak hw_exp; rw [hw_accept] at this; cases this
    · exact ⟨pt, rfl⟩
  obtain ⟨pt, hpt⟩ := hpt_some
  obtain ⟨w⟩ := rpkT_bobStart_inv hpt
  have htr_next : (Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr =
      bobStartTr tr "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m :=
    hnext_mv.trans (w.next_eq 0)
  have hrec_terms : received tr [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
    simp only [received, List.filterMap_cons, List.filterMap_nil,
      rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
      rpkT_getMessageSentAt_of_at? w.hmsg]
  have hvis_full : v =
      ⟨.recv, [w.ek, w.ct, w.raw] ++ (bobOpkPk "bob" kh tr).toList, .preKeyRecv, none⟩ ::
      rngEntry (randTerm tr.length 32) ::
      ⟨.accept, [w.m], .single,
        DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone
          tr (bobStartTr tr "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)⟩ ::
      exposures tr (bobStartTr tr "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
    rw [hvis_eq, hview, w.next_eq 0]; unfold bobVis
    rw [hrec_terms, newRandoms_bobStartTr, receivedPlaintext_bobStartTr]; rfl
  obtain ⟨hinp_eq, _, hdrs_eq⟩ := split_vis_recv_rng (hv_split.symm.trans hvis_full) hw_accept
  have hrng_mem : rngEntry (randTerm tr.length 32) ∈ visAll := by
    apply hsub_v; rw [hv_split, hdrs_eq]; simp
  rw [hdrs_eq] at hdr
  have hdhs_gam := drawsMatch_single_pin hgwf hrng_mem hdr
  have hw_ikB : w.ikB = ikB := by
    rcases pki_pin_st hpki w.hik with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
    · exact absurd hp (by decide)
    · injection hk
    · injection hk with hkind _; cases hkind
    · injection hk with hkind _; cases hkind
  have hw_spk : w.spk = spkB := by
    rcases pki_pin_st hpki w.hspk with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
    · exact absurd hp (by decide)
    · injection hk with hkind _; cases hkind
    · injection hk
    · injection hk with hkind _; cases hkind
  have hw_pq : w.pqsk = pqskB := by
    rcases pki_pin_st hpki w.hpq with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
    · exact absurd hp (by decide)
    · injection hk with hkind _; cases hkind
    · injection hk with hkind _; cases hkind
    · injection hk
  have hw_opk : w.opk = none := (stOpt_opk_none_of_pkiUnchanged hpki w.hopk).2
  have hw_ikA : w.ikAPk = dhPk ikA := by
    rcases pki_pin_reg hpki w.hreg with ⟨_, hk, _⟩ | ⟨hp, _, _⟩
    · exact hk
    · exact absurd hp (by decide)
  rw [hinp_eq] at hrf
  dsimp only [ReadsFaithfully, List.cons_append] at hrf
  rcases hrf with ⟨_, _, _, ⟨p₁, hp₁, hbk₁, hct₁, _⟩, p₂', hp₂', hFaith⟩
  cases hparse.symm.trans hp₁
  cases hparse.symm.trans hp₂'
  have hek_gam : gamma interp S g w.ek = ekBytes p := by
    have hdrop := congrArg (List.drop 1) hbk₁
    rw [List.drop_take] at hdrop
    exact hdrop.symm
  have hct_gam : gamma interp S g w.ct = ctBytes := by
    rw [hct_p] at hct₁; unfold kyberKey at hct₁
    exact (List.cons.inj (Option.some.inj hct₁)).2.symm
  rcases hFaith with ⟨msg_f, hparse_f, _, _, _, _, hrk_w_p, _, hctr_w_p, _⟩
  rw [w.hparse] at hparse_f; injection hparse_f with hmsg_eq; subst hmsg_eq
  have hw_out_opk : w.out.opk = none := by show w.opk.map dhPk = none; rw [hw_opk]; rfl
  have ⟨hnt_b, hBobDone⟩ := noThreat_and_bobDone_bobStartTr
    (b := "bob") (a := "alice") (msg := w.msg) (c' := w.c') (spqr' := w.spqr')
    (key := w.key) (seed := w.seed) (pqSalt := w.pqSalt) (m := w.m) hnt hw_out_opk
  have hinv_b := spqrInv_of_reachable _ (htr_next ▸ hreach)
  have hw_ct_eq : w.ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm (tr0_len + 1) 32)).1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbd_or⟩ :=
      hinv_b.bobDone "bob" "alice" w.out.ikB w.out.ikA w.out.spk w.out.pqpk none
        w.out.ek w.out.ct w.out.keys (tr.length + 2) hBobDone
    rcases hbd_or with ⟨j, a', b', spk', opk', _, hAliceAt⟩ | ⟨k, hkc, _⟩ | ⟨k, hks, _⟩ | ⟨k, hkb, _⟩
    · have hj_some : some (tr0_len + 5) = some j := by
        apply hnt_b.2.2.2 j a' b' w.out.ikA w.out.ikB spk' w.out.pqpk opk' w.out.ek w.out.ct w.out.keys
        have hAliceAt' := hAliceAt
        rw [DY.Trace.EventLoggedAt_eq_1] at hAliceAt'
        rw [DY.Trace.getEventAt_eq_1, hAliceAt']
      injection hj_some with hj_eq; subst hj_eq
      obtain ⟨t0, _, ht0_eq, _, _, _, _, hAliceAgr, _⟩ :=
        hinv_b.aliceDone a' b' w.out.ikA w.out.ikB spk' w.out.pqpk opk' w.out.ek w.out.ct
          w.out.keys (tr0_len + 5) hAliceAt
      have ht0 : t0 = tr0_len := by omega
      subst ht0
      have hct_fst := congrArg Prod.fst hAliceAgr
      dsimp only [DY.Libsignal.PQXDH.aliceAgreement] at hct_fst
      have hout_pq : w.out.pqpk = DY.PQKem.kemPk pqskB := by
        show DY.PQKem.kemPk w.pqsk = _; rw [hw_pq]
      have hpq_term : r.pqpkPubTerm = DY.PQKem.kemPk pqskB := by
        dsimp only [ProtocolSetup.pqpkPubTerm]; rw [setupPublic_6_bridge r hNe]; rfl
      change w.ct = _ at hct_fst
      rw [hout_pq, ← hpq_term] at hct_fst
      exact hct_fst
    · exfalso; apply hnt_b.1 k "alice" w.out.ikA
      rw [DY.Trace.EventLoggedAt_eq_1] at hkc; rw [DY.Trace.getEventAt_eq_1, hkc]
    · exfalso; apply hnt_b.2.1 k "bob" w.out.spk
      rw [DY.Trace.EventLoggedAt_eq_1] at hks; rw [DY.Trace.getEventAt_eq_1, hks]
    · exfalso; apply hnt_b.2.2.1 k
      rw [DY.Trace.EventLoggedAt_eq_1] at hkb; rw [DY.Trace.getEventAt_eq_1, hkb]
  exact ⟨w, htr_next, hdhs_gam, hw_ikB, hw_spk, hw_pq, hw_opk, hw_ikA,
    hek_gam, hct_gam, hctr_w_p, hrk_w_p, hw_ct_eq⟩

/-! ## 4. Unified `BobLeakInv` & Exhaustive 7-Constructor Bob Leak Inversion -/

theorem receiverKeyUsedB_true_of_loggedAt {tr : ExecTrace}
    {s : DY.Libsignal.TripleRatchet.SessionInfo} {seed pqSalt : DY.Bytes}
    {n : UInt32} {rIdx par i : Nat}
    (h : tr.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n rIdx par) i) :
    receiverKeyUsedB tr s seed n rIdx = true := by
  have hat : (tr.at? i : Option TREntry) =
      some ⟨TREvent.MessageKey s .receiver seed pqSalt n rIdx par⟩ := by
    rwa [DY.Trace.EventLoggedAt_eq_1] at h
  have hi : i < tr.length := by
    have := DY.Trace.at?_eq_some_implies_length_le (EntryT := TREntry) tr i
    rw [hat] at this; exact this
  unfold receiverKeyUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
  refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [DY.Trace.getEventAt_eq_1, hat]; decide

theorem eventLoggedAt_of_getEventAt_tr {tr : ExecTrace} {idx : Nat} {ev : TREvent}
    (h : tr.getEventAt TREvent idx = some ev) : tr.EventLoggedAt ev idx := by
  rw [DY.Trace.EventLoggedAt_eq_1]
  rw [DY.Trace.getEventAt_eq_1] at h
  rcases hat : (tr.at? idx : Option TREntry) with _ | ⟨⟨e⟩⟩ <;> rw [hat] at h
  · cases h
  · injection h with h; subst h; rfl

structure BobLeakInv (r : ProtocolSetup) (stB : TRState) (tr : ExecTrace) : Prop where
  onlyBobPq : OnlyBobPq r tr
  allSkippedUsed : ∀ idx s pk n seed rIdx src,
    tr.getEventAt TREvent idx = some (.SkippedKeyStored s pk n seed rIdx src) →
    ∃ pqSalt par ui, tr.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n rIdx par) ui
  uniqueCurr : ∀ idx st,
    ((DY.PersistentLocalState.getLocalState "bob" idx : Traceful TRState).run tr).1 = some st →
    isCurrentSnapshot tr idx = true → st = stB

theorem bobLeakInv_of_pki_noSkipped {r : ProtocolSetup} {stB : TRState} {tr : ExecTrace}
    (hNe : r.alice ≠ r.bob) (hpki : PkiUnchanged tr) (hnskip : NoSkippedKeyStored tr)
    (huniq : ∀ idx st,
      ((DY.PersistentLocalState.getLocalState "bob" idx : Traceful TRState).run tr).1 = some st →
      st = stB) :
    BobLeakInv r stB tr where
  onlyBobPq := onlyBobPq_of_pkiUnchanged hNe hpki
  allSkippedUsed idx s pk n seed rIdx src hev :=
    False.elim (hnskip idx s pk n seed rIdx src hev)
  uniqueCurr idx st hget _ := huniq idx st hget

private theorem appendsOnlyExposure_append_net (t : ExecTrace) (msg : DY.Bytes) :
    AppendsOnlyExposure t (t.append (NetE msg)) := by
  refine ⟨DY.Trace.append_le t (NetE msg), fun i h hi => ?_⟩
  have hlen : (t.append (NetE msg)).length = t.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have heq : i = t.length := by omega
  subst heq
  have hat : (t.append (NetE msg)).at t.length h = DY.TraceEntryHas.inj (NetE msg) := by
    simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2]
  rw [hat]
  exact ⟨rfl, fun _ he => by cases he⟩

private theorem skippedKeyStored_pullback_of_appendsOnlyExposure {t t' : ExecTrace}
    (hexp : AppendsOnlyExposure t t')
    {idx : Nat} {s : DY.Libsignal.TripleRatchet.SessionInfo} {pk : DY.Bytes}
    {n : UInt32} {seed : DY.Bytes} {rIdx src : Nat}
    (hev : t'.getEventAt TREvent idx = some (.SkippedKeyStored s pk n seed rIdx src)) :
    t.getEventAt TREvent idx = some (.SkippedKeyStored s pk n seed rIdx src) := by
  rw [DY.Trace.getEventAt_eq_1] at hev ⊢
  rcases hat' : (t'.at? idx : Option TREntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat'] at hev; cases hev
  · rw [hat'] at hev; injection hev with hev_eq; subst hev_eq
    by_cases hi : idx < t.length
    · have hi' : idx < t'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le t t' hexp.1)
      have hat₀ : (t.at? idx : Option TREntry) =
          some ⟨.SkippedKeyStored s pk n seed rIdx src⟩ := by
        simp only [DY.Trace.at?, hi, hi', ↓reduceDIte] at hat' ⊢
        rwa [DY.Trace.at_le t t' idx hi hexp.1]
      rw [hat₀]
    · by_cases hi' : idx < t'.length
      · simp only [DY.Trace.at?, hi', ↓reduceDIte] at hat'
        exact False.elim ((hexp.2 idx hi' (Nat.le_of_not_lt hi)).2 _ hat')
      · simp [DY.Trace.at?, hi'] at hat'

private theorem bobLeakInv_of_appendsOnlyExposure {r : ProtocolSetup} {stB : TRState}
    {t t' : ExecTrace} (hpq : OnlyBobPq r t') (hexp : AppendsOnlyExposure t t')
    (hinv : BobLeakInv r stB t) : BobLeakInv r stB t' where
  onlyBobPq := hpq
  allSkippedUsed idx s pk n seed rIdx src hev :=
    let ⟨pqSalt, par, ui, hui⟩ :=
      hinv.allSkippedUsed idx s pk n seed rIdx src
        (skippedKeyStored_pullback_of_appendsOnlyExposure hexp hev)
    ⟨pqSalt, par, ui, eventLoggedAt_mono hexp.1 hui⟩
  uniqueCurr idx st hget hcur := by
    rw [getLocalState_fst_of_appendsOnlyExposure hexp] at hget
    rw [isCurrentSnapshot_of_appendsOnlyExposure hexp] at hcur
    exact hinv.uniqueCurr idx st hget hcur

theorem bobLeakInv_runSteps_invisible {r : ProtocolSetup} {stB : TRState} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      BobLeakInv r stB tr → BobLeakInv r stB (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, tr, hpre, h => by
    obtain ⟨msg, rfl⟩ := step_invisible_eq_network (hpre s List.mem_cons_self)
    have hstep : BobLeakInv r stB ((Step.network msg).next tr) := by
      rw [next_network]
      exact bobLeakInv_of_appendsOnlyExposure
        (onlyBobPq_append_other h.onlyBobPq (NetE msg) rfl)
        (appendsOnlyExposure_append_net tr msg) h
    exact bobLeakInv_runSteps_invisible pre
      (fun x hx => hpre x (List.mem_cons_of_mem _ hx)) hstep

private theorem bobLeakInv_exposeSpqr {r : ProtocolSetup} {stateIdx : Nat}
    {stB : TRState} {tr : ExecTrace} (hinv : BobLeakInv r stB tr) :
    BobLeakInv r stB ((Step.exposeSpqr "bob" stateIdx).next tr) := by
  rw [step_next_exposeSpqr]
  exact bobLeakInv_of_appendsOnlyExposure (onlyBobPq_exposeSpqr hinv.onlyBobPq)
    (exposeSpqr_appendsOnlyExposure "bob" stateIdx tr) hinv

private theorem exposures_refl (tr : ExecTrace) : exposures tr tr = [] := by
  simp [exposures, DY.Libsignal.Composed.Refinement.newIndices]

private theorem stepView_leak_eq_exposures {s : Step} (hleak : s.IsLeak) (tr : ExecTrace) :
    stepView s tr false = exposures tr (s.next tr) := by
  cases s <;> cases hleak <;> (unfold stepView; dsimp only; split <;> rfl)

private theorem getKey_bob_snd {tr : ExecTrace} (stateIdx : Nat) (kind : KeyKind) :
    ((DY.Libsignal.PQXDH.getKey "bob" stateIdx kind).run tr).2.val = tr := by
  have hact : Preserves (fun t => t = tr) (DY.Libsignal.PQXDH.getKey "bob" stateIdx kind) :=
    Preserves.bind (Preserves.getLocalState_pq "bob" stateIdx) fun _ =>
      Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
  exact hact tr rfl

private theorem getKey_bob_none_of_at {tr : ExecTrace} {stateIdx : Nat} {kind : KeyKind}
    (h : ∀ st, (tr.at? stateIdx : Option PQXDHStEntry) = some ⟨⟨"bob", st⟩⟩ → st.kind ≠ kind) :
    ((DY.Libsignal.PQXDH.getKey "bob" stateIdx kind).run tr).1 = none := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd]
  rcases hat : (tr.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
  · rfl
  · by_cases hp' : p' = "bob"
    · subst hp'
      have hne := h st hat
      dsimp only [↓reduceIte]; unfold _root_.guard
      simp [hne, DY.Traceful.run_bind, DY.Traceful.run_failure]
    · simp [hp']

theorem bob_leak_forces_spqr {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {stB : TRState}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {k : HwBytes} {evs : List CliEvent} {vis : List VisEntry}
    (hinv : BobLeakInv r stB tr)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.env (.leak "bob" k) :: evs) vis)
    (hgs : GhostAndSemMatchSetup interp r S g)
    (hNe : r.alice ≠ r.bob)
    (hIkB : k ≠ secretBytes r 1)
    (hSpkB : k ≠ secretBytes r 2)
    (hPqB : k ≠ r.kyberSecB)
    (hRk : k ≠ gamma interp S g stB.rk ∧ k ≠ clamp (gamma interp S g stB.rk))
    (hDhs : k ≠ gamma interp S g stB.dhs ∧ k ≠ clamp (gamma interp S g stB.dhs))
    (hCks : k ≠ gamma interp S g stB.cks ∧ k ≠ clamp (gamma interp S g stB.cks))
    (hCkr : ∀ c ∈ stB.recv,
      k ≠ gamma interp S g c.chainKey ∧ k ≠ clamp (gamma interp S g c.chainKey)) :
    (k = gamma interp S g stB.spqr ∨ k = clamp (gamma interp S g stB.spqr)) ∧
    ∃ tr' ss' vs',
      BobLeakInv r stB tr' ∧
      StepsWF ss' tr' ∧
      MatchesEventsAt interp r S g initIds tr' ss' evs vs' := by
  cases hm with
  | @env _ _ pre s ss' _ _ v vs' hpre_inv hem hrest =>
    have hwf5 := stepsWF_append_right pre hwf
    obtain ⟨_, hloc, hwf_after⟩ := hwf5
    set tr₅ := runSteps pre tr
    have hinv5 : BobLeakInv r stB tr₅ := bobLeakInv_runSteps_invisible pre hpre_inv hinv
    obtain ⟨_, hleak, hparty, hvis_eq, w, hw_single, hbm⟩ := hem
    rw [stepView_leak_eq_exposures hleak tr₅] at hvis_eq
    have hexp_eq : exposures tr₅ (s.next tr₅) = [w] := hvis_eq.symm.trans hw_single
    cases s with
    | compromiseIK p stateIdx =>
      have hp : p = "bob" := hparty p rfl; subst hp
      have hnext_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseIK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability ("bob", stateIdx) tr₅
      by_cases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) =
          some ⟨⟨"bob", { kind := .identity, sk := setupSecret r 1 }⟩⟩
      · have hmove_next : (Move.compromiseIK "bob" stateIdx).next tr₅ =
            (Step.compromiseIK "bob" stateIdx).next tr₅ := by
          rw [hnext_eq]; dsimp only [Move.next, Move.act]; exact run_bind_pure_snd _ tr₅
        have hvis_c := compromise_vis (m := .compromiseIK "bob" stateIdx) (pq := false) rfl hat rfl
        unfold Move.vis at hvis_c; dsimp only [List.nil_append] at hvis_c
        rw [hmove_next, hexp_eq] at hvis_c; cases List.singleton_inj.mp hvis_c.symm
        unfold BytesMatchEntry at hbm; dsimp only [List.map] at hbm
        have hk_eq : gamma interp S g (setupSecret r 1) = k := List.singleton_inj.mp hbm.2
        rw [(gamma_setupSecret interp r S g hgs hNe).2.1] at hk_eq
        exact absurd hk_eq.symm hIkB
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none :=
          getKey_bob_none_of_at fun st hst => by
            rcases hinv5.onlyBobPq stateIdx st hst with rfl | rfl | rfl
            · exact absurd hst hat
            · rintro ⟨⟩
            · rintro ⟨⟩
        have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
    | compromiseSPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnext_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseSPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability ("bob", stateIdx) tr₅
      by_cases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) =
          some ⟨⟨"bob", { kind := .signedPrekey, sk := setupSecret r 2 }⟩⟩
      · have hmove_next : (Move.compromiseSPK "bob" stateIdx).next tr₅ =
            (Step.compromiseSPK "bob" stateIdx).next tr₅ := by
          rw [hnext_eq]; dsimp only [Move.next, Move.act]; exact run_bind_pure_snd _ tr₅
        have hvis_c := compromise_vis (m := .compromiseSPK "bob" stateIdx) (pq := false) rfl hat rfl
        unfold Move.vis at hvis_c; dsimp only [List.nil_append] at hvis_c
        rw [hmove_next, hexp_eq] at hvis_c; cases List.singleton_inj.mp hvis_c.symm
        unfold BytesMatchEntry at hbm; dsimp only [List.map] at hbm
        have hk_eq : gamma interp S g (setupSecret r 2) = k := List.singleton_inj.mp hbm.2
        rw [(gamma_setupSecret interp r S g hgs hNe).2.2.1] at hk_eq
        exact absurd hk_eq.symm hSpkB
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none :=
          getKey_bob_none_of_at fun st hst => by
            rcases hinv5.onlyBobPq stateIdx st hst with rfl | rfl | rfl
            · rintro ⟨⟩
            · exact absurd hst hat
            · rintro ⟨⟩
        have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
    | compromisePQSPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnext_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromisePQSPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability ("bob", stateIdx) tr₅
      by_cases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) =
          some ⟨⟨"bob", { kind := .pqPrekey, sk := setupSecret r 4 }⟩⟩
      · have hmove_next : (Move.compromisePQSPK "bob" stateIdx).next tr₅ =
            (Step.compromisePQSPK "bob" stateIdx).next tr₅ := by
          rw [hnext_eq]; dsimp only [Move.next, Move.act]; exact run_bind_pure_snd _ tr₅
        have hvis_c :=
          compromise_vis (m := .compromisePQSPK "bob" stateIdx) (pq := true) rfl hat rfl
        unfold Move.vis at hvis_c; dsimp only [List.nil_append] at hvis_c
        rw [hmove_next, hexp_eq] at hvis_c; cases List.singleton_inj.mp hvis_c.symm
        unfold BytesMatchEntry at hbm; dsimp only [↓reduceIte] at hbm
        exact absurd hbm.2 hPqB
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none :=
          getKey_bob_none_of_at fun st hst => by
            rcases hinv5.onlyBobPq stateIdx st hst with rfl | rfl | rfl
            · rintro ⟨⟩
            · rintro ⟨⟩
            · exact absurd hst hat
        have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
    | compromiseOPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .oneTimePrekey).run tr₅).1 = none :=
        getKey_bob_none_of_at fun st hst => by
          rcases hinv5.onlyBobPq stateIdx st hst with rfl | rfl | rfl <;> rintro ⟨⟩
      have hnext_eq : (Step.compromiseOPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseOPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability ("bob", stateIdx) tr₅
      have htr_eq : (Step.compromiseOPK "bob" stateIdx).next tr₅ = tr₅ := by
        rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseOPK
        rw [run_bind_snd, hnone, getKey_bob_snd]
      rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
    | exposeSkipped skIdx =>
      dsimp only [Step.LocalOk] at hloc; unfold isSkippedChainCurrent at hloc
      rcases hev : tr₅.getEventAt TREvent skIdx with _ | ev
      · rw [hev] at hloc; cases hloc
      · rw [hev] at hloc
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          obtain ⟨pqSalt, par, ui, hui⟩ := hinv5.allSkippedUsed skIdx s pk n seed rIdx src hev
          have hUsedTrue : receiverKeyUsedB tr₅ s seed n rIdx = true :=
            receiverKeyUsedB_true_of_loggedAt hui
          have hnext_eq : (Step.exposeSkipped skIdx).next tr₅ =
              ((DY.Libsignal.TripleRatchet.exposeSkipped skIdx).run tr₅).2.val :=
            stepIn_next DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr₅
          have htr_eq : (Step.exposeSkipped skIdx).next tr₅ = tr₅ := by
            rw [hnext_eq]; unfold DY.Libsignal.TripleRatchet.exposeSkipped
            rw [DY.Trace.getEventAt_eq_1] at hev
            simp only [Traceful.run_bind, DY.getEntry_eq_1, Traceful.run_mk]
            rcases hat_sk : (tr₅.at? skIdx : Option TREntry) with _ | ⟨⟨ev_sk⟩⟩
            · rfl
            · rw [hat_sk] at hev; injection hev with hev'; subst hev'
              simp only [DY.Libsignal.TripleRatchet.guardTrace, Traceful.run_bind,
                Traceful.run_mk, hUsedTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
        | _ => cases hloc
    | exposeKey me stateIdx kc =>
      have hme : me = "bob" := hparty me rfl; subst hme
      dsimp only [Step.LocalOk] at hloc
      rcases hget : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
          Traceful TRState).run tr₅).1 with _ | st
      · have htr_eq : (Step.exposeKey "bob" stateIdx kc).next tr₅ = tr₅ := by
          rw [step_next_exposeKey]; unfold DY.Libsignal.TripleRatchet.exposeKey
          rw [run_bind_snd, hget, getLocalState_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
      · have hst_eq := hinv5.uniqueCurr stateIdx st hget hloc; subst st
        have hmove_eq : exposures tr₅ ((Step.exposeKey "bob" stateIdx kc).next tr₅) =
            Move.vis (.exposeKey "bob" stateIdx kc) tr₅ := by
          unfold Move.vis; rw [List.nil_append, exposeKey_next_eq, step_next_exposeKey]
        cases kc with
        | rk =>
          rw [hmove_eq, visOf_exposeKey_rk hget] at hexp_eq; cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm; cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hRk.1 h; exact hRk.2 h)
        | dhs =>
          rw [hmove_eq, visOf_exposeKey_dhs hget] at hexp_eq; cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm; cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hDhs.1 h; exact hDhs.2 h)
        | cks =>
          rw [hmove_eq, visOf_exposeKey_cks hget] at hexp_eq; cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm; cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hCks.1 h; exact hCks.2 h)
        | ckr pk =>
          rcases hf : findRecvChain stB.recv pk with _ | c
          · have htr_eq : (Step.exposeKey "bob" stateIdx (.ckr pk)).next tr₅ = tr₅ := by
              rw [step_next_exposeKey]; unfold DY.Libsignal.TripleRatchet.exposeKey
              rw [run_bind_snd, hget, getLocalState_snd]; simp [hf, DY.Traceful.run_failure]
            rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
          · have hc_mem : c ∈ stB.recv := List.mem_of_find?_eq_some hf
            rw [hmove_eq, visOf_exposeKey_ckr hget hf] at hexp_eq
            cases List.singleton_inj.mp hexp_eq.symm
            obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm; cases List.singleton_inj.mp ht_eq.symm
            exact absurd hkb (by
              rintro (h | h)
              · exact (hCkr c hc_mem).1 h
              · exact (hCkr c hc_mem).2 h)
    | exposeSpqr me stateIdx =>
      have hme : me = "bob" := hparty me rfl; subst hme
      dsimp only [Step.LocalOk] at hloc
      rcases hget : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
          Traceful TRState).run tr₅).1 with _ | st
      · have htr_eq : (Step.exposeSpqr "bob" stateIdx).next tr₅ = tr₅ := by
          rw [step_next_exposeSpqr]; unfold DY.Libsignal.TripleRatchet.exposeSpqr
          rw [run_bind_snd, hget, getLocalState_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
      · have hst_eq := hinv5.uniqueCurr stateIdx st hget hloc; subst st
        have hmove_eq : exposures tr₅ ((Step.exposeSpqr "bob" stateIdx).next tr₅) =
            Move.vis (.exposeSpqr "bob" stateIdx) tr₅ := by
          unfold Move.vis; rw [List.nil_append, exposeSpqr_next_eq, step_next_exposeSpqr]
        rw [hmove_eq, visOf_exposeSpqr hget] at hexp_eq; cases List.singleton_inj.mp hexp_eq.symm
        obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm; cases List.singleton_inj.mp ht_eq.symm
        exact ⟨hkb, _, ss', vs', bobLeakInv_exposeSpqr hinv5, hwf_after, hrest⟩
    | network _ | registerIdentity _ | registerCorruptIdentity _ _ | genSignedPrekey _ _
    | genPQPrekey _ _ | genOneTimePrekey _ | aliceStart _ _ _ _ _ | bobStart _ _ _ _ _ _ _
    | messageEncrypt _ _ _ _ | messageEncryptAbort _ _ | messageDecrypt _ _ _ _ _
    | messageDecryptSkipped _ _ _ _ _ _ | breakDH | breakKEM | invertDH _ | invertKEM _ =>
      cases hleak

theorem ne_and_ne_clamp_of_len {k y : HwBytes}
    (hk : k.length ≠ 32) (hy : y.length = 32) :
    k ≠ y ∧ k ≠ clamp y :=
  ⟨fun h => hk (h ▸ hy), fun h => hk (by rw [h, clamp_length]; exact hy)⟩

/-- Derives `False` from two consecutive `"bob"` leaks `k1` (`32` bytes, distinct from Bob's setup
and active DR keys) and `k2` (`≠ 32` bytes, distinct from `r.kyberSecB`). -/
theorem bob_double_leak_contradiction {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {stB : TRState}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {k1 k2 : HwBytes} {evs : List CliEvent} {vis : List VisEntry}
    (hinv : BobLeakInv r stB tr)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss
      (.env (.leak "bob" k1) :: .env (.leak "bob" k2) :: evs) vis)
    (hgs : GhostAndSemMatchSetup interp r S g)
    (hNe : r.alice ≠ r.bob)
    (hk1_len : k1.length = 32) (hk2_len : k2.length ≠ 32)
    (hIkB1 : k1 ≠ secretBytes r 1) (hSpkB1 : k1 ≠ secretBytes r 2)
    (hPqB1 : k1 ≠ r.kyberSecB) (hPqB2 : k2 ≠ r.kyberSecB)
    (hRk1 : k1 ≠ gamma interp S g stB.rk ∧ k1 ≠ clamp (gamma interp S g stB.rk))
    (hDhs1 : k1 ≠ gamma interp S g stB.dhs ∧ k1 ≠ clamp (gamma interp S g stB.dhs))
    (hCks1 : k1 ≠ gamma interp S g stB.cks ∧ k1 ≠ clamp (gamma interp S g stB.cks))
    (hCkr1 : ∀ c ∈ stB.recv,
      k1 ≠ gamma interp S g c.chainKey ∧ k1 ≠ clamp (gamma interp S g c.chainKey))
    (hIkBLen : (secretBytes r 1).length = 32)
    (hSpkBLen : (secretBytes r 2).length = 32)
    (hRkLen : (gamma interp S g stB.rk).length = 32)
    (hDhsLen : (gamma interp S g stB.dhs).length = 32)
    (hCksLen : (gamma interp S g stB.cks).length = 32)
    (hCkrLen : ∀ c ∈ stB.recv, (gamma interp S g c.chainKey).length = 32) :
    False := by
  obtain ⟨hspqr1, tr', ss', vs', hinv', hwf', hm'⟩ :=
    bob_leak_forces_spqr hinv hwf hm hgs hNe hIkB1 hSpkB1 hPqB1 hRk1 hDhs1 hCks1 hCkr1
  have hspqr_len32 : (gamma interp S g stB.spqr).length = 32 := by
    rcases hspqr1 with h | h
    · exact (congrArg List.length h).symm.trans hk1_len
    · rw [← clamp_length]; exact (congrArg List.length h).symm.trans hk1_len
  obtain ⟨hspqr2, _⟩ :=
    bob_leak_forces_spqr hinv' hwf' hm' hgs hNe
      (ne_and_ne_clamp_of_len hk2_len hIkBLen).1
      (ne_and_ne_clamp_of_len hk2_len hSpkBLen).1
      hPqB2
      (ne_and_ne_clamp_of_len hk2_len hRkLen)
      (ne_and_ne_clamp_of_len hk2_len hDhsLen)
      (ne_and_ne_clamp_of_len hk2_len hCksLen)
      (fun c hc => ne_and_ne_clamp_of_len hk2_len (hCkrLen c hc))
  rcases hspqr2 with h | h
  · exact hk2_len ((congrArg List.length h).trans hspqr_len32)
  · exact hk2_len ((congrArg List.length h).trans ((clamp_length _).trans hspqr_len32))

end Symbolic.BugInjection.Proofs.NaturalRealCommon.RealPeelKit
