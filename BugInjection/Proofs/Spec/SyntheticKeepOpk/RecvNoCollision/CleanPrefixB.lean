/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanGhost
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
public import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
public import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
public import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Clean-Prefix Trace Invariants (`CleanPrefixB.lean`)

1. Instantiates `PkiUnchanged` (threshold `26` on `t4Opk`) and `NoNewPartyState` via `PeelAgreeKit`.
2. `HSSidBound`, `SessionAliceDone`, and `ActiveAliceSt`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixB

open scoped DY.Libsignal.Composed
open DY (Bytes Participant Traceful ExecTrace ExecTraceTypes TraceEntryHas)
open DY.DiffieHellman (dhPk)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState AliceHandshakeOut serializedIk pqxdhKdf pqxdhIkm agree)
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo isCurrentSnapshot spqrA2B)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   StepsWF MatchesEventsAt gamma runSteps pendingPreKey randTerm)
open Symbolic.Swarm.COMPOSED.CompTrace
  (TRStEntry RndE NetE TRStE PQEvE CEvE TREvE at?_append_cases proj_inj_eq)
open Symbolic.Swarm.CREF
  (bks_lt_length_of_at? bks_getEventAt_of_le aliceStartState aliceStartTrOfOut
   length_aliceStartTrOfOut getEventAt_pq_aliceStartTrOfOut)
open Symbolic.Swarm.CREF.TR
  (gamma_dhPk gamma_kemEncap_fst gamma_kemEncap_snd gamma_serializedIk
   gamma_agree gamma_pqxdhIkm gamma_pqxdhKdf gamma_spqrParams_a2b)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd encSt aliceOutOpk aliceSt StT)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (t4Opk t4Opk_length ikA ikB spkB pqskB opkB)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (trace0 ev ev_not_rejected trace0_take_succ)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens encTrGen append_len)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit
  (StateBytesAgree spqrStateAgree_init createChain_gamma_congr PeeledCall
   peel_non runSteps_network_preserves preserves_party_step pin_current_snapshot)

attribute [local irreducible] WitnessParse.ev

public theorem stateBytesAgree_aliceStartOpk {interp : CryptoProofLib.Refinement.ExternInterpretation}
    (hEq : ExternCryptoLawsHold interp) {S : OpaqueSymbolSemantics} {g g' : Ghost}
    {tr trClean : ExecTrace} {ik_a ik_b_pk spk_pk pq_pk opk_pk dhs_a dhs_clean : Bytes}
    (hikA : gamma interp S g ik_a = gamma interp S g' ikA)
    (hikB : gamma interp S g ik_b_pk = gamma interp S g' (dhPk ikB))
    (hspk : gamma interp S g spk_pk = gamma interp S g' (dhPk spkB))
    (hpq : gamma interp S g pq_pk = gamma interp S g' (DY.PQKem.kemPk pqskB))
    (hopk : gamma interp S g opk_pk = gamma interp S g' (dhPk opkB))
    (hek : gamma interp S g (rnd tr.length 32) = gamma interp S g' (rnd trClean.length 32))
    (he : gamma interp S g (rnd (tr.length + 1) 32) = gamma interp S g' (rnd (trClean.length + 1) 32))
    (hdhs : gamma interp S g dhs_a = gamma interp S g' dhs_clean) :
    let o_ss := aliceOutOpk tr ik_a ik_b_pk spk_pk pq_pk opk_pk
    let o_cl := aliceOutOpk trClean ikA (dhPk ikB) (dhPk spkB) (DY.PQKem.kemPk pqskB) (dhPk opkB)
    gamma interp S g o_ss.ek = gamma interp S g' o_cl.ek ∧
    gamma interp S g o_ss.ct = gamma interp S g' o_cl.ct ∧
    StateBytesAgree interp S g g' (aliceSt "bob" o_ss dhs_a) (aliceSt "bob" o_cl dhs_clean) := by
  intro o_ss o_cl
  have hek_pk : gamma interp S g o_ss.ek = gamma interp S g' o_cl.ek := by
    show gamma interp S g (dhPk (rnd tr.length 32)) = gamma interp S g' (dhPk (rnd trClean.length 32))
    rw [gamma_dhPk, gamma_dhPk, hek]
  have hct_eq : gamma interp S g o_ss.ct = gamma interp S g' o_cl.ct := by
    show gamma interp S g (DY.PQKem.kemEncap pq_pk (rnd (tr.length + 1) 32)).1 =
      gamma interp S g' (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (rnd (trClean.length + 1) 32)).1
    rw [gamma_kemEncap_fst, gamma_kemEncap_fst, hpq, he]
  have hss_eq : gamma interp S g (DY.PQKem.kemEncap pq_pk (rnd (tr.length + 1) 32)).2 =
      gamma interp S g' (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (rnd (trClean.length + 1) 32)).2 := by
    rw [gamma_kemEncap_snd, gamma_kemEncap_snd, hpq, he]
  have hikm : gamma interp S g (pqxdhIkm (agree spk_pk ik_a) (agree ik_b_pk (rnd tr.length 32))
        (agree spk_pk (rnd tr.length 32)) (some (agree opk_pk (rnd tr.length 32)))
        (DY.PQKem.kemEncap pq_pk (rnd (tr.length + 1) 32)).2) =
      gamma interp S g' (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (rnd trClean.length 32))
        (agree (dhPk spkB) (rnd trClean.length 32)) (some (agree (dhPk opkB) (rnd trClean.length 32)))
        (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (rnd (trClean.length + 1) 32)).2) := by
    rw [gamma_pqxdhIkm, gamma_pqxdhIkm]; dsimp only [Option.map]
    rw [gamma_agree interp hEq, gamma_agree interp hEq, gamma_agree interp hEq, gamma_agree interp hEq,
        gamma_agree interp hEq, gamma_agree interp hEq, gamma_agree interp hEq, gamma_agree interp hEq,
        hikA, hikB, hspk, hopk, hek, hss_eq]
  have hkdf1 := gamma_pqxdhKdf interp S g (pqxdhIkm (agree spk_pk ik_a) (agree ik_b_pk (rnd tr.length 32))
    (agree spk_pk (rnd tr.length 32)) (some (agree opk_pk (rnd tr.length 32)))
    (DY.PQKem.kemEncap pq_pk (rnd (tr.length + 1) 32)).2)
  have hkdf2 := gamma_pqxdhKdf interp S g' (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (rnd trClean.length 32))
    (agree (dhPk spkB) (rnd trClean.length 32)) (some (agree (dhPk opkB) (rnd trClean.length 32)))
    (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (rnd (trClean.length + 1) 32)).2)
  rw [hikm] at hkdf1
  have hcc := createChain_gamma_congr hEq (hkdf1.1.trans hkdf2.1.symm) hspk hdhs
  refine ⟨hek_pk, hct_eq, ?_, ?_, hcc.1, hcc.2, hdhs, ?_, rfl, rfl⟩
  · show gamma interp S g (serializedIk (dhPk ik_a)) = gamma interp S g' (serializedIk (dhPk ikA))
    rw [gamma_serializedIk, gamma_serializedIk, gamma_dhPk, gamma_dhPk, hikA]
  · show gamma interp S g (serializedIk ik_b_pk) = gamma interp S g' (serializedIk (dhPk ikB))
    rw [gamma_serializedIk, gamma_serializedIk, hikB]
  · refine spqrStateAgree_init spqrA2B (hkdf1.2.2.trans hkdf2.2.2.symm) ?_
    unfold spqrA2B; rw [gamma_spqrParams_a2b, gamma_spqrParams_a2b]

public abbrev evsRange : Nat → Nat → List DY.Libsignal.HwEvents.CliEvent := PeelAgreeKit.evsRangeOf ev
public abbrev PeeledValid := PeelAgreeKit.PeeledValidOf ev

public theorem trace0_take_eq_evsRange {k : Nat} (hk : k ≤ 6) : trace0.take k = evsRange 0 k :=
  PeelAgreeKit.take_eq_evsRangeOf (fun h => trace0_take_succ h) hk

public theorem peel_evsRange {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {visAll : List VisEntry}
    (n j : Nat) {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (hjn : j + n ≤ 6) (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (evsRange j (j + n)) vis)
    (hsub : ∀ w ∈ vis, w ∈ visAll) :
    ∃ cs : List PeeledCall, cs.length = n ∧ PeeledValid interp r S g visAll j initIds tr cs ss :=
  PeelAgreeKit.peel_evsRangeOf ev_not_rejected n j hjn hwf hm hsub

@[expose] public def sendCallOf : Nat → Nat | 0 => 1 | _ => 4
@[expose] public def stepCoinLen : Step → Nat | .messageEncrypt _ _ cl _ => cl | _ => 0
@[expose] public def clsOfCalls (cs : List PeeledCall) (s : Nat) : Nat :=
  match cs[sendCallOf s]? with | some c => stepCoinLen c.s | none => 0

public theorem validCoinLens_clsOfCalls {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {visAll : List VisEntry}
    {j : Nat} {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {cs : List PeeledCall} {ss : List Step}
    (hpv : PeeledValid interp r S g visAll j initIds tr cs ss) : ValidCoinLens (clsOfCalls cs) := by
  have hAt : ∀ s : Nat, clsOfCalls cs s = 0 ∨ clsOfCalls cs s = 32 ∨ clsOfCalls cs s = 64 := fun s => by
    unfold clsOfCalls; rcases hget : cs[sendCallOf s]? with _ | c
    · exact Or.inl rfl
    · dsimp only
      obtain ⟨_, hlok⟩ := PeelAgreeKit.peeledValidOf_localOk_at hpv (sendCallOf s) c hget
      cases hs : c.s with | messageEncrypt _ _ _ _ => rw [hs] at hlok; exact hlok.1 | _ => exact Or.inl rfl
  exact ⟨hAt 0, hAt 1⟩

public abbrev PQStEntry := PeelAgreeKit.PQStEntry
public abbrev PQEvEntry := PeelAgreeKit.PQEvEntry
public abbrev CEvEntry := PeelAgreeKit.CEvEntry
public abbrev at?_of_le_lt := @PeelAgreeKit.at?_of_le_lt

/-! ## 1. `PkiUnchanged` on `t4Opk` (Threshold `26`) and `NoNewPartyState` -/

public abbrev PkiUnchanged : ExecTrace → Prop := PeelAgreeKit.PkiUnchangedAt t4Opk 26

public theorem pkiUnchanged_t4Opk : PkiUnchanged t4Opk :=
  PeelAgreeKit.pkiUnchangedAt_base t4Opk_length

public theorem pkiUnchanged_runSteps_network :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) → PkiUnchanged tr → PkiUnchanged (runSteps pre tr) :=
  PeelAgreeKit.pkiUnchangedAt_runSteps_network

public theorem pkiUnchanged_step_party {s : Step} {tr : ExecTrace}
    (hcls : s.cls = .party) (hpki : PkiUnchanged tr) : PkiUnchanged (s.next tr) :=
  PeelAgreeKit.pkiUnchangedAt_step_party hcls hpki

public theorem pki_pin_st {tr : ExecTrace} (hpki : PkiUnchanged tr)
    {i : Nat} {p : Participant} {kst : PQXDHState}
    (hat : (tr.at? i : Option PQStEntry) = some ⟨⟨p, kst⟩⟩) :
    (p = "alice" ∧ kst = { kind := .identity, sk := ikA }) ∨
    (p = "bob" ∧ kst = { kind := .identity, sk := ikB }) ∨
    (p = "bob" ∧ kst = { kind := .signedPrekey, sk := spkB }) ∨
    (p = "bob" ∧ kst = { kind := .pqPrekey, sk := pqskB }) ∨
    (p = "bob" ∧ kst = { kind := .oneTimePrekey, sk := opkB }) := by
  by_cases hlt : i < 26
  · rw [at?_of_le_lt hpki.1 (by rwa [t4Opk_length])] at hat; exact PeelAgreeKit.t4Opk_pqSt_cases hat
  · exact False.elim (hpki.2.1 i p kst (by omega) hat)

public theorem pki_pin_reg {tr : ExecTrace} (hpki : PkiUnchanged tr)
    {i : Nat} {p : Participant} {pk vk : Bytes} {c : Bool}
    (hat : (tr.at? i : Option PQEvEntry) = some ⟨.IdentityRegistered p pk vk c⟩) :
    (p = "alice" ∧ pk = dhPk ikA ∧ vk = DY.Signature.vk ikA) ∨
    (p = "bob" ∧ pk = dhPk ikB ∧ vk = DY.Signature.vk ikB) := by
  by_cases hlt : i < 26
  · rw [at?_of_le_lt hpki.1 (by rwa [t4Opk_length])] at hat; exact PeelAgreeKit.t4Opk_pqReg_cases hat
  · exact False.elim (hpki.2.2 i p pk vk c (by omega) hat)

public abbrev NoNewPartyState := PeelAgreeKit.NoNewPartyState
public abbrev noNewPartyState_runSteps_network := @PeelAgreeKit.noNewPartyState_runSteps_network
public abbrev noNewPartyState_step_other := @PeelAgreeKit.noNewPartyState_step_other

/-! ## 2. `HSSidBound`, `SessionAliceDone`, and `ActiveAliceSt` -/

@[expose] public def HSSidBound (tr : ExecTrace) : Prop :=
  ∀ i s d, tr.getEventAt ComposedEvent i = some (.HandshakeSession s d) →
    s.me ≠ "alice" ∨ ∃ ts rk, ts < tr.length ∧ s.sid = DY.Concat.concat (dhPk (rnd ts 32)) rk

public theorem hsSidBound_t4Opk : HSSidBound t4Opk := by
  intro i s d hget; simp only [DY.Trace.getEventAt_eq_1] at hget
  rcases hat : (t4Opk.at? i : Option CEvEntry) with _ | ev0
  · rw [hat] at hget; cases hget
  · exact False.elim (PeelAgreeKit.t4Opk_no_entry
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hat)

private theorem hsSidBound_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : HSSidBound tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option CEvEntry) = none) :
    HSSidBound (tr.append e) := by
  intro i s d hget; simp only [DY.Trace.getEventAt_eq_1] at hget
  rcases hat : ((tr.append e).at? i : Option CEvEntry) with _ | ev0
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; injection hget with hev
    rcases h i s d (by simp [DY.Trace.getEventAt_eq_1, peel_non hnone hat, hev]) with
      hme | ⟨ts, rk, hts, hsid⟩
    · exact Or.inl hme
    · exact Or.inr ⟨ts, rk, by rw [append_len]; omega, hsid⟩

public theorem hsSidBound_runSteps_network :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) → HSSidBound tr → HSSidBound (runSteps pre tr) :=
  runSteps_network_preserves fun m _ h => hsSidBound_append_non h (NetE m) rfl

public theorem hsSidBound_aliceStartTrOfOut {tr : ExecTrace} {b : Participant} {o : AliceHandshakeOut}
    (h0 : HSSidBound tr) : HSSidBound (aliceStartTrOfOut tr "alice" b o) := by
  unfold aliceStartTrOfOut; dsimp only; refine hsSidBound_append_non ?_ _ rfl
  let tr7 := (((((((tr.append (Symbolic.Swarm.CREF.TR.RndE 32)).append
    (Symbolic.Swarm.CREF.TR.RndE 32)).append (Symbolic.Swarm.CREF.TR.RndE 32)).append
    (Symbolic.Swarm.CREF.TR.NetE o.ek)).append (Symbolic.Swarm.CREF.TR.NetE o.ct)).append
    (Symbolic.Swarm.CREF.TR.EvE
      (.AliceDone "alice" b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (DY.ProtocolEvent.ExecEntryT.mk
      (TREvent.InitSession "alice" b (dhPk (randTerm (tr.length + 2) 32)) o.spk)))
  have h7 : HSSidBound tr7 :=
    hsSidBound_append_non (hsSidBound_append_non (hsSidBound_append_non
      (hsSidBound_append_non (hsSidBound_append_non (hsSidBound_append_non
        (hsSidBound_append_non h0 _ rfl) _ rfl) _ rfl) _ rfl) _ rfl) _ rfl) _ rfl
  intro i s d hget; simp only [DY.Trace.getEventAt_eq_1] at hget
  rcases hat : ((tr7.append (DY.ProtocolEvent.ExecEntryT.mk
      (ComposedEvent.HandshakeSession ((aliceStartState tr b o).sessionInfo "alice")
        (tr.length + 5)))).at? i : Option CEvEntry) with _ | ev0
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; injection hget with hev
    rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
    · rcases h7 i s d (by simp [DY.Trace.getEventAt_eq_1, hat0, hev]) with
        hme | ⟨ts, rk, hts, hsid⟩
      · exact Or.inl hme
      · dsimp only [tr7] at hts; simp only [append_len] at hts ⊢
        exact Or.inr ⟨ts, rk, by omega, hsid⟩
    · simp only [proj_inj_eq, Option.some.injEq] at hproj
      subst hproj; injection hev with hs_eq _; subst hs_eq
      exact Or.inr ⟨tr.length + 2, o.keys.rk, by simp only [append_len]; omega, rfl⟩

public theorem hsSidBound_encTrGen {tr : ExecTrace} {me : Participant} {stH cl : Nat}
    {st : TRState} {pq : Bytes} (h0 : HSSidBound tr) :
    HSSidBound (encTrGen tr me stH cl st pq) := by
  unfold encTrGen; dsimp only
  iterate 7 refine hsSidBound_append_non ?_ _ rfl
  exact h0

public theorem hsSidBound_step_other {s : Step} {tr : ExecTrace}
    (hcls : s.cls = .party) (hne : s.party? ≠ some "alice") (h0 : HSSidBound tr) :
    HSSidBound (s.next tr) :=
  preserves_party_step hcls h0
    (fun n _ h => hsSidBound_append_non h (RndE n) rfl)
    (fun m _ h => hsSidBound_append_non h (NetE m) rfl)
    (fun p st _ _ h => hsSidBound_append_non h (TRStE p st) rfl)
    (fun ev0 _ _ h => hsSidBound_append_non h (PQEvE ev0) rfl)
    (fun p st d t hp h i s' d' hget => by
      simp only [DY.Trace.getEventAt_eq_1] at hget
      rcases hat : ((t.append (CEvE (.HandshakeSession (st.sessionInfo p) d))).at? i :
          Option CEvEntry) with _ | ev0
      · rw [hat] at hget; cases hget
      · rw [hat] at hget; injection hget with hev
        rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
        · rcases h i s' d' (by simp [DY.Trace.getEventAt_eq_1, hat0, hev]) with
            hme | ⟨ts, rk, hts, hsid⟩
          · exact Or.inl hme
          · exact Or.inr ⟨ts, rk, by rw [append_len]; omega, hsid⟩
        · simp only [CEvE, proj_inj_eq, Option.some.injEq] at hproj
          subst hproj; injection hev with hs_eq _; subst hs_eq
          exact Or.inl (fun hm => hne (by rw [hp]; exact congrArg some hm)))
    (fun ev0 _ h => hsSidBound_append_non h (TREvE ev0) rfl)

@[expose] public def SessionAliceDone (s0 : SessionInfo) (ek0 ct0 : Bytes) (tr : ExecTrace) : Prop :=
  ∀ i d, tr.getEventAt ComposedEvent i = some (.HandshakeSession s0 d) →
    d < tr.length ∧
    ∃ a b ik1 ik2 spk pq opk keys,
      tr.getEventAt PQXDHEvent d = some (.AliceDone a b ik1 ik2 spk pq opk ek0 ct0 keys)

private theorem sessionAliceDone_runSteps_network {s0 : SessionInfo} {ek0 ct0 : Bytes} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      SessionAliceDone s0 ek0 ct0 tr → SessionAliceDone s0 ek0 ct0 (runSteps pre tr) :=
  runSteps_network_preserves fun m tr h i d hget => by
    simp only [DY.Trace.getEventAt_eq_1] at hget
    rcases hat : ((tr.append (NetE m)).at? i : Option CEvEntry) with _ | ev0
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; injection hget with hev
      obtain ⟨hd_lt, a, b, ik1, ik2, spk, pq, opk, keys, hpq⟩ :=
        h i d (by simp [DY.Trace.getEventAt_eq_1, peel_non rfl hat, hev])
      exact ⟨by rw [append_len]; omega, a, b, ik1, ik2, spk, pq, opk, keys,
        by rwa [bks_getEventAt_of_le PQXDHEvent (DY.Trace.append_le tr (NetE m)) hd_lt]⟩

public theorem sessionAliceDone_aliceStartTrOfOut {tr : ExecTrace} {b : Participant}
    {o : AliceHandshakeOut} (hSid : HSSidBound tr) :
    SessionAliceDone ((aliceStartState tr b o).sessionInfo "alice") o.ek o.ct
      (aliceStartTrOfOut tr "alice" b o) := by
  let s0 := (aliceStartState tr b o).sessionInfo "alice"
  let tr' := aliceStartTrOfOut tr "alice" b o
  have hle : tr ≤ tr' := by
    dsimp only [tr', aliceStartTrOfOut]
    iterate 8 refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)
    exact DY.Trace.append_le _ _
  have hlen := length_aliceStartTrOfOut tr "alice" b o
  have hpq5 := (getEventAt_pq_aliceStartTrOfOut tr "alice" b o).2.2.2.2.2.1
  intro i d hget
  by_cases hlt : i < tr.length
  · exfalso; rw [bks_getEventAt_of_le ComposedEvent hle hlt] at hget
    rcases hSid i s0 d hget with hme | ⟨ts, rk, hts, hsid⟩
    · exact hme rfl
    · have hdhs := congrArg DY.Concat.Concat.SubF.lhs (DY.BytesView.pack_inj.mp
        (show (({ lhs := dhPk (rnd (tr.length + 2) 32), rhs := o.keys.rk } :
                DY.Concat.Concat.SubF Bytes).pack) =
              (({ lhs := dhPk (rnd ts 32), rhs := rk } :
                DY.Concat.Concat.SubF Bytes).pack) from hsid))
      have hts_eq := PeelAgreeKit.dhPk_rnd_inj hdhs
      omega
  · simp only [DY.Trace.getEventAt_eq_1] at hget
    rcases hat : (tr'.at? i : Option CEvEntry) with _ | ev0
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; injection hget with hev
      dsimp only [tr', aliceStartTrOfOut] at hat
      rcases at?_append_cases hat with ⟨_, hat8⟩ | ⟨_, hp8⟩
      · rcases at?_append_cases hat8 with ⟨_, hat7⟩ | ⟨_, hp7⟩
        · exfalso; iterate 7 replace hat7 := peel_non rfl hat7
          exact hlt (bks_lt_length_of_at? hat7)
        · simp only [proj_inj_eq, Option.some.injEq] at hp7
          subst hp7; injection hev with _ hd_eq; subst hd_eq
          exact ⟨by rw [hlen]; omega, "alice", b, o.ikA, o.ikB, o.spk, o.pqpk, o.opk, o.keys, hpq5⟩
      · cases hp8

public theorem pendingPreKey_eq_of_sessionAliceDone {stP : TRState} {ek0 ct0 : Bytes}
    {tr : ExecTrace} {stateIdx : Nat} {ek ct : Bytes}
    (hat_st : (tr.at? stateIdx : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩)
    (hsad : SessionAliceDone (stP.sessionInfo "alice") ek0 ct0 tr)
    (hpend : pendingPreKey tr stateIdx = some (ek, ct)) : ek = ek0 ∧ ct = ct0 := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
    DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hpend
  rw [hat_st] at hpend; dsimp only [Option.map] at hpend
  split at hpend
  · cases hpend
  · obtain ⟨ev_pq, hmem, hev_pq⟩ := List.exists_of_findSome?_eq_some hpend
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hmem
    rcases hce : tr.getEventAt ComposedEvent i with _ | ⟨s, d⟩
    · rw [hce] at hi; cases hi
    · rw [hce] at hi; dsimp only at hi; split at hi
      · next hs_eq =>
        subst hs_eq; obtain ⟨_, _, _, _, _, _, _, _, _, hpq⟩ := hsad i d hce
        rw [hpq] at hi; injection hi with hi_eq; subst hi_eq
        simp only [Option.some.injEq, Prod.mk.injEq] at hev_pq
        exact ⟨hev_pq.1.symm, hev_pq.2.symm⟩
      · cases hi

@[expose] public def ActiveAliceSt (interp : CryptoProofLib.Refinement.ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g g' : Ghost)
    (ek0 ct0 : Bytes) (stClean : TRState) (tr : ExecTrace) : Prop :=
  (∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) ∧
  ∃ idxP stP,
    (tr.at? idxP : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩ ∧
    (∀ j st, idxP < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"alice", st⟩⟩) ∧
    StateBytesAgree interp S g g' stP stClean ∧
    SessionAliceDone (stP.sessionInfo "alice") ek0 ct0 tr

public theorem activeAliceSt_pin_state {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost}
    {ek0 ct0 : Bytes} {stClean : TRState} {tr : ExecTrace} {stateIdx : Nat} {st : TRState}
    (hinv : ActiveAliceSt interp S g g' ek0 ct0 stClean tr)
    (hst : ((DY.PersistentLocalState.getLocalState "alice" stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) :
    st.initiator = true ∧ StateBytesAgree interp S g g' st stClean ∧
    SessionAliceDone (st.sessionInfo "alice") ek0 ct0 tr := by
  obtain ⟨hrole, idxP, stP, hatP, hmaxP, hagree, hsad⟩ := hinv
  obtain ⟨rfl, rfl⟩ := pin_current_snapshot hatP hmaxP hrole hst hcur
  exact ⟨hrole _ _ hatP, hagree, hsad⟩

public theorem activeAliceSt_init {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost}
    {ek0 ct0 : Bytes} {stClean : TRState} {tr tr' : ExecTrace}
    (hrole_prev : ∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true)
    (hle : tr ≤ tr') {idxP' : Nat} {stP' : TRState}
    (hge : tr.length ≤ idxP')
    (hat' : (tr'.at? idxP' : Option TRStEntry) = some ⟨⟨"alice", stP'⟩⟩)
    (huniq : ∀ j st, tr.length ≤ j →
      (tr'.at? j : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → j = idxP' ∧ st = stP')
    (hinit' : stP'.initiator = true)
    (hagree' : StateBytesAgree interp S g g' stP' stClean)
    (hsad' : SessionAliceDone (stP'.sessionInfo "alice") ek0 ct0 tr') :
    ActiveAliceSt interp S g g' ek0 ct0 stClean tr' :=
  ⟨fun i st hat => by
     by_cases hlt : i < tr.length
     · rw [at?_of_le_lt hle hlt] at hat; exact hrole_prev i st hat
     · obtain ⟨_, rfl⟩ := huniq i st (Nat.le_of_not_lt hlt) hat; exact hinit',
   idxP', stP', hat',
   fun j st hj hat => by obtain ⟨hj_eq, _⟩ := huniq j st (by omega) hat; omega,
   hagree', hsad'⟩

public theorem activeAliceSt_runSteps_network {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost}
    {ek0 ct0 : Bytes} {stClean : TRState} {pre : List Step} {tr : ExecTrace}
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (h0 : ActiveAliceSt interp S g g' ek0 ct0 stClean tr) :
    ActiveAliceSt interp S g g' ek0 ct0 stClean (runSteps pre tr) := by
  obtain ⟨hrole, idxP, stP, hatP, hmaxP, hagree, hsad⟩ := h0
  have hnn := noNewPartyState_runSteps_network (party := "alice") pre tr hnet
  have hltP : idxP < tr.length := bks_lt_length_of_at? hatP
  refine ⟨fun i st hat => by
      by_cases hlt : i < tr.length
      · rw [at?_of_le_lt hnn.1 hlt] at hat; exact hrole i st hat
      · exact False.elim (hnn.2 i st (Nat.le_of_not_lt hlt) hat),
    idxP, stP, by rwa [at?_of_le_lt hnn.1 hltP],
    fun j st hj hat => by
      by_cases hlt : j < tr.length
      · rw [at?_of_le_lt hnn.1 hlt] at hat; exact hmaxP j st hj hat
      · exact hnn.2 j st (Nat.le_of_not_lt hlt) hat,
    hagree, sessionAliceDone_runSteps_network pre hnet hsad⟩

public theorem aliceAllInit_encTrGen {tr : ExecTrace} {stH cl : Nat} {stA : TRState} {pq : Bytes}
    (hrole : ∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true)
    (hinit : stA.initiator = true) :
    ∀ i st, ((encTrGen tr "alice" stH cl stA pq).at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ →
      st.initiator = true := by
  intro i st hat; unfold encTrGen at hat; dsimp only at hat
  replace hat := peel_non rfl hat
  rcases at?_append_cases hat with ⟨_, hat5⟩ | ⟨_, hproj⟩
  · iterate 5 replace hat5 := peel_non rfl hat5
    exact hrole i st hat5
  · simp only [StT, proj_inj_eq, Option.some.injEq] at hproj
    injection hproj with h1; injection h1 with _ hst; subst hst; simpa [encSt] using hinit

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixB
