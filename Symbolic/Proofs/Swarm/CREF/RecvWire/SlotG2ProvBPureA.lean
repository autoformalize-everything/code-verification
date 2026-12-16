/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.CaseSplit -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HmacWireMemo -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSendBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReachBob
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHProvPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.G1.NotOpaqueMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Skipped-Key `ProvB` MAC Case-Split Lemmas

Proves `attackerBuiltSeed_false_skipped_stage1`, `g1a_case_split_byteSkippedSeed_stage1`,
`recv_mac_authentic_or_seed_known_skipped_stage1`, and `slotG2_seed_known_of_provB_variant_stage1`
for `SkippedKeyStored` seeds on reachable composed traces.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.RecvPrekeyProm.HxplG2W

cref_open
open DY DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain TRState TRSignalMsg parseTrSignalMsg)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.TR.RecvRep

private theorem termShapeId_iff_x25519Key_pkd (pk : DY.Bytes) :
    G1.TermShapeId pk ↔ G1.TermShapeId (DY.X25519.normalizeX25519Key pk) := by
  unfold DY.X25519.normalizeX25519Key
  have hv := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  cases hview : pk.view? DY.X25519.Variant.SubF with
  | none => exact Iff.rfl
  | some x =>
    rw [hview] at hv; dsimp only at hv ⊢; rw [← hv]
    constructor
    · intro h i S g
      have h2 := congrArg (fun u : DY.Bytes => u.view? DY.X25519.Variant.SubF)
        ((G1.shape_variant_pack_sid i S g x).symm.trans (h i S g))
      rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at h2
      injection h2 with hmk; exact congrArg DY.X25519.Variant.SubF.key hmk
    · intro h i S g; rw [G1.shape_variant_pack_sid, h i S g]

private theorem not_mem_ptAtoms_of_view_random_none_pkd (r₀ : ProtocolSetup) (ms : List Move)
    (u : DY.Bytes) (h : u.view? DY.Random.Random = none) :
    u ∉ plaintextTerms (runVis r₀ ms) ++ [] := fun hp => by
  rw [List.append_nil] at hp
  exact G1.not_mem_ptAtoms_of_view_random_isNone r₀ ms [] (fun _ hv => nomatch hv) u
    (Option.isNone_iff_eq_none.mpr h) (by rwa [List.append_nil])

unseal DY.Bytes in
private theorem dhPk_notHeaded (a : DY.Bytes) :
    G1.notSpqrHeaded (dhPk a) ∧ G1.notOpaqueHeaded (dhPk a) := by
  dsimp only [G1.notSpqrHeaded, G1.notOpaqueHeaded, dhPk]
  simp only [DY.Bytes.view?_pack_cross]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem false_of_noRatchet_sameBase_dhPk_pkd
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g' : Ghost) (ms₁ : List Move)
    (body : HwBytes) (m : SignalMessage) (st₀ : TRState) (c : RecvChain)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (x : DY.X25519.Variant.SubF DY.Bytes)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hNotCol : ¬RecvCollision interpretation r₀ S g' ms₁ t₀)
    (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms₁))
    (hc_mem : c ∈ st₀.recv) (hCaseA' : G1.CaseA' c.ratchetKey)
    (hVar : c.ratchetKey.view? DY.X25519.Variant.SubF = some x)
    (hrk_ne : msg₀.ratchetKey ≠ c.ratchetKey)
    (hγ_pk : gamma interpretation S g' c.ratchetKey = m.senderRatchetKey.bytes.toList)
    (hbase : DY.X25519.normalizeX25519Key msg₀.ratchetKey =
      DY.X25519.normalizeX25519Key c.ratchetKey)
    (hPlain₀ : msg₀.ratchetKey.view? DY.X25519.Variant.SubF = none) :
    False := by
  have hxk₀ : DY.X25519.normalizeX25519Key msg₀.ratchetKey = msg₀.ratchetKey := by
    unfold DY.X25519.normalizeX25519Key; rw [hPlain₀]
  obtain ⟨a, ha⟩ := hCaseA'.2
  have hmsg_dhPk : msg₀.ratchetKey = dhPk a := hxk₀.symm.trans (hbase.trans ha)
  have hsid := (termShapeId_iff_x25519Key_pkd msg₀.ratchetKey).mpr (hbase.symm ▸ hCaseA'.1.1)
  have hne_nil : gamma interpretation S g' msg₀.ratchetKey ≠ [] := by
    rw [hmsg_dhPk]; intro hnil
    have hlen : (gamma interpretation S g' (dhPk a)).length = 32 := by
      unfold gamma gamma'
      rw [show dhPk a = ({ sk := a } : DhPk.SubF DY.Bytes).pack from rfl,
        DY.Bytes.rec_eq (concretizeDhPk interpretation) (concretizeAll interpretation S g')]
      exact hEq.x25519_public_key_length _
    rw [hnil] at hlen; cases hlen
  have hx₁ : (msg₀.ratchetKey, (gamma' interpretation S g' msg₀.ratchetKey).shape,
      gamma interpretation S g' msg₀.ratchetKey) ∈
      (G1.recvNewTerms interpretation r₀ S g' ms₁ t₀ msg₀).flatMap
        (fun u => (gamma' interpretation S g' u).memo) :=
    List.mem_flatMap.mpr ⟨t₀, List.mem_cons_self ..,
      G1.parse_rk_mem_memo_tr interpretation S g' hparse₀ hne_nil
        (hmsg_dhPk ▸ (dhPk_notHeaded a).1) (hmsg_dhPk ▸ (dhPk_notHeaded a).2)⟩
  have hmsg_not_pt := hmsg_dhPk ▸ not_mem_ptAtoms_of_view_random_none_pkd r₀ ms₁ (dhPk a)
    (DY.BytesView.view?_pack_eq_none _ _)
  have hc_not_pt : c.ratchetKey ∉ plaintextTerms (runVis r₀ ms₁) ++ [] := by
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF c.ratchetKey
    rw [hVar] at hp; rw [← hp]
    exact not_mem_ptAtoms_of_view_random_none_pkd r₀ ms₁ _ (DY.BytesView.view?_pack_eq_none _ _)
  apply hNotCol; unfold RecvCollision; simp only [hparse₀]; left
  exact ⟨_, hx₁, _, List.mem_append_left _
      (G1.rk_mem_prefixTerms_memo_tr (vis := runVis r₀ ms₁) interpretation S g' hst₀ hc_mem hCaseA'),
    by rw [hsid interpretation S g']; exact hrk_ne,
    Or.inl (hmsg_dhPk ▸ G1.assumedInjective_dhPk_tr a),
    fun h1 => False.elim (hmsg_not_pt h1), fun h2 => False.elim (hc_not_pt h2),
    ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 m htry).2.1.trans hγ_pk.symm⟩

end Symbolic.Swarm.CREF.RecvPrekeyProm.HxplG2W

namespace Symbolic.Swarm.CREF

cref_open
cref_open_tr
open DY DY.Libsignal
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg parseTrSignalMsg trMsgKeys
  computeMac hmac messageVersion)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.TR.RecvDecStep Symbolic.Swarm.CREF.TR.G1

private theorem noSelfMemo_skipped (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion)
    (hns : notSpqrHeaded msg₀.mac) (hno : notOpaqueHeaded msg₀.mac)
    (hNotMemo : ¬ MemoCollisionOn interpretation r₀ S g
      (fun u => u.AttackerKnows (runTraceMoves r₀ ms)) (runTraceMoves r₀ ms) (runVis r₀ ms)
      (t₀ :: (whisperTrials interpretation r₀ S g (runTraceMoves r₀ ms) msg₀).flatMap
        (trialTerms (honestSalts r₀ ms) msg₀)) [])
    (p₀ : Participant) (st₁ : TRState) (hst₁ : st₁ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (salt₁ : DY.Bytes) (hsalt₁ : salt₁ ∈ honestSalts r₀ ms) (pk₁ seed₁ : DY.Bytes)
    (rIdx srcIdx skIdx : Nat)
    (hfind : (TripleRatchet.findRecvChain st₁.toDRState.recv pk₁).isSome = true)
    (hγ_pk : gamma interpretation S g pk₁ = gamma interpretation S g msg₀.ratchetKey)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₁.sessionInfo p₀) pk₁ msg₀.counter seed₁ rIdx srcIdx) skIdx)
    (hpt : msg₀.mac ∉ plaintextTerms (runVis r₀ ms))
    (hMacEq : gamma interpretation S g msg₀.mac =
      gamma interpretation S g (computeMac (trMsgKeys salt₁ seed₁).macKey st₁.peerIk st₁.myIk msg₀.wire)) :
    (gamma' interpretation S g msg₀.mac).shape = (gamma' interpretation S g
        (computeMac (trMsgKeys salt₁ seed₁).macKey st₁.peerIk st₁.myIk msg₀.wire)).shape := by
  by_contra hne; apply hNotMemo; unfold MemoCollisionOn; dsimp only
  let cmac := computeMac (trMsgKeys salt₁ seed₁).macKey st₁.peerIk st₁.myIk msg₀.wire
  have hmac_mem_t₀ : (msg₀.mac, (gamma' interpretation S g msg₀.mac).shape,
      gamma interpretation S g msg₀.mac) ∈ (gamma' interpretation S g t₀).memo := by
    rw [parseTrSignalMsg_eq_concat hparse₀]
    exact memo_rhs_subset_memo_concat interpretation S g msg₀.wire msg₀.mac
      (self_mem_memo_of_notSpqrHeaded interpretation S g msg₀.mac
        (hMacEq ▸ gamma_computeMac_ne_nil interpretation S g _ _ _ _) hns hno)
  have hinj : assumedInjective cmac = true := by
    have hv : (cmac.view? DY.Trunc.Trunc8.SubF).isSome = true := by
      dsimp only [cmac, computeMac, DY.Trunc.trunc8, DY.Trunc.CanTrunc8.trunc8]
      rw [DY.BytesView.view_pack]; rfl
    unfold assumedInjective; rw [hv]; simp
  have hcmac_not_pt : cmac ∉ plaintextTerms (runVis r₀ ms) ++ [] := by
    rw [List.append_nil]
    have h := computeMac_not_mem_ptAtoms r₀ ms [] (fun _ h => nomatch h)
      (trMsgKeys salt₁ seed₁).macKey st₁.peerIk st₁.myIk msg₀.wire
    rwa [List.append_nil] at h
  refine ⟨_, List.mem_flatMap.mpr ⟨t₀, List.mem_cons_self .., hmac_mem_t₀⟩,
    _, List.mem_append_right _ (List.mem_flatMap.mpr ⟨cmac, List.mem_cons_of_mem _
        (Stage1Trials.computeMac_mem_whisperTrialTerms_of_skippedKeyStored
          hver₀ hst₁ hfind hlog hγ_pk hsalt₁),
      self_mem_memo_computeMac_tr interpretation S g _ _ _ _⟩),
    hne, Or.inr hinj, fun h1 => False.elim (hpt (by rwa [List.append_nil] at h1)),
    fun h2 => False.elim (hcmac_not_pt h2), hMacEq⟩

/-- Generalized MAC tag case split for a `SkippedKeyStored` seed when
`gamma pk = gamma msg₀.ratchetKey`. -/
theorem g1a_case_split_byteSkippedSeed (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬ RecvCollision interpretation r₀ S g ms t₀)
    (p₀ : Participant) (st₀ : TRState) (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (pk mkSeed : DY.Bytes) (rIdx srcIdx skIdx : Nat)
    (hfind₀ : (TripleRatchet.findRecvChain st₀.toDRState.recv pk).isSome = true)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p₀) pk msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hγ_rk : gamma interpretation S g pk = gamma interpretation S g msg₀.ratchetKey)
    (k_own : DY.Bytes) (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : b.drop (b.length - 8) = gamma interpretation S g
        (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire)) :
    mkSeed.AttackerKnows (runTraceMoves r₀ ms) ∨
    G1bHonestSendCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own ∨
    G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own := by
  by_cases hSeedKnows : mkSeed.AttackerKnows (runTraceMoves r₀ ms)
  · exact Or.inl hSeedKnows
  · obtain ⟨hns_mac, hpt_mac⟩ :=
      g1_rep_of_recvRepresentations interpretation r₀ S g ms b t₀ msg₀ ht₀ hparse₀
    have hmac₀_gamma : gamma interpretation S g msg₀.mac = b.drop (b.length - 8) :=
      (ht₀.2.2.2 msg₀ hparse₀).2.1
    have hctx := Stage1Trials.whisperTrials_mem_of_skippedKeyStored_owner
      hver₀ hst₀ hfind₀ ⟨p₀, rfl⟩ hlog hγ_rk
    obtain ⟨salt₁, hsalt₁, hTripleEq⟩ := Stage1Trials.exists_honestSalt_of_not_ownSaltMacCollision
      hctx rfl hk_own hSeedKnows (by rw [← hMacBytes, hmac₀_gamma])
      (not_ownSaltMacCollision_of_not_recvCollision interpretation r₀ S g ms t₀ msg₀ hparse₀ hNotCol)
    have hcmac_eq := gamma_computeMac_congr_macKey interpretation S g
      (trMsgKeys salt₁ mkSeed).macKey (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk
      msg₀.wire hTripleEq.2.1
    have hShMac := noSelfMemo_skipped interpretation r₀ S g ms t₀ msg₀ hparse₀ hver₀ hns_mac
      (notOpaqueHeaded_mac_of_parseTrSignalMsg hparse₀)
      (not_memoCollisionOn_of_not_recvCollision interpretation r₀ S g ms t₀ msg₀ hparse₀ hNotCol)
      p₀ st₀ hst₀ salt₁ hsalt₁ pk mkSeed rIdx srcIdx skIdx hfind₀ hγ_rk hlog hpt_mac
      (hmac₀_gamma.trans (hMacBytes.trans hcmac_eq.symm))
    let rhsHmac := hmac (trMsgKeys salt₁ mkSeed).macKey
      (Concat.concat st₀.peerIk (Concat.concat st₀.myIk msg₀.wire))
    have hview : DY.Bytes.view? (gamma' interpretation S g msg₀.mac).shape DY.Trunc.Trunc8.SubF =
        some { input := (gamma' interpretation S g rhsHmac).shape } := by
      rw [hShMac]; unfold computeMac; rw [shape_trunc8_tr]
      exact DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) _
    obtain ⟨inp₀, hmac_eq, hshape_eq⟩ :=
      (view?_trunc8_shape_eq_some_iff interpretation S g msg₀.mac
        (gamma' interpretation S g rhsHmac).shape).mp hview
    have hmac_knows : (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms) :=
      hmac_eq ▸ attackerKnows_mac_of_parseTrSignalMsg ht₀.1 hparse₀
    rcases macKdfSafe_c_trunc8_inv r₀ ms inp₀ hreach hmac_knows with
      hinp_knows | ⟨pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, ns_s, pn_s, m_s, pqMsg_s, rfl⟩
    · exact Or.inr (Or.inr ⟨salt₁, inp₀, hsalt₁, hTripleEq, hmac_eq, hinp_knows, hshape_eq⟩)
    · exact Or.inr (Or.inl ⟨salt₁, hsalt₁, hTripleEq,
        pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s, pqMsg_s, ns_s, pn_s,
        hmac_eq, hmac_knows, hshape_eq⟩)

/-- Case split for a `SkippedKeyStored` seed `mkSeed` under `¬ RecvCollision`. -/
theorem g1a_case_split_skippedSeed (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬ RecvCollision interpretation r₀ S g ms t₀)
    (p₀ : Participant) (st₀ : TRState) (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hfind₀ : (TripleRatchet.findRecvChain st₀.toDRState.recv msg₀.ratchetKey).isSome = true)
    (mkSeed : DY.Bytes) (rIdx srcIdx skIdx : Nat) (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p₀) msg₀.ratchetKey msg₀.counter mkSeed rIdx srcIdx)
      skIdx)
    (k_own : DY.Bytes) (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : b.drop (b.length - 8) = gamma interpretation S g
        (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire)) :
    mkSeed.AttackerKnows (runTraceMoves r₀ ms) ∨
    G1bHonestSendCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own ∨
    G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own :=
  g1a_case_split_byteSkippedSeed interpretation r₀ S g ms b t₀ msg₀ hreach ht₀ hparse₀ hver₀
    hNotCol p₀ st₀ hst₀ msg₀.ratchetKey mkSeed rIdx srcIdx skIdx hfind₀ hlog rfl k_own hk_own
    hMacBytes

abbrev hmac_wire_attackerKnows_inv_memo_kdf :=
  @Symbolic.Swarm.CREF.TR.G1.hmac_wire_attackerKnows_inv_memo_kdf

theorem stampsLt_of_mem_sessionBaseKeys
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ts stateIdx : Nat} {tr : ExecTrace} (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    {ek : DY.Bytes} (hek : ek ∈ sessionBaseKeys tr stateIdx) :
    TR.FreshSigma.StampsLt interpretation S g ts ek :=
  TR.FreshSigma.stampsLt_of_mem_sessionBaseKeys (DY.Trace.le_refl tr)
    (TR.FreshSigma.traceEntriesLt_of_reachable interpretation S g ts hreach hlen) hek

/-- Ties `pf.baseKey.take 33` to `sessionBaseKeys` of `stateIdx₀` after two `Move.attackerSend`
steps from `BobRecordBaseKeyInSession` and `EligibleForSessionPromotion` across `CBadSigmaFrame`. -/
theorem prom_baseKeyInSession_of_rbks
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ms : List Move} {records : Participant → Option HwBytes}
    {rec b : HwBytes} {pf : PreKeyFields}
    {stateIdx₀ : Nat} {st₀ : DY.Libsignal.TripleRatchet.TRState}
    (hpm : EligibleForSessionPromotion rec b)
    (hpf : parsePreKeyWire b = some pf) (hlook : records r.bob = some rec)
    (hbks : BobRecordBaseKeyInSession interpretation r S g ms records) (hrun : ModelRun r ms)
    (hst : ((PersistentLocalState.getLocalState r.bob stateIdx₀ :
        Traceful DY.Libsignal.TripleRatchet.TRState).run (runTraceMoves r ms)).1 = some st₀)
    (hcur : DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceMoves r ms) stateIdx₀ = true)
    (hfr : CBadSigmaFrame g g' (runTraceMoves r ms).length) (x y : DY.Bytes) :
    ∃ ek ∈ sessionBaseKeys (runTraceMoves r (ms ++ [Move.attackerSend x, Move.attackerSend y]))
      stateIdx₀, pf.baseKey.take 33 = ecKey (gamma interpretation S g' ek) := by
  obtain ⟨rr, p, hrr, -, hp, hab⟩ := hpm
  rw [hp] at hpf; cases hpf
  obtain ⟨ek, hek, heq⟩ := hbks rr (hrr ▸ hlook) stateIdx₀ st₀ hst hcur
  refine ⟨ek, sessionBaseKeys_mono (runTrace_le_append r ms _) stateIdx₀ hek, ?_⟩
  rw [← hab, heq, cbadG2_gamma_eq (cbadG2_gammaAgree_of_sigmaFrame interpretation S hfr)
    (stampsLt_of_mem_sessionBaseKeys interpretation S g hrun.2.2.1.1 (Nat.le_refl _) hek)]

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.CREF.CliPure

abbrev snjf_recvChainFor_of_recvSeed :=
  @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.snjf_recvChainFor_of_recvSeed
abbrev snjf_skippedVarConcl_congr_ik :=
  @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.snjf_skippedVarConcl_congr_ik
abbrev SkippedFreshAliasExclB :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.SkippedFreshAliasExclB

end Symbolic.Swarm.CREF.CliPure

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open DY.Libsignal.TripleRatchet (trHonestWireMsg)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalProtoCodec
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (SessionInfo computeMac hmac messageVersion litByte)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg parseTrSignalMsg trMsgKeys)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol ExternCryptoLawsHold)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry
open Symbolic.Swarm.CREF.TR.G1

/-- Excludes `G1cOwnKeyCaseB3` for any `SkippedKeyStored` seed not known to the attacker. -/
theorem attackerBuiltSeed_false_skipped_stage1
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (s : SessionInfo) (st₀ : TRState)
    (pk mkSeed k_own : DY.Bytes) (rIdx srcIdx skIdx : Nat)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms))
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored s pk msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hnk : ¬mkSeed.AttackerKnows (runTraceMoves r₀ ms))
    (hCase : TR.G1.G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own) :
    False := by
  obtain ⟨salt₁, inp₀, _hsalt₁, _hgam, hmac₀, hinp_ak, hsh⟩ := hCase
  have hseed_kdf : ∃ ck₁ : DY.Bytes, mkSeed = KdfExtract.kdfExtract ck₁ (litByte 0x01) :=
    exists_kdfCk_of_skippedKeyStored hreach hlog
  obtain ⟨_, seed₀, _, hseed₀_ak, _, hseed₀_sh, _, hmemo₀⟩ :=
    hmac_wire_attackerKnows_inv_memo_kdf interpretation r₀ S g ms hreach t₀ msg₀ hparse₀
      salt₁ mkSeed st₀.peerIk st₀.myIk inp₀ hseed_kdf hmac₀ hinp_ak hsh
  have hv := spineRkK_and_ikmHolesK (spineRkK_of_skippedKeyStored r₀ ms hreach hlog)
  exact TR.G1.Spine.false_of_oneSidedPeelAK interpretation S g hreach
    (TR.G1.Spine.spineDown_good hreach)
    (fun h => ikmHolesKemK_of_loggedIkmRk interpretation S g hreach hKem32 h)
    (seedSepAK_good_of_reachable interpretation S g hreach hKem32 t₀ mkSeed)
    hv (good_of_skippedKeyStored hreach hlog) hnk hseed₀_ak hmemo₀
    (fun _ he => he) hseed₀_sh

/-- MAC tag case split for a `SkippedKeyStored` seed when `gamma pk = gamma msg₀.ratchetKey`. -/
theorem g1a_case_split_byteSkippedSeed_stage1
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬ RecvCollision interpretation r₀ S g ms t₀)
    (p₀ : Participant) (st₀ : TRState) (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (pk mkSeed : DY.Bytes) (rIdx srcIdx skIdx : Nat)
    (hfind₀ : (TripleRatchet.findRecvChain st₀.toDRState.recv pk).isSome = true)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p₀) pk msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hγ_rk : gamma interpretation S g pk = gamma interpretation S g msg₀.ratchetKey)
    (k_own : DY.Bytes) (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : b.drop (b.length - 8) = gamma interpretation S g
        (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire)) :
    mkSeed.AttackerKnows (runTraceMoves r₀ ms) ∨
    G1bHonestSendCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own ∨
    G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own :=
  g1a_case_split_byteSkippedSeed interpretation r₀ S g ms b t₀ msg₀ hreach ht₀ hparse₀ hver₀
    hNotCol p₀ st₀ hst₀ pk mkSeed rIdx srcIdx skIdx hfind₀ hlog hγ_rk k_own hk_own hMacBytes

private theorem parseTrSignalMsg_wire_shape_eq
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} {rk ct pqMsg : DY.Bytes} {ns pn : UInt32}
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hwire_sh : (gamma' interpretation S g (trHonestWireMsg rk ns pn ct pqMsg)).shape =
      (gamma' interpretation S g msg₀.wire).shape) :
    (gamma' interpretation S g rk).shape = (gamma' interpretation S g msg₀.ratchetKey).shape ∧
      ns = msg₀.counter ∧
      (gamma' interpretation S g ct).shape = (gamma' interpretation S g msg₀.ciphertext).shape ∧
      (gamma' interpretation S g pqMsg).shape =
        (gamma' interpretation S g msg₀.pqRatchet).shape := by
  unfold parseTrSignalMsg at hparse₀
  cases hsp : Concat.split t₀ (t₀.length - Trunc.trunc8Length) with
  | none => rw [hsp] at hparse₀; cases hparse₀
  | some wm =>
    rcases wm with ⟨w₀, mac₀⟩
    rw [hsp] at hparse₀; dsimp only [Bind.bind, Option.bind] at hparse₀
    have hvp := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF w₀
    cases hwf : DY.TrWire.trWireMsgFields? w₀ with
    | none => rw [hwf] at hparse₀; cases hparse₀
    | some x₀ =>
      rw [hwf] at hparse₀; dsimp only [Pure.pure] at hparse₀
      have hview : w₀.view? DY.TrWire.TrWireMsg.SubF = some x₀ := hwf
      rw [hview] at hvp; dsimp only at hvp
      injection hparse₀ with hmsg; subst hmsg
      rw [← hvp] at hwire_sh
      obtain ⟨_, _, hrk, hctr, _, hct, hpq, _⟩ :=
        TR.G1.trWireMsg_shape_eq_imp_addr_eq interpretation interpretation S S g g
          messageVersion rk ns pn ct pqMsg DY.TrWire.canonicalVariation
          x₀.version x₀.senderRatchetKey x₀.counter x₀.previousCounter
          x₀.ciphertext x₀.pqRatchet x₀.encodingVariation hwire_sh
      exact ⟨hrk, hctr, hct, hpq⟩

private theorem g1b_honest_wire_of_skipped
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (p_src : Participant) (st_src : TRState)
    (pk seed k_own : DY.Bytes) (rIdx srcIdx skIdx : Nat)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms))
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st_src.sessionInfo p_src) pk msg₀.counter seed rIdx srcIdx) skIdx)
    (hSeedK : ¬seed.AttackerKnows (runTraceMoves r₀ ms))
    (hG1b : G1bHonestSendCaseB3 interpretation r₀ S g ms msg₀ st_src seed k_own) :
    ∃ (salt₁ pqSalt' seed' myIk' peerIk' a' m' pqMsg' : DY.Bytes) (ns' pn' : UInt32)
      (st_s : TRState),
      salt₁ ∈ honestSalts r₀ ms ∧
      ((gamma interpretation S g (trMsgKeys salt₁ seed).cipherKey =
          gamma interpretation S g (trMsgKeys k_own seed).cipherKey ∧
        gamma interpretation S g (trMsgKeys salt₁ seed).macKey =
          gamma interpretation S g (trMsgKeys k_own seed).macKey ∧
        gamma interpretation S g (trMsgKeys salt₁ seed).iv =
          gamma interpretation S g (trMsgKeys k_own seed).iv)) ∧
      let ct_s := SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey
        (trMsgKeys pqSalt' seed').iv m'
      let wire_s := trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn' ct_s pqMsg'
      msg₀.mac = computeMac (trMsgKeys pqSalt' seed').macKey myIk' peerIk' wire_s ∧
      pqSalt'.AttackerKnows (runTraceMoves r₀ ms) ∧
      (Concat.concat wire_s msg₀.mac).AttackerKnows (runTraceMoves r₀ ms) ∧
      st_s ∈ availableStates r₀ (runTraceMoves r₀ ms) ∧
      st_s.myIk = myIk' ∧ st_s.peerIk = peerIk' ∧
      (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 = seed' ∧
      (gamma' interpretation S g pqSalt').shape = (gamma' interpretation S g salt₁).shape ∧
      (gamma' interpretation S g seed').shape = (gamma' interpretation S g seed).shape ∧
      (gamma' interpretation S g myIk').shape = (gamma' interpretation S g st_src.peerIk).shape ∧
      (gamma' interpretation S g peerIk').shape = (gamma' interpretation S g st_src.myIk).shape ∧
      (gamma' interpretation S g wire_s).shape = (gamma' interpretation S g msg₀.wire).shape ∧
      DY.DiffieHellman.dhPk a' = msg₀.ratchetKey ∧
      (gamma' interpretation S g (DY.DiffieHellman.dhPk a')).shape =
        (gamma' interpretation S g msg₀.ratchetKey).shape ∧
      ns' = msg₀.counter ∧
      (gamma' interpretation S g ct_s).shape = (gamma' interpretation S g msg₀.ciphertext).shape ∧
      (gamma' interpretation S g pqMsg').shape =
        (gamma' interpretation S g msg₀.pqRatchet).shape := by
  obtain ⟨salt₁, hsalt₁, hTripleEq, pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s, pqMsg_s,
    ns_s, pn_s, hmac_eq, htrunc_ak, hsh_inp⟩ := hG1b
  let wire_s := trHonestWireMsg (DY.DiffieHellman.dhPk a_s) ns_s pn_s
    (SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s) pqMsg_s
  let inp₀ := DY.Libsignal.TripleRatchet.hmac (trMsgKeys pqSalt_s seed_s).macKey
    (Concat.concat myIk_s (Concat.concat peerIk_s wire_s))
  rcases TR.G1.macKdfSafe_c_trunc8_inv_strong r₀ ms inp₀ hreach htrunc_ak with
    hinp_ak | ⟨pqSalt', seed', myIk', peerIk', a', ns', pn', m', pqMsg', t_s, st_s,
      hinp_eq, hpq_ak, ht'_ak, ha_eq, hst_s, hmyIk_s, hpeerIk_s, hseed_s⟩
  · exact False.elim (attackerBuiltSeed_false_skipped_stage1 interpretation r₀ S g ms
      t₀ msg₀ (st_src.sessionInfo p_src) st_src pk seed k_own rIdx srcIdx skIdx
      hreach hKem32 hparse₀ hlog hSeedK
      ⟨salt₁, inp₀, hsalt₁, hTripleEq, hmac_eq, hinp_ak, hsh_inp⟩)
  · have hmac_eq' : msg₀.mac = computeMac (trMsgKeys pqSalt' seed').macKey myIk' peerIk'
        (trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
          (SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m')
          pqMsg') := by
      unfold DY.Libsignal.TripleRatchet.computeMac; rw [← hinp_eq]; exact hmac_eq
    have hsh_inp' : (gamma' interpretation S g
          (DY.Libsignal.TripleRatchet.hmac (trMsgKeys pqSalt' seed').macKey
            (Concat.concat myIk' (Concat.concat peerIk'
              (trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
                (SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey
                  (trMsgKeys pqSalt' seed').iv m') pqMsg'))))).shape =
        (gamma' interpretation S g
          (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed).macKey
            (Concat.concat st_src.peerIk (Concat.concat st_src.myIk msg₀.wire)))).shape := by
      rw [← hinp_eq]; exact hsh_inp
    obtain ⟨hpq_sh, hseed_sh, hmyIk_sh, hpeerIk_sh, hwire_sh⟩ :=
      TR.G1.shape_inp_honest_inj interpretation S g hsh_inp'
    obtain ⟨hrk_sh, hctr_eq, hsh_ct, hsh_pq⟩ :=
      parseTrSignalMsg_wire_shape_eq interpretation S g hparse₀ hwire_sh
    have hrk_eq : DY.DiffieHellman.dhPk a' = msg₀.ratchetKey := by
      rw [ha_eq] at hrk_sh ⊢
      exact TR.G1.eq_dhPk_randTerm32_of_shape_eq interpretation S g t_s hrk_sh
    exact ⟨salt₁, pqSalt', seed', myIk', peerIk', a', m', pqMsg', ns', pn', st_s,
      hsalt₁, hTripleEq, hmac_eq', hpq_ak, hmac_eq ▸ ht'_ak, hst_s, hmyIk_s, hpeerIk_s, hseed_s,
      hpq_sh, hseed_sh, hmyIk_sh, hpeerIk_sh, hwire_sh, hrk_eq, hrk_sh, hctr_eq, hsh_ct, hsh_pq⟩

theorem recv_mac_authentic_or_seed_known_skipped_stage1
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g' : Ghost) (ms₁ : List Move)
    (body ptext : HwBytes) (m : SignalMessage) (p₀ : Participant) (st₀_src : TRState)
    (t₀ seed k_own : DY.Bytes) (msg₀ : TRSignalMsg) (rIdx srcIdx skIdx : Nat)
    (hIk : TR.G1.AvailableIkShapeId r₀ ms₁)
    (hreach : (runTraceMoves r₀ ms₁).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g' (runTraceMoves r₀ ms₁))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬RecvCollision interpretation r₀ S g' ms₁ t₀)
    (hst₀_src : st₀_src ∈ availableStates r₀ (runTraceMoves r₀ ms₁))
    (hfind₀ : (TripleRatchet.findRecvChain st₀_src.toDRState.recv msg₀.ratchetKey).isSome = true)
    (hlog : (runTraceMoves r₀ ms₁).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀_src.sessionInfo p₀) msg₀.ratchetKey msg₀.counter
        seed rIdx srcIdx) skIdx)
    (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st₀_src msg₀)
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g'
      (computeMac (trMsgKeys k_own seed).macKey st₀_src.peerIk st₀_src.myIk msg₀.wire))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g' (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g' (trMsgKeys k_own seed).iv).take 16] = some ptext) :
    seed.AttackerKnows (runTraceMoves r₀ ms₁) ∨
      TR.G1.AuthenticDecryptRepB3_g1 interpretation r₀ S g' ms₁ body ptext msg₀ st₀_src
        seed k_own := by
  by_cases hSeedK : seed.AttackerKnows (runTraceMoves r₀ ms₁)
  · exact Or.inl hSeedK
  · right
    rcases g1a_case_split_skippedSeed interpretation r₀ S g' ms₁ body t₀ msg₀
        hreach ht₀ hparse₀ hver₀ hNotCol p₀ st₀_src hst₀_src hfind₀ seed rIdx srcIdx skIdx
        hlog k_own hk_own hMacBytes with
      hSeedK' | hG1b | hG1c
    · exact False.elim (hSeedK hSeedK')
    · obtain ⟨salt₁, pqSalt', seed', myIk', peerIk', a', m', pqMsg', ns', pn', st_s,
        hsalt₁, hTripleEq, hmac_eq', hpq_ak, ht'_kn', hst_s, hmyIk_s, hpeerIk_s, hseed_s,
        hpq_sh, hseed_sh, hmyIk_sh, hpeerIk_sh, hwire_sh, hrk_eq, hrk_sh, hctr_eq, hsh_ct,
        hsh_pq⟩ :=
        g1b_honest_wire_of_skipped interpretation r₀ S g' ms₁ t₀ msg₀ p₀ st₀_src msg₀.ratchetKey
          seed k_own rIdx srcIdx skIdx hreach hKem32 hparse₀ hlog hSeedK hG1b
      have hseed_eq : seed' = seed := by
        rw [← hseed_s] at hseed_sh ⊢
        exact honestSkelUniq_skipped interpretation r₀ S g' ms₁ p₀ st_s st₀_src msg₀ seed
          rIdx srcIdx skIdx hreach hKem32 hst_s hlog hseed_sh
      have hmyIk_eq : myIk' = st₀_src.peerIk := by
        rw [← hmyIk_s] at hmyIk_sh ⊢
        exact TR.G1.eq_of_shape_eq_of_shapeId (hIk st_s hst_s).1 (hIk st₀_src hst₀_src).2 hmyIk_sh
      have hpeerIk_eq : peerIk' = st₀_src.myIk := by
        rw [← hpeerIk_s] at hpeerIk_sh ⊢
        exact TR.G1.eq_of_shape_eq_of_shapeId (hIk st_s hst_s).2 (hIk st₀_src hst₀_src).1
          hpeerIk_sh
      have hDecOk_salt₁ : interpretation aesCbcDecryptSymbol [m.ciphertext,
           gamma interpretation S g' (trMsgKeys salt₁ seed).cipherKey,
           (gamma interpretation S g' (trMsgKeys salt₁ seed).iv).take 16] = some ptext := by
        rw [hTripleEq.1, hTripleEq.2.2]; exact hDecOk
      refine ⟨salt₁, hsalt₁, hTripleEq, ?_⟩
      let ct_s := SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m'
      let wire_s' := trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn' ct_s pqMsg'
      let t' := Concat.concat wire_s' msg₀.mac
      let msg' : TRSignalMsg :=
        { wire := wire_s', mac := msg₀.mac, version := messageVersion,
          ratchetKey := DY.DiffieHellman.dhPk a', counter := ns',
          ciphertext := ct_s, pqRatchet := pqMsg' }
      have hpq_gamma := TR.G1.gamma_eq_of_shape_eq interpretation S g' pqSalt' salt₁ hpq_sh
      have hseed_gamma := TR.G1.gamma_eq_of_shape_eq interpretation S g' seed' seed hseed_sh
      have hwire_gamma_eq := TR.G1.gamma_eq_of_shape_eq interpretation S g' wire_s' msg₀.wire
        hwire_sh
      have hct_gamma_eq := TR.G1.gamma_eq_of_shape_eq interpretation S g' ct_s msg₀.ciphertext
        hsh_ct
      have hpqMsg_gamma_eq := TR.G1.gamma_eq_of_shape_eq interpretation S g' pqMsg' msg₀.pqRatchet
        hsh_pq
      have hrk_gamma_eq := TR.G1.gamma_eq_of_shape_eq interpretation S g'
        (DY.DiffieHellman.dhPk a') msg₀.ratchetKey hrk_sh
      obtain ⟨hwire₀_take, hmac₀_drop, hmac₀_ns, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
      have hwire_take : gamma interpretation S g' wire_s' = body.take (body.length - 8) :=
        hwire_gamma_eq.trans hwire₀_take
      have ht'_gamma : gamma interpretation S g' t' = body := by
        dsimp only [t']; rw [TR.gamma_concat, hwire_take, hmac₀_drop, List.take_append_drop]
      have hparse' : parseTrSignalMsg t' = some msg' := by
        dsimp only [t', msg']; rw [hmac_eq']
        exact TR.G1.parseTrSignalMsg_trHonestWireMsg_computeMac (DY.DiffieHellman.dhPk a') ns' pn'
          ct_s pqMsg' (trMsgKeys pqSalt' seed').macKey myIk' peerIk'
      have ht'_mem : t' ∈ recvRepresentations interpretation r₀ S g' ms₁ body := by
        refine ⟨ht'_kn', ht'_gamma, by rw [hparse']; rfl, fun msg hmsg => ?_⟩
        rcases Option.some.inj (hparse'.symm.trans hmsg) with rfl
        refine ⟨hwire_take, hmac₀_drop, hmac₀_ns, fun parsed hparsed => ?_⟩
        obtain ⟨hct_m, hrk_m, hpq_m, hctr_m, hver_m⟩ := htry₀ parsed hparsed
        exact ⟨hct_gamma_eq.trans hct_m, hrk_gamma_eq.trans hrk_m, hpqMsg_gamma_eq.trans hpq_m,
          by dsimp only [msg']; rw [hctr_eq, hctr_m],
          by dsimp only [msg']; rw [hver₀.symm, hver_m]⟩
      have hm_ptext : gamma interpretation S g' m' = ptext :=
        TR.G1.gamma_m_eq_ptext_of_decOk interpretation hEq S g' hpq_gamma hseed_gamma
          (hct_gamma_eq.trans (htry₀ m htry).1) hDecOk_salt₁
      refine ⟨t', msg', m', pqSalt', ht'_mem, ht'_kn', hpq_ak, hpq_gamma, ht'_gamma, hparse',
        hver₀.symm, hrk_eq, hctr_eq, hpqMsg_gamma_eq, ?_, ?_, hm_ptext⟩
      · dsimp only [msg']; rw [← hseed_eq, ← hmyIk_eq, ← hpeerIk_eq]; exact hmac_eq'
      · dsimp only [msg', ct_s]; rw [← hseed_eq]; exact DY.SymEnc.symDec_symEnc _ _ _
    · exact False.elim (attackerBuiltSeed_false_skipped_stage1 interpretation r₀ S g' ms₁
        t₀ msg₀ (st₀_src.sessionInfo p₀) st₀_src msg₀.ratchetKey seed k_own rIdx srcIdx skIdx
        hreach hKem32 hparse₀ hlog hSeedK hG1c)

/-- When `msg₀.ratchetKey` is an X25519 variant on the `ProvB` branch, the skipped seed is
attacker-known. -/
theorem slotG2_seed_known_of_provB_variant_stage1
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (body : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (p_src : Participant) (st_src : TRState)
    (pk seed k_own : DY.Bytes) (rIdx srcIdx skIdx : Nat) (y : DY.X25519.Variant.SubF DY.Bytes)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms))
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀)
    (hst_src : st_src ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hfind_src : (TripleRatchet.findRecvChain st_src.toDRState.recv pk).isSome = true)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st_src.sessionInfo p_src) pk msg₀.counter seed rIdx srcIdx) skIdx)
    (hγ_rk : gamma interpretation S g pk = gamma interpretation S g msg₀.ratchetKey)
    (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st_src msg₀)
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st_src.peerIk st_src.myIk msg₀.wire))
    (hVar₀ : msg₀.ratchetKey.view? DY.X25519.Variant.SubF = some y) :
    seed.AttackerKnows (runTraceMoves r₀ ms) := by
  by_cases hSeedK : seed.AttackerKnows (runTraceMoves r₀ ms)
  · exact hSeedK
  · rcases g1a_case_split_byteSkippedSeed_stage1 interpretation r₀ S g ms body t₀ msg₀
        hreach ht₀ hparse₀ hver₀ hNotCol p_src st_src hst_src pk seed rIdx srcIdx skIdx hfind_src
        hlog hγ_rk k_own hk_own hMacBytes with hSeedK' | hG1b | hG1c
    · exact hSeedK'
    · obtain ⟨_, _, _, _, _, a', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hrk_eq, _, _, _, _⟩ :=
        g1b_honest_wire_of_skipped interpretation r₀ S g ms t₀ msg₀ p_src st_src pk seed k_own
          rIdx srcIdx skIdx hreach hKem32 hparse₀ hlog hSeedK hG1b
      have hvnone : (DY.DiffieHellman.dhPk a').view? DY.X25519.Variant.SubF = none :=
        DY.BytesView.view?_pack_eq_none _ _
      rw [← hrk_eq, hvnone] at hVar₀; nomatch hVar₀
    · exact False.elim (attackerBuiltSeed_false_skipped_stage1 interpretation r₀ S g ms
        t₀ msg₀ (st_src.sessionInfo p_src) st_src pk seed k_own rIdx srcIdx skIdx
        hreach hKem32 hparse₀ hlog hSeedK hG1c)

end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
