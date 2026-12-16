/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.DyWP.MoveEntryWP -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.EncodeWithSound -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.ModelSteps -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.StepWP
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep

/-!
# Shared Keygen Slot Helpers (`SlotCommon`)

Cross-slot helper lemmas shared by `RecvPrekeyN`, `SlotRecvNo`, `SlotSend`, and
`SlotRecvW`: `randTerm` timestamp injectivity, `List.lookup` membership, `Step.next`
reduction, `MatchesEventsAtKeygen` no-setup invariant, generic PQXDH trace-event
append lemmas (`bobDoneLrBaseKeysKg`, `bobDonePqPksKg`, `opkUsedB`), `trMsgKeys`
attacker-knowledge derivation, `trWireMsg` representation builder, and
`realOpaqueSem` ↔ `interpOfParams` SPQR bridges.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotCommon

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoGames.HKDF (Salt)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState IdentityKey SignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (PEParams RecordExtras)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (spqrV1 spqrV1Recv)
open CryptoVerification.SignalSession (
  DirReadEquiv PqParty filesOf realCrypto realPEParams realPqxdhPrims
)
open DY (Bytes ExecTrace ExecTraceTypes Participant TraceEntryHas Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics Step VisEntry encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx
  exposures gamma lastSent litOf pendingPreKey randTerm rngEntry runSteps
  sessionBaseKeys sessionHandshakeEvents sessionHasDecrypted spqrKeyBytes stepIn
)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot ModelAgree addrOfPair peerOfPair)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliEventKg CliTurnKg DrawsMatchKeygen GhostWFKeygen KeygenSetup
  KeygenSetupWF MatchesEventsAtKeygen ModelRunWFN PreKeyNoMatchKg RealPrimsMatchKg assumedInjectiveKg
  availableStatesKeygen bobDoneLrBaseKeysKg bobDonePqPksKg realOpaqueSem realSpqrRecvKeyKg
  realSpqrRecvStateKg recvRepresentationsOnKg runEventOfKg runTraceN scrubDir spqrHeadedKg
)
open DY.Libsignal.PQXDH (PQXDHEvent opkUsedB)
open DY.Libsignal.Refinement (
  aesCbcDecryptSymbol aesCbcEncryptSymbol sha256CompressFunction x25519AgreementSymbol
  x25519PublicKeySymbol
)
open DY.Libsignal.Rust (ChainRec RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (
  SessionInfo TREvent TRSignalMsg TRState findRecvChain getStoredLocalStateAt? isCurrentSnapshot
  kdfCk parseTrSignalMsg receiverKeyUsedB skippedKeyUsedB trMsgKeys u32Max
)
open DY.PersistentLocalState (getLocalState)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (interpW)
open Symbolic.Proofs.DyWP.ComposedWP (at?_append_of_lt at?_append_self_proj)
open Symbolic.Proofs.DyWP.FsBootEnv (bobDir_of_step_same_keys)
open Symbolic.Proofs.DyWP.GhostFrame (filterMap_range_eq_of_suffix_none)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt)
open Symbolic.Proofs.DyWP.TraceWP (
  at?_mono_of_le envMatches_cls_and_nc mem_availableStatesKeygen_of_trStateStoredAt
  step_next_classify
)
open Symbolic.Proofs.Keygen.PqPartyInvN (encodeDirForAddrs)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor RecordCanonOrPendingKg RoleSnapshotsKg SkippedInstallByteFreshKg StepInvAtKg
  finalInitIdsKg lt_length_of_at?_some runSteps_append runSteps_le stepIn_next stepIn_ok
  stepsWF_append_iff
)
open Symbolic.Swarm.COMPOSED.CompTrace (PQEvE PQXDHStEntry TREvE getLocalState_tr_fst proj_inj_eq)
open Symbolic.Swarm.CREF.Cli (
  hmacFnOf_interpOfParams interpOfParams interpOfParams_other mlkemOf_interpOfParams
  sha256CompressFunction_interpOfParams spqrModelOf_interpOfParams
)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (
  gamma_spqrRecvKey gamma_spqrRecvState spqrRecvOf_of_recv_ok
)
open Symbolic.Swarm.CREF.SendWire (encMsg encTr encTr_length encrypt_next_of_some)
open Symbolic.Swarm.CREF.TR (TRKeyShape recordBytes_injective serializedKey)
open Symbolic.Swarm.CREF.TR.FreshSigma (at?_eq_some_of_getLocalState_some)
open Symbolic.Swarm.CREF.TR.RecvDec (
  StEntry at?_eq_none_of_le getLocalState_snd logSkippedKeysTr run_bind_pure_val
)
open Symbolic.Swarm.SHARED.HookAuth (
  hmacFnOf hmacFnOfSha mlkemOf spqrDepsWithMac_hmacFnOfSha spqrV1RecvWithMac
)
open Symbolic.Swarm.SHARED.SpqrBytes (
  spqrInitB spqrInitOf spqrRecvB spqrRecvStateB spqrRecvStateOf
)
open Symbolic.Swarm.TRREF.SpqrSemOf (saltToBytes spqrModelOf spqrRecvKeyOf)

abbrev PqEvEntry := DY.ProtocolEvent.ExecEntryT PQXDHEvent

theorem le_append_of_le {t₁ t₂ : ExecTrace} {E : Type} [DY.ExecTraceTypes.Has E]
    (h : t₁ ≤ t₂) (e : E) : t₁ ≤ t₂.append e :=
  DY.Trace.le_trans _ _ _ h (DY.Trace.append_le _ _)

theorem eventLoggedAt_append_ne_tr {tr : ExecTrace} {ev ev' : TREvent} {i : Nat}
    (hne : ev ≠ ev') (h : (tr.append (TREvE ev)).EventLoggedAt ev' i) :
    tr.EventLoggedAt ev' i := by
  rw [DY.Trace.EventLoggedAt_eq_1] at h ⊢
  have hlt := lt_length_of_at?_some h
  rw [Symbolic.Proofs.DyWP.TraceWP.append_length] at hlt
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
  · rwa [at?_append_of_lt _ _ hlt'] at h
  · rw [Symbolic.Proofs.DyWP.TraceWP.at?_append_length] at h
    cases Option.some.inj h; exact absurd rfl hne

theorem drawsMatch_singleton_randTerm_eq_kg {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {vis : List VisEntry} {coins : HwBytes} {idx n : Nat}
    (hn : n ≠ 0) (hgwf : GhostWFKeygen ks g vis) (hv_mem : rngEntry (randTerm idx n) ∈ vis)
    (hdm : DrawsMatchKeygen interp kemKeyGen ks S g [rngEntry (randTerm idx n)] coins) :
    g.σ idx n = coins.take n ∧ gamma interp S g (randTerm idx n) = coins.take n := by
  obtain ⟨_, _, hpref, hfa⟩ := hdm
  cases hfa with
  | @cons p _ _ _ hbm hnil =>
    cases hnil
    have hp_eq : gamma interp S g (randTerm idx n) = p := by
      simpa [DY.Libsignal.Composed.Refinement.Keygen.BytesMatchEntryKeygen, rngEntry] using hbm.2
    have hσ_eq := Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos interp S g idx n hn
    have hσ_len := hgwf.1 _ hv_mem rfl idx n hn List.mem_cons_self
    obtain ⟨suf, hsuf⟩ : p <+: coins := by simpa using hpref
    have hp_len : p.length = n := by rw [← hp_eq, hσ_eq, hσ_len]
    have htake : p = coins.take n := by rw [← hsuf, List.take_left' hp_len]
    exact ⟨(hσ_eq.symm.trans hp_eq).trans htake, hp_eq.trans htake⟩

theorem aliceBaseKey_and_kyberNone_of_rb_kg {rr rr₀ : RecordRec} {bk : HwBytes}
    (heq : recordBytes rr = recordBytes rr₀) (hbk : rr₀.current.aliceBaseKey = bk)
    (hkyb : rr₀.current.pendingKyberPreKey = none) :
    rr.current.aliceBaseKey = bk ∧ rr.current.pendingKyberPreKey = none := by
  have hcur := congrArg RecordRec.current (recordBytes_injective heq)
  refine ⟨(by simpa [Symbolic.Swarm.CREF.TR.normPending, Symbolic.Swarm.CREF.TR.normPendingS] using
      congrArg DY.Libsignal.Rust.SessionRec.aliceBaseKey hcur :
      rr.current.aliceBaseKey = rr₀.current.aliceBaseKey).trans hbk, ?_⟩
  have h1 := congrArg DY.Libsignal.Rust.SessionRec.pendingKyberPreKey hcur
  simp only [Symbolic.Swarm.CREF.TR.normPending, Symbolic.Swarm.CREF.TR.normPendingS, hkyb] at h1
  cases hk : rr.current.pendingKyberPreKey with
  | none => rfl | some _ => rw [hk] at h1; simp at h1

theorem randTerm_inj {t1 t2 s1 s2 : Nat}
    (h : randTerm t1 s1 = randTerm t2 s2) : t1 = t2 ∧ s1 = s2 := by
  have hv := congrArg (fun b : Bytes => b.view? DY.Random.Random) h
  simpa only [randTerm, DY.BytesView.view_pack, Option.some.injEq, DY.Random.Random.mk.injEq] using hv

theorem randTerm_inj_ts {t1 t2 s1 s2 : Nat}
    (h : randTerm t1 s1 = randTerm t2 s2) : t1 = t2 := (randTerm_inj h).1

theorem mem_of_lookup_eq_some {α : Type} {l : List (BitVec 32 × α)}
    {id : BitVec 32} {val : α} (hlk : List.lookup id l = some val) :
    (id, val) ∈ l :=
  Symbolic.Proofs.DyWP.StepWP.mem_of_lookup_eq_some hlk

theorem lt_length_of_mem_setupRandomsAtN {ks : KeygenSetup} {p : Nat × Nat}
    (hp : p ∈ DY.Libsignal.Composed.Refinement.Keygen.setupRandomsAtN ks) :
    p.1 < (DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks).length := by
  obtain ⟨idx, hidx_mem, hidx_eq⟩ := List.mem_filterMap.mp hp
  simp only [DY.Libsignal.Composed.Refinement.newIndices, DY.Trace.length_eq_1,
    List.mem_range'_1, Nat.zero_add, Nat.sub_zero] at hidx_mem
  rcases h : ((DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks).at? idx :
      Option DY.Random.ExecEntryT) with _ | e <;> rw [h] at hidx_eq
  · cases hidx_eq
  · simp only [Option.map_some, Option.some.injEq] at hidx_eq; rw [← hidx_eq]; exact hidx_mem.2

theorem matchesEventsAtKeygen_no_setup {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ s ∈ ss, s.cls ≠ .setup
  | _, _, _, _, _, _, .nil hinv, s, hs => by rw [hinv s hs]; decide
  | _, _, _, _, _, _, .clear hrest, s, hs => matchesEventsAtKeygen_no_setup hrest s hs
  | _, _, _, _, _, _, .run0 hpre _ hrest, s, hs => by
    rcases List.mem_append.mp hs with h1 | h2
    · rw [hpre s h1]; decide
    · exact matchesEventsAtKeygen_no_setup hrest s h2
  | _, _, _, _, _, _, .run1 hpre hrm hrest, s, hs => by
    rcases List.mem_append.mp hs with h1 | h2
    · rw [hpre s h1]; decide
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rw [hrm.1]; decide
      · exact matchesEventsAtKeygen_no_setup hrest s h3
  | _, _, _, _, _, _, .env hpre hem hrest, s, hs =>
    (List.mem_append.mp hs).elim (fun h1 => by rw [hpre s h1]; decide) fun h2 =>
      (List.mem_cons.mp h2).elim (fun h => by rw [h, (envMatches_cls_and_nc hem).1]; decide)
        (matchesEventsAtKeygen_no_setup hrest s)

theorem pqEvents_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (x : E) :
    let optEv : Option PQXDHEvent :=
      Option.map (·.ev) (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntry)
    bobDoneLrBaseKeysKg (tr.append x) = bobDoneLrBaseKeysKg tr ++
      (match optEv with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then [ek] else []
        | _ => []) ∧
    bobDonePqPksKg (tr.append x) = bobDonePqPksKg tr ++
      (match optEv with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => [pqpk]
        | _ => []) ∧
    ∀ p opk, opkUsedB (tr.append x) p opk =
      (opkUsedB tr p opk ||
        match optEv with
        | some (.OPKUsed q opk') => decide (q = p ∧ opk' = opk)
        | _ => false) := by
  intro optEv
  have hlen : (tr.append x).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlt : ∀ i < tr.length,
      (tr.append x).getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i := fun i hi => by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [at?_append_of_lt tr x hi]
  have hself : (tr.append x).getEventAt PQXDHEvent tr.length = optEv := by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [at?_append_self_proj]
    cases h : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntry) <;>
      simp [optEv, h]
  have hfm : ∀ {β : Type} (f : Option PQXDHEvent → Option β),
      (List.range (tr.append x).length).filterMap (fun i => f ((tr.append x).getEventAt PQXDHEvent i)) =
      (List.range tr.length).filterMap (fun i => f (tr.getEventAt PQXDHEvent i)) ++ (f optEv).toList := fun f => by
    rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hself,
      List.filterMap_congr fun i hi => by rw [hlt i (List.mem_range.mp hi)]]
    cases f optEv <;> rfl
  refine ⟨?_, ?_, fun p opk => ?_⟩
  · exact (hfm fun o => match o with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none).trans (congrArg _ (by
      cases optEv with | none => rfl | some ev => cases ev <;> (try rfl); dsimp only; split_ifs <;> rfl))
  · exact (hfm fun o => match o with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk | _ => none).trans (congrArg _ (by
      cases optEv with | none => rfl | some ev => cases ev <;> rfl))
  · unfold opkUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
    rw [hlen, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false, hself]
    congr 1
    · exact Bool.eq_iff_iff.mpr (by
        simp only [List.any_eq_true, List.mem_range]
        constructor <;> rintro ⟨i, hi, h⟩ <;> exact ⟨i, hi, by simpa only [hlt i hi] using h⟩)
    · cases optEv with | none => rfl | some ev => cases ev <;> rfl

theorem pqEvents_append_nonPQ {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (x : E)
    (h : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntry) = none) :
    bobDoneLrBaseKeysKg (tr.append x) = bobDoneLrBaseKeysKg tr ∧
    bobDonePqPksKg (tr.append x) = bobDonePqPksKg tr ∧
    ∀ p opk, opkUsedB (tr.append x) p opk = opkUsedB tr p opk := by
  have g := pqEvents_append tr x
  rw [h] at g
  simpa using g

theorem pqEvents_append_pqEv (tr : ExecTrace) (ev : PQXDHEvent) :
    bobDoneLrBaseKeysKg (tr.append (PQEvE ev)) = bobDoneLrBaseKeysKg tr ++
      (match ev with
        | .BobDone _ _ _ _ _ pqpk _ ek _ _ =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then [ek] else []
        | _ => []) ∧
    bobDonePqPksKg (tr.append (PQEvE ev)) = bobDonePqPksKg tr ++
      (match ev with | .BobDone _ _ _ _ _ pqpk _ _ _ _ => [pqpk] | _ => []) ∧
    ∀ p opk, opkUsedB (tr.append (PQEvE ev)) p opk =
      (opkUsedB tr p opk ||
        match ev with
        | .OPKUsed q opk' => decide (q = p ∧ opk' = opk)
        | _ => false) := by
  have g := pqEvents_append tr (PQEvE ev)
  rw [proj_inj_eq] at g
  cases ev <;> simpa only [Option.map_some] using g

theorem pqEvents_logSkippedKeysTr (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : Bytes) (n : UInt32) (tr : ExecTrace),
      bobDoneLrBaseKeysKg (logSkippedKeysTr s pk rIdx src ck n k tr) = bobDoneLrBaseKeysKg tr ∧
      bobDonePqPksKg (logSkippedKeysTr s pk rIdx src ck n k tr) = bobDonePqPksKg tr ∧
      ∀ p opk, opkUsedB (logSkippedKeysTr s pk rIdx src ck n k tr) p opk = opkUsedB tr p opk
  | 0, _, _, _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  | k + 1, ck, n, tr => by
    unfold logSkippedKeysTr
    have hs := pqEvents_append_nonPQ tr
      (TREvE (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx src)) rfl
    have ih := pqEvents_logSkippedKeysTr s pk rIdx src k (kdfCk ck).1 (n + 1)
      (tr.append (TREvE (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx src)))
    exact ⟨ih.1.trans hs.1, ih.2.1.trans hs.2.1, fun p opk => (ih.2.2 p opk).trans (hs.2.2 p opk)⟩

theorem trMsgKeys_attackerKnows {tr : ExecTrace} {salt seed : Bytes}
    (hsalt : salt.AttackerKnows tr) (hseed : seed.AttackerKnows tr) :
    (trMsgKeys salt seed).cipherKey.AttackerKnows tr ∧
    (trMsgKeys salt seed).macKey.AttackerKnows tr ∧
    (trMsgKeys salt seed).iv.AttackerKnows tr := by
  have hprk := DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hsalt hseed
  have hlit := DY.Literal.attacker_knows_literalToBytes (tr := tr)
  have hcat := DY.Concat.attacker_knows_concat (tr := tr)
  have hck : (trMsgKeys salt seed).cipherKey.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk (hcat _ _ (hlit _) (hlit _))
  have hmk : (trMsgKeys salt seed).macKey.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk (hcat _ _ hck (hcat _ _ (hlit _) (hlit _)))
  exact ⟨hck, hmk, DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk (hcat _ _ hmk (hcat _ _ (hlit _) (hlit _)))⟩

theorem exists_trWire_rep_with_pqTerm_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {b : HwBytes} {parsed : SignalMessage}
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (rk_term ct_term pq_term : Bytes)
    (hrk_knows : rk_term.AttackerKnows tr)
    (hct_knows : ct_term.AttackerKnows tr)
    (hpq_knows : pq_term.AttackerKnows tr)
    (hrk_gamma : gamma interp S g rk_term = parsed.senderRatchetKey.bytes.toList)
    (hct_gamma : gamma interp S g ct_term = parsed.ciphertext) :
    ∃ (v : DY.TrWire.EncodingVariation),
      let wire' := DY.TrWire.trWireMsg (UInt8.ofBitVec parsed.messageVersion) rk_term
        (UInt32.ofBitVec parsed.counter) (UInt32.ofBitVec parsed.previousCounter)
        ct_term pq_term v
      v ≠ DY.TrWire.canonicalVariation ∧
      wire'.AttackerKnows tr ∧
      gamma interp S g wire' = b.take (b.length - 8) ∧
      (b.drop (b.length - 8)).length = DY.Trunc.trunc8Length ∧
      b = gamma interp S g wire' ++ b.drop (b.length - 8) ∧
      ∀ (mac_term : Bytes), mac_term.AttackerKnows tr →
        mac_term.length = DY.Trunc.trunc8Length →
        gamma interp S g mac_term = b.drop (b.length - 8) →
        spqrHeadedKg mac_term = false →
        let t' := DY.Concat.concat wire' mac_term
        let msg' : TRSignalMsg :=
          { wire := wire', mac := mac_term,
            version := UInt8.ofBitVec parsed.messageVersion % 16,
            ratchetKey := rk_term, counter := UInt32.ofBitVec parsed.counter,
            ciphertext := ct_term, pqRatchet := pq_term }
        t'.AttackerKnows tr ∧
        gamma interp S g t' = b ∧
        parseTrSignalMsg t' = some msg' ∧
        msg'.version.toNat = parsed.messageVersion.toNat ∧
        msg'.ratchetKey = rk_term ∧
        msg'.counter.toNat = parsed.counter.toNat ∧
        msg'.ciphertext = ct_term ∧
        msg'.pqRatchet = pq_term ∧
        (gamma interp S g pq_term = parsed.pqRatchet →
          t' ∈ recvRepresentationsOnKg interp S g tr b) := by
  obtain ⟨v, f, mac, hv_ne, hb, hmac_len, _, hv4, _, _, _,
      hver_m, hrk_m, hctr_m, hpc_m, hct_m⟩ :=
    DY.Libsignal.TripleRatchet.Refinement.trWireBytes_covered_uniform b parsed hTryFrom
  refine ⟨v, ?_⟩
  intro wire'
  have hwire_knows : wire'.AttackerKnows tr :=
    DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _ hrk_knows hct_knows hpq_knows
  have hf_eq : (⟨(UInt8.ofBitVec parsed.messageVersion).toNat, gamma interp S g rk_term,
        (UInt32.ofBitVec parsed.counter).toNat, (UInt32.ofBitVec parsed.previousCounter).toNat,
        gamma interp S g ct_term⟩ : DY.Libsignal.Refinement.WireFields) = f := by
    cases f
    simp only [UInt8.toNat_ofBitVec, UInt32.toNat_ofBitVec]
    dsimp only at hver_m hrk_m hctr_m hpc_m hct_m
    rw [hver_m, hrk_gamma.trans hrk_m, hctr_m, hpc_m, hct_gamma.trans hct_m]
  have hwire_gamma : gamma interp S g wire' =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire') v f (gamma interp S g pq_term) := by
    dsimp only [wire']
    rw [DY.Libsignal.Composed.Refinement.gamma_trWireMsg, hf_eq]
  have hb_inst := hb (g.addr wire') (gamma interp S g pq_term)
  have hmac_len8 : mac.length = 8 := hmac_len
  have htake : b.take (b.length - 8) =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire') v f (gamma interp S g pq_term) := by
    rw [hb_inst, List.length_append, hmac_len8, Nat.add_sub_cancel]
    exact List.take_left' rfl
  have hdrop : b.drop (b.length - 8) = mac := by
    rw [hb_inst, List.length_append, hmac_len8, Nat.add_sub_cancel]
    exact List.drop_left' rfl
  have hwire_take : gamma interp S g wire' = b.take (b.length - 8) :=
    hwire_gamma.trans htake.symm
  have hb_split : b = gamma interp S g wire' ++ b.drop (b.length - 8) := by
    rw [hwire_gamma, hdrop, ← hb_inst]
  refine ⟨hv_ne, hwire_knows, hwire_take, by rw [hdrop, hmac_len8]; rfl, hb_split, ?_⟩
  intro mac_term hmac_kn hmac_len_t hmac_gam hmac_ns t' msg'
  have ht'_kn : t'.AttackerKnows tr := DY.Concat.attacker_knows_concat _ _ _ hwire_knows hmac_kn
  have ht'_gam : gamma interp S g t' = b := by
    dsimp only [t']
    rw [Symbolic.Swarm.CREF.TR.RecvRep.gamma_concat, hmac_gam, ← hb_split]
  have hparse : parseTrSignalMsg t' = some msg' := by
    unfold parseTrSignalMsg
    have hlen : t'.length - DY.Trunc.trunc8Length = wire'.length := by
      dsimp only [t']; rw [DY.Concat.length_concat, hmac_len_t]; omega
    rw [hlen, DY.Concat.split_concat]
    simp [Bind.bind, Pure.pure, wire', msg', DY.TrWire.trWireMsgFields?_trWireMsg]
  have hver_eq : msg'.version.toNat = parsed.messageVersion.toNat := by
    dsimp only [msg']
    rw [UInt8.toNat_mod, UInt8.toNat_ofBitVec]
    change parsed.messageVersion.toNat % 16 = parsed.messageVersion.toNat
    omega
  refine ⟨ht'_kn, ht'_gam, hparse, hver_eq, rfl, UInt32.toNat_ofBitVec, rfl, rfl, fun hpq_gam => ?_⟩
  refine ⟨ht'_kn, ht'_gam, by rw [hparse]; rfl, fun msg1 hmsg1 => ?_⟩
  cases Option.some.inj (hparse.symm.trans hmsg1)
  refine ⟨hwire_take, hmac_gam, hmac_ns, fun m hm_try => ?_⟩
  cases Except.ok.inj (hTryFrom.symm.trans hm_try)
  exact ⟨hct_gamma, hrk_gamma, hpq_gam, UInt32.toNat_ofBitVec, hver_eq⟩

theorem realOpaqueSem_spqr_interpOfParams {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) :
    let interp' := interpOfParams interp realPEParams
    (realOpaqueSem interp).init = spqrInitOf interp' ∧
    (realOpaqueSem interp).recvState = spqrRecvStateOf interp' := by
  intro interp'
  have hF : DY.Libsignal.Refinement.sha256CompressFunction interp' = realCrypto.F :=
    (sha256CompressFunction_interpOfParams interp realPEParams).trans hmatch.1.symm
  have hK : mlkemOf interp' = realPqxdhPrims.K :=
    mlkemOf_interpOfParams interp realPEParams
  have hH : hmacFnOf interp' = hmacFnOfSha realCrypto.F :=
    hmacFnOf_interpOfParams interp realPEParams
  constructor
  · funext k p
    unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
      spqrInitOf spqrInitB
    rw [hF, hK, hH, spqrDepsWithMac_hmacFnOfSha]; rfl
  · funext st msg
    unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrRecvStateKg
      spqrRecvStateOf spqrRecvStateB spqrRecvB spqrV1RecvWithMac
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1Recv_eq, hF, hK, hH,
      spqrDepsWithMac_hmacFnOfSha]
    dsimp only
    cases (CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel
      (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F realPqxdhPrims.K)
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F)).recv st msg <;> rfl

/-- Lift a `MoveHooks` preservation proof over any non-setup, non-corrupt-registration `Step`. -/
theorem step_traceOk_of_moveHooks {S : Symbolic.Proofs.DyWP.MoveEntryWP.EntrySpec}
    (H : Symbolic.Proofs.DyWP.MoveEntryWP.MoveHooks S)
    {s : Step} {tr : ExecTrace}
    (hns : s.cls ≠ .setup) (hnc : ∀ p i, s ≠ .registerCorruptIdentity p i)
    (h : S.TraceOk tr) (hb : S.Bound (s.next tr)) :
    S.TraceOk (s.next tr) := by
  rcases step_next_classify s tr with
    ⟨m, hm, hms, _⟩ | hself | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm] at hb ⊢; exact H.move_next_nonSetup hms h hb
  · rw [hself]; exact h
  · exact absurd rfl hns
  · exact absurd rfl hns
  · exact absurd rfl hns
  · exact absurd rfl hns
  · exact absurd rfl (hnc p i)

/-- Lift a `MoveHooks` preservation proof over `runSteps ss tr` for non-setup, non-corrupt steps. -/
theorem runSteps_traceOk_of_moveHooks {S : Symbolic.Proofs.DyWP.MoveEntryWP.EntrySpec}
    (H : Symbolic.Proofs.DyWP.MoveEntryWP.MoveHooks S) :
    ∀ (ss : List Step) {tr : ExecTrace},
      (∀ s ∈ ss, s.cls ≠ .setup ∧ ∀ p i, s ≠ .registerCorruptIdentity p i) →
      S.TraceOk tr → S.Bound (DY.Libsignal.Composed.Refinement.runSteps ss tr) →
      S.TraceOk (DY.Libsignal.Composed.Refinement.runSteps ss tr)
  | [], _, _, h, _ => h
  | s :: ss, tr, hss, h, hb => by
    have hs := hss s (List.mem_cons_self ..)
    have hle := Symbolic.Proofs.Keygen.SlotEnv.runSteps_le ss (s.next tr)
    exact runSteps_traceOk_of_moveHooks H ss
      (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))
      (step_traceOk_of_moveHooks H hs.1 hs.2 h (S.bound_le hle hb)) hb

private def setupKeyProvSpec (a b : Participant) : Symbolic.Proofs.DyWP.MoveEntryWP.EntrySpec where
  Bound := fun _ => True
  PTR := fun _ _ _ _ => True
  PPQ := fun _ _ p st =>
    (p = a → st.kind = .identity → st.sk = randTerm 0 32) ∧
    (p = b → st.kind = .identity → st.sk = randTerm 5 32) ∧
    (p = b → st.kind = .signedPrekey → st.sk = randTerm 10 32)
  PEv := fun _ _ ev =>
    (∀ ik vk hon, ev = .IdentityRegistered a ik vk hon → ik = DY.DiffieHellman.dhPk (randTerm 0 32)) ∧
    (∀ ik vk hon, ev = .IdentityRegistered b ik vk hon → ik = DY.DiffieHellman.dhPk (randTerm 5 32))
  bound_le := by intros; trivial
  ptr_mono := by intros; assumption
  ppq_mono := by intros; assumption
  pev_mono := by intro _ _ _ _ _ h; exact h

/-- Setup key-provenance invariants on any `MatchesEventsAtKeygen` prefix `runTraceN ks ss`. -/
theorem setupKeyProv_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds bobBk ss evs vis} (hne : ks.alice ≠ ks.bob)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk
      (DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks) ss evs vis) :
    let tr := runTraceN ks ss
    (∀ i st, (tr.at? i : Option PQXDHStEntry) = some ⟨⟨ks.alice, st⟩⟩ →
      st.kind = .identity → st.sk = randTerm 0 32) ∧
    (∀ i st, (tr.at? i : Option PQXDHStEntry) = some ⟨⟨ks.bob, st⟩⟩ →
      st.kind = .identity → st.sk = randTerm 5 32) ∧
    (∀ i st, (tr.at? i : Option PQXDHStEntry) = some ⟨⟨ks.bob, st⟩⟩ →
      st.kind = .signedPrekey → st.sk = randTerm 10 32) ∧
    (∀ i ik vk hon, (tr.at? i : Option PqEvEntry) = some ⟨.IdentityRegistered ks.alice ik vk hon⟩ →
      ik = DY.DiffieHellman.dhPk (randTerm 0 32)) ∧
    (∀ i ik vk hon, (tr.at? i : Option PqEvEntry) = some ⟨.IdentityRegistered ks.bob ik vk hon⟩ →
      ik = DY.DiffieHellman.dhPk (randTerm 5 32)) := by
  let Sp := setupKeyProvSpec ks.alice ks.bob
  have hno : ∀ {ev : PQXDHEvent}, (∀ p ik vk hon, ev ≠ .IdentityRegistered p ik vk hon) →
      (∀ ik vk hon, ev = .IdentityRegistered ks.alice ik vk hon → ik = DY.DiffieHellman.dhPk (randTerm 0 32)) ∧
      (∀ ik vk hon, ev = .IdentityRegistered ks.bob ik vk hon → ik = DY.DiffieHellman.dhPk (randTerm 5 32)) :=
    fun h => ⟨fun ik vk hon he => absurd he (h _ ik vk hon), fun ik vk hon he => absurd he (h _ ik vk hon)⟩
  have hpq : ∀ tr p hId, TracefulAt Sp tr (fun _ _ => True) (DY.Libsignal.PQXDH.genPQPrekey p hId) :=
    fun _ p hId => TracefulAt.genPQPrekey_of (S := Sp) p hId
      (fun _ _ _ => hno fun _ _ _ _ h => by cases h)
      (fun _ _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩)
  have hopk : ∀ tr p, TracefulAt Sp tr (fun _ _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey p) :=
    fun _ p => TracefulAt.genOneTimePrekey_of (S := Sp) p
      (fun _ _ _ => hno fun _ _ _ _ h => by cases h)
      (fun _ _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩)
  have hpairs : ∀ p hId n tr, TracefulAt Sp tr (fun _ _ => True)
      (DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs p hId n) := fun p hId n => by
    induction n with
    | zero => exact fun _ => TracefulAt.pure fun _ => trivial
    | succ n ih => exact fun tr => (ih tr).bind fun tr₁ _ _ _ => (hopk tr₁ p).bind fun tr₂ _ _ _ =>
        (hpq tr₂ p hId).bind fun _ _ _ _ => TracefulAt.pure fun _ => trivial
  have h1 := Symbolic.Swarm.CREF.TR.runs_registerIdentity_a ks.alice
  have h2 := Symbolic.Swarm.CREF.TR.runs_registerIdentity_b hne
  have h3 := Symbolic.Swarm.CREF.TR.runs_genSignedPrekey ks.alice ks.bob
  have htr1 : Sp.TraceOk (Symbolic.Swarm.CREF.TR.setupTr1 ks.alice) := h1.2 ▸
    (TracefulAt.registerIdentity_of (S := Sp) ks.alice
      (fun _ _ _ => ⟨fun _ _ _ h => by injection h with _ hik; simpa [DY.Trace.length_eq_1] using hik.symm,
        fun _ _ _ h => by injection h with hba; exact absurd hba hne⟩)
      (fun _ _ _ => ⟨(fun _ _ => by simp [DY.Trace.length_eq_1]), fun h => absurd h hne, fun h => absurd h hne⟩)
      (EntrySpec.TraceOk.nil Sp) trivial).1
  have htr2 : Sp.TraceOk (Symbolic.Swarm.CREF.TR.setupTr2 ks.alice ks.bob) := h2.2 ▸
    (TracefulAt.registerIdentity_of (S := Sp) ks.bob
      (fun _ _ _ => ⟨fun _ _ _ h => by injection h with hba; exact absurd hba.symm hne,
        fun _ _ _ h => by injection h with _ hik; simpa [Symbolic.Swarm.CREF.TR.setupTr1,
          DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2] using hik.symm⟩)
      (fun _ _ _ => ⟨fun h => absurd h.symm hne,
        (fun _ _ => by simp [Symbolic.Swarm.CREF.TR.setupTr1,
          DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]),
        (fun _ h => by cases h)⟩) htr1 trivial).1
  have htr3 : Sp.TraceOk (Symbolic.Swarm.CREF.TR.setupTr3 ks.alice ks.bob) := h3.2 ▸
    (TracefulAt.genSignedPrekey_of (S := Sp) ks.bob 9 (fun _ _ _ => hno fun _ _ _ _ h => by cases h)
      (fun _ _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ => by
        simp [Symbolic.Swarm.CREF.TR.setupTr2, Symbolic.Swarm.CREF.TR.setupTr1,
          DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])⟩) htr2 trivial).1
  have hsetup : Sp.TraceOk (DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks) := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.setupTraceN DY.Libsignal.Composed.Refinement.Keygen.setupActN
    rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, h1.1, h1.2]; dsimp only
    rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, h2.1, h2.2]; dsimp only
    rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, h3.1, h3.2]; dsimp only
    exact ((hpq _ ks.bob 9).bind fun tr₁ _ _ _ => (hpairs ks.bob 9 ks.nB tr₁).bind fun tr₂ _ _ _ =>
      (TracefulAt.genSignedPrekey_of (S := Sp) ks.alice 4 (fun _ _ _ => hno fun _ _ _ _ h => by cases h)
        (fun _ _ _ => ⟨(fun _ h => by cases h), fun h => absurd h hne, fun h => absurd h hne⟩)).bind
      fun tr₃ _ _ _ => (hpq tr₃ ks.alice 4).bind fun tr₄ _ _ _ => hpairs ks.alice 4 ks.nA tr₄) htr3 trivial |>.1
  have hok : Sp.TraceOk (runTraceN ks ss) := runSteps_traceOk_of_moveHooks (S := Sp)
    ⟨fun _ _ h _ => hno h,
     fun _ a' b' i r bh => TracefulAt.aliceStart_of (fun _ _ h _ => hno h) a' b' i r bh (by intros; trivial),
     fun _ b' a' kh r mh pq sp => TracefulAt.bobStart_of (fun _ _ h _ => hno h) b' a' kh r mh pq sp (by intros; trivial),
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial⟩
    ss (fun s hs => ⟨matchesEventsAtKeygen_no_setup hm s hs,
      Symbolic.Proofs.DyWP.TraceWP.noCorruptReg_of_matchesEventsAtKeygen hm s hs⟩) hsetup trivial
  exact ⟨fun _ _ h hk => (hok.at?_pq h).2.1 rfl hk,
    fun _ _ h hk => (hok.at?_pq h).2.2.1 rfl hk,
    fun _ _ h hk => (hok.at?_pq h).2.2.2 rfl hk,
    fun _ ik vk hon h => (hok.at?_ev h).2.1 ik vk hon rfl,
    fun _ ik vk hon h => (hok.at?_ev h).2.2 ik vk hon rfl⟩

theorem isCurrentSnapshot_of_le {tr T : ExecTrace} {idx : Nat}
    (hle : tr ≤ T) (hlt : idx < tr.length) (hcur : isCurrentSnapshot T idx = true) :
    isCurrentSnapshot tr idx = true :=
  Symbolic.Swarm.CREF.TR.isCurrentSnapshot_of_le_rfb1 hle hlt hcur

theorem mem_availableStatesKeygen_of_cases {ks : KeygenSetup} {ss : List Step} {T : ExecTrace}
    {st' : TRState}
    (hcases : ∀ i (p : Participant) (st : TRState), (T.at? i : Option StEntry) = some ⟨⟨p, st⟩⟩ →
      ((runTraceN ks ss).at? i : Option StEntry) = some ⟨⟨p, st⟩⟩ ∨ st = st') :
    ∀ st ∈ availableStatesKeygen ks T, st ∈ availableStatesKeygen ks (runTraceN ks ss) ∨ st = st' := by
  intro st hmem
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨i, _, hls_eq⟩ := List.mem_filterMap.mp hls
  unfold DY.ExecTrace.getLocalStateAt at hls_eq
  rcases hat : (T.at? i : Option StEntry) with _ | ⟨⟨p, st₀⟩⟩ <;> rw [hat] at hls_eq
  · cases hls_eq
  · cases Option.some.inj hls_eq
    exact (hcases i p st₀ hat).imp_left (mem_availableStatesKeygen_of_trStateStoredAt ks ss)

/-! ## `paddedVarint` / `FieldWF` and zero-size `randTerm` helpers -/

private theorem paddedVarint_zero_len_aux :
    ∀ (k n : Nat), n < 128 ^ (k + 1) → (DY.Libsignal.Refinement.paddedVarint n 0).length ≤ k + 1
  | 0, n, h => by
    have h' : n < 128 := by simpa using h
    rw [DY.Libsignal.Refinement.paddedVarint]; simp [h']
  | k + 1, n, h => by
    rw [DY.Libsignal.Refinement.paddedVarint]
    by_cases h' : n < 128
    · simp [h']
    · have ih := paddedVarint_zero_len_aux k (n / 128)
        (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h; exact h)
      simp only [h', false_and, ↓reduceIte, List.length_cons]; omega

theorem paddedVarint_zero_len_le {n : Nat} (hn : n < 2 ^ 64) :
    (DY.Libsignal.Refinement.paddedVarint n 0).length ≤ 10 :=
  paddedVarint_zero_len_aux 9 n (lt_of_lt_of_le hn (by decide))

theorem fieldWF_bytes_zero {tag : Nat} {b : HwBytes}
    (ht : tag = 1 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6) (hb : b.length < 2 ^ 64) :
    DY.Libsignal.Refinement.FieldWF tag 0 0 (.bytes b) where
  tag_pos := by omega
  tag_lt := by omega
  key_len := paddedVarint_zero_len_le
    (by simp [DY.TrWire.PbValue.wireType, CryptoVerification.LibsignalProtoCodec.WireType.toNat]; omega)
  head_lt := hb
  head_len := paddedVarint_zero_len_le hb
  wireType := by simp only [DY.Libsignal.Refinement.WireTypeOk]; omega

theorem fieldWF_varint_zero {tag n : Nat} (ht : tag = 2 ∨ tag = 3) (hn : n < 2 ^ 64) :
    DY.Libsignal.Refinement.FieldWF tag 0 0 (.varint n) where
  tag_pos := by omega
  tag_lt := by omega
  key_len := paddedVarint_zero_len_le
    (by simp [DY.TrWire.PbValue.wireType, CryptoVerification.LibsignalProtoCodec.WireType.toNat]; omega)
  head_lt := hn
  head_len := paddedVarint_zero_len_le hn
  wireType := by simp only [DY.Libsignal.Refinement.WireTypeOk]; omega

theorem gamma_randTerm_zero (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) :
    gamma interp S g (randTerm ts 0) = [] :=
  Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_zero interp S g ts

/-! ## Shared Primitives, SPQR, `Step`, and `StepInvAtKg` Single-Snapshot Frame -/

theorem preCond_of_stepIn_kg (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace)
    (h : reachability.PreCond (stepIn c x) tr) :
    c.PreCond x tr := (inst.pf_pre x tr).mpr h

theorem getKey_eq_some_of_at?_kg {tr : ExecTrace} {p : Participant} {i : Nat}
    {k : DY.Libsignal.PQXDH.KeyKind} {sk : Bytes}
    (h : (tr.at? i : Option PQXDHStEntry) = some ⟨⟨p, { kind := k, sk }⟩⟩) :
    ((DY.Libsignal.PQXDH.getKey p i k).run tr).1 = some sk := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst,
    Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_fst,
    Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_snd, h]
  simp only [↓reduceIte, _root_.guard, DY.Traceful.run_eq_1]; rfl

theorem exposures_kind_leak_kg {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') : v.kind = .leak := by
  rcases List.mem_append.mp hv with h | h <;> obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp h
  · unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
    split at hj <;> (try cases hj) <;> rfl
  · unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
    split at hj <;> (try cases hj) <;> rfl

theorem exposures_not_send_kg {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') (hk : v.kind = .send) : False := by
  rw [exposures_kind_leak_kg hv] at hk; cases hk

theorem spqrHeadedKg_litOf (b : HwBytes) : spqrHeadedKg (litOf b) = false := by
  unfold spqrHeadedKg litOf; simp only [DY.Bytes.view?_pack_cross]; rfl

theorem spqrHeadedKg_trunc8 (x : Bytes) : spqrHeadedKg (DY.Trunc.trunc8 x) = false := by
  dsimp only [spqrHeadedKg, DY.Trunc.trunc8, DY.Trunc.CanTrunc8.trunc8]
  simp only [DY.Bytes.view?_pack_cross]; rfl

theorem assumedInjectiveKg_trunc8 (x : Bytes) :
    assumedInjectiveKg (DY.Trunc.trunc8 x) = true := by
  unfold assumedInjectiveKg
  have hv : (DY.Trunc.trunc8 x).view? DY.Trunc.Trunc8.SubF = some { input := x } :=
    DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) { input := x }
  rw [hv]; simp

theorem realPEParams_modelAgree {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) : ModelAgree interp realPEParams := hmatch

theorem cryptoOf'_interpOfParams_kg (interp : ExternInterpretation) (P : PEParams)
    (E D : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block := fun _ b => b) :
    cryptoOf' (interpOfParams interp P) E D = cryptoOf' interp E D := by
  unfold cryptoOf'
  simp only [sha256CompressFunction_interpOfParams,
    fun s p => interpOfParams_other interp P x25519AgreementSymbol [s, p] (by decide),
    fun s => interpOfParams_other interp P x25519PublicKeySymbol [s] (by decide)]

theorem interpW_interpOfParams_kg (interp : ExternInterpretation) (P : PEParams) :
    interpW (interpOfParams interp P) = interpW interp := by
  unfold interpW
  simp only [fun k iv pt => interpOfParams_other interp P aesCbcEncryptSymbol
      [pt, keyToBytes32 k, CryptoGames.CBC.blockToBytesLE iv] (by decide),
    fun k iv ct => interpOfParams_other interp P aesCbcDecryptSymbol
      [ct, keyToBytes32 k, CryptoGames.CBC.blockToBytesLE iv] (by decide)]

theorem spqrV1RecvWithMac_interpOfParams_real {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) :
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrV1RecvWithMac
      (sha256CompressFunction (interpOfParams interp realPEParams))
      (Symbolic.Swarm.TRREF.SpqrSemOf.mlkemOf (interpOfParams interp realPEParams))
      (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOf (interpOfParams interp realPEParams)) =
      spqrV1Recv realCrypto.F realPqxdhPrims.K := by
  unfold Symbolic.Swarm.TRREF.SpqrSemOf.spqrV1RecvWithMac
  rw [sha256CompressFunction_interpOfParams, mlkemOf_interpOfParams,
    hmacFnOf_interpOfParams, ← hmatch.1]
  change CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel
      (Symbolic.Swarm.TRREF.SpqrSemOf.spqrDepsWithMac realCrypto.F realPqxdhPrims.K
        (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOfSha realCrypto.F))
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F) = _
  rw [Symbolic.Swarm.TRREF.SpqrSemOf.spqrDepsWithMac_hmacFnOfSha]; rfl

theorem gamma_spqrRecv_realOpaqueSem {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) (g : Ghost) (spqr msgPq : Bytes)
    (pqSt pqMsg newPqrState : HwBytes) (pqrKey : Salt)
    (hst : gamma interp (realOpaqueSem interp) g spqr = pqSt)
    (hmsg : gamma interp (realOpaqueSem interp) g msgPq = pqMsg)
    (hrecv : (spqrV1 realCrypto.F realPqxdhPrims.K).recv pqSt pqMsg =
      .ok (newPqrState, pqrKey)) :
    gamma interp (realOpaqueSem interp) g
      (({ st := spqr, msg := msgPq } : DY.Spqr.RecvState.SubF Bytes).pack) = newPqrState ∧
    gamma interp (realOpaqueSem interp) g
      (({ st := spqr, msg := msgPq } : DY.Spqr.RecvKey.SubF Bytes).pack) =
      spqrKeyBytes (saltToBytes pqrKey) := by
  let i' := interpOfParams interp realPEParams
  have hrecv' : (spqrModelOf i').recv pqSt pqMsg = .ok (newPqrState, pqrKey) := by
    rwa [spqrModelOf_interpOfParams (realPEParams_modelAgree hmatch)]
  obtain ⟨hst_of, hkey_of⟩ := spqrRecvOf_of_recv_ok i' hrecv'
  have hst_eq : realSpqrRecvStateKg pqSt pqMsg =
      Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvStateOf i' pqSt pqMsg := by
    unfold realSpqrRecvStateKg Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvStateOf
      Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvStateB Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvB
    rw [spqrV1RecvWithMac_interpOfParams_real hmatch]
    cases (spqrV1Recv realCrypto.F realPqxdhPrims.K).recv pqSt pqMsg <;> rfl
  have hkey_eq : realSpqrRecvKeyKg pqSt pqMsg = spqrRecvKeyOf i' pqSt pqMsg := by
    unfold realSpqrRecvKeyKg spqrRecvKeyOf
      Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvKeyB Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvB
    rw [spqrV1RecvWithMac_interpOfParams_real hmatch]
    cases (spqrV1Recv realCrypto.F realPqxdhPrims.K).recv pqSt pqMsg with
    | ok p => rcases p with ⟨_, _ | _⟩ <;> rfl
    | error _ => rfl
  rw [gamma_spqrRecvState, gamma_spqrRecvKey, hst, hmsg]
  dsimp only [realOpaqueSem]; rw [hst_eq, hkey_eq, hst_of, hkey_of]; exact ⟨rfl, rfl⟩

theorem modelRunWFN_snoc_stateLoad_of_current_kg {ks : KeygenSetup} {ss : List Step}
    {s : Step} {p : Participant} {k : Nat} {b : Bool} (hm : ModelRunWFN ks ss)
    (hpre : s.PreCond (runTraceN ks ss)) (hloc : s.LocalOk (runTraceN ks ss))
    (hload : s.stateLoad? = some (p, k, b))
    (hcurr : isCurrentSnapshot (runTraceN ks ss) k = true) :
    ModelRunWFN ks (ss ++ [s]) := by
  refine ⟨hm.1, hm.2.1, (stepsWF_append_iff ss [s] _).mpr ⟨hm.2.2.1, hpre, hloc, trivial⟩, ?_⟩
  intro i j si sj p' k' b' hij hi hj hload_i hok_i hload_j
  by_cases hjlt : j < ss.length
  · have hilt : i < ss.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok_i
    exact hm.2.2.2 i j si sj p' k' b' hij hi hj hload_i hok_i hload_j
  · have hj_eq : j = ss.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_append, List.length_singleton] at this; omega
    subst hj_eq
    rw [List.getElem?_append_left hij] at hi
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    cases Option.some.inj hj; rw [hload] at hload_j
    cases Option.some.inj hload_j
    rw [List.take_append_of_le_length (Nat.le_of_lt hij)] at hok_i
    have hsplit : ss = ss.take i ++ si :: ss.drop (i + 1) := by
      have hd : ss.drop i = si :: ss.drop (i + 1) :=
        (List.getElem?_eq_some_iff.mp hi).2 ▸ (List.cons_getElem_drop_succ (h := hij)).symm
      rw [← hd, List.take_append_drop]
    have htr_ss : runTraceN ks ss =
        runSteps (ss.drop (i + 1)) (si.next (runTraceN ks (ss.take i))) := by
      unfold runTraceN; conv_lhs => rw [hsplit]
      rw [runSteps_append]; rfl
    have hfalse := Symbolic.Proofs.DyWP.StepWP.not_isCurrentSnapshot_of_step_stateLoad_true
      hload_i hok_i (htr_ss ▸ runSteps_le _ _)
    rw [hcurr] at hfalse; cases hfalse

theorem isCurrentSnapshot_unique_of_role_kg {ks : KeygenSetup} {tr : ExecTrace}
    {p : Participant} {st₁ st₂ : TRState} {i₁ i₂ : Nat}
    (hrole : RoleSnapshotsKg ks tr)
    (hst₁ : ((getLocalState p i₁ : Traceful TRState).run tr).1 = some st₁)
    (hst₂ : ((getLocalState p i₂ : Traceful TRState).run tr).1 = some st₂)
    (hcur₁ : isCurrentSnapshot tr i₁ = true) (hcur₂ : isCurrentSnapshot tr i₂ = true) :
    i₁ = i₂ ∧ st₁ = st₂ := by
  have ht₁ := at?_eq_some_of_getLocalState_some hst₁
  have ht₂ := at?_eq_some_of_getLocalState_some hst₂
  have hinit : st₁.initiator = st₂.initiator := (hrole p st₁ i₁ ht₁).trans (hrole p st₂ i₂ ht₂).symm
  have hlt_false : ∀ {a b : Nat} {sa sb : TRState}, a < b →
      (tr.at? a : Option StEntry) = some ⟨⟨p, sa⟩⟩ →
      (tr.at? b : Option StEntry) = some ⟨⟨p, sb⟩⟩ →
      isCurrentSnapshot tr a = true → sa.initiator = sb.initiator → False := by
    intro a b sa sb hab ha hb hca hini
    have hlt_b := lt_length_of_at?_some hb
    unfold isCurrentSnapshot getStoredLocalStateAt? at hca
    rw [ha] at hca; simp only [Option.map_some, List.all_eq_true] at hca
    have h := hca b (List.mem_range'.mpr ⟨b - (a + 1), by omega, by omega⟩)
    rw [hb] at h; simp [hini] at h
  have hi : i₁ = i₂ := by
    rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exact False.elim (hlt_false hlt ht₁ ht₂ hcur₁ hinit)
    · exact heq
    · exact False.elim (hlt_false hgt ht₂ ht₁ hcur₂ hinit.symm)
  subst hi; rw [hst₁, Option.some.injEq] at hst₂; exact ⟨rfl, hst₂⟩

theorem lastSent_encTr (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) :
    lastSent tr (encTr tr me stateIdx coinsLen st) = some (encMsg st coinsLen tr.length) := by
  have hm : ((encTr tr me stateIdx coinsLen st).at? (tr.length + 6) : Option DY.Network.ExecEntryT) =
      some ⟨encMsg st coinsLen tr.length⟩ := by
    unfold encTr
    have heq : (tr.append (⟨32⟩ : DY.Random.ExecEntryT)
        |>.append (⟨coinsLen⟩ : DY.Random.ExecEntryT)
        |>.append (⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :
          DY.Network.ExecEntryT)
        |>.append (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs)
          st.ns (randTerm tr.length 32)))
        |>.append (TREvE (.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2
          (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1
          st.ns st.rIdx stateIdx))
        |>.append (⟨⟨me, Symbolic.Swarm.CREF.SendWire.encSt st coinsLen tr.length⟩⟩ : StEntry)).length =
        tr.length + 6 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [← heq]; exact Symbolic.Proofs.DyWP.TraceWP.at?_append_length _ _
  unfold lastSent
  simp only [encTr_length, show tr.length < tr.length + 7 by omega, ↓reduceIte,
    show tr.length + 7 - 1 = tr.length + 6 by omega, DY.Trace.getMessageSentAt_eq_1, hm]

theorem step_messageEncrypt_ok_inv {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    {tr : ExecTrace} (hloc : (Step.messageEncrypt me stateIdx coinsLen pqIdx).LocalOk tr)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr = true) :
    pqIdx = tr.length + 2 ∧
    ∃ st : TRState,
      ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      st.ns ≠ u32Max ∧
      (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr =
        encTr tr me stateIdx coinsLen st := by
  have hok_act : ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr).1.isSome =
      true :=
    (stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, coinsLen, pqIdx) tr).symm.trans hok
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok_act
  rcases hget : ((getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hget] at hok_act; simp at hok_act
  rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hget, getLocalState_snd] at hok_act
  dsimp only at hok_act
  by_cases hns : st.ns ≠ u32Max
  · rcases hloc.2 with rfl | rfl
    · refine ⟨rfl, st, rfl, hns, (stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
        (me, stateIdx, coinsLen, encryptOwnSpqrKeyIdx tr) tr).trans ?_⟩
      simpa [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
        run_bind_pure_val, DY.Libsignal.TripleRatchet.messageEncrypt.reachability,
        DY.ReachabilityConfig.make, encryptOwnSpqrKeyIdx] using encrypt_next_of_some (coinsLen := coinsLen) hget hns
    · exfalso
      let tr3 := ((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
        (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
        (⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ : DY.Network.ExecEntryT)
      have hnone3 : (tr3.at? (encryptAbortAfterSpqrIdx tr) : Option DY.Network.ExecEntryT) = none :=
        Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt tr3 (by
          simp [tr3, encryptAbortAfterSpqrIdx, DY.Trace.append_eq_1, DY.Trace.length_eq_2])
      simp only [tr3, DY.Trace.append_eq_1, randTerm] at hnone3
      simp [_root_.guard, hns, Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst,
        Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, DY.Traceful.run_pure,
        DY.Random.genRand_eq_1, DY.Network.sendMessage_eq_1, DY.Network.receiveMessage_eq_1,
        DY.appendEntry_eq_1, DY.getEntry_eq_1, DY.Traceful.run_mk, DY.Trace.append_eq_1,
        DY.Trace.length_eq_2, hnone3] at hok_act
  · simp [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, _root_.guard, hns,
      DY.Traceful.run_failure] at hok_act

theorem frame_sessionBaseKeys_and_pq_of_nonPQ_ext_kg {tr T : ExecTrace} {k : Nat}
    {p : Participant} {stateIdx : Nat} {st st' : TRState} (hle : tr ≤ T)
    (hnon_pq : ∀ i, (T.at? i : Option PqEvEntry) = (tr.at? i : Option PqEvEntry))
    (hnon_comp : ∀ i, (T.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)))
    (hst_ne : ∀ i, i ≠ k → (T.at? i : Option StEntry) = (tr.at? i : Option StEntry))
    (hst_k : (T.at? k : Option StEntry) = some ⟨⟨p, st'⟩⟩)
    (hst_old : ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st)
    (hsinfo : st'.sessionInfo p = st.sessionInfo p) :
    (∀ s0, sessionHandshakeEvents T s0 = sessionHandshakeEvents tr s0) ∧
    (sessionBaseKeys T k = sessionBaseKeys tr stateIdx) ∧
    (∀ j, j ≠ k → sessionBaseKeys T j = sessionBaseKeys tr j) ∧
    bobDoneLrBaseKeysKg T = bobDoneLrBaseKeysKg tr ∧
    bobDonePqPksKg T = bobDonePqPksKg tr ∧
    (∀ q opk, opkUsedB T q opk = opkUsedB tr q opk) := by
  have hlen_le := DY.Trace.length_le _ _ hle
  have hget_pq : ∀ i, T.getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i := fun i => by
    simp only [DY.Trace.getEventAt_eq_1, hnon_pq i]
  have hget_comp : ∀ i, T.getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i := fun i => by
    simp only [DY.Trace.getEventAt_eq_1, hnon_comp i]
  have hshe : ∀ s0, sessionHandshakeEvents T s0 = sessionHandshakeEvents tr s0 := fun s0 => by
    unfold sessionHandshakeEvents
    refine filterMap_range_eq_of_suffix_none hlen_le (fun i _ => ?_) (fun i hi _ => ?_)
    · rw [hget_comp i]; cases tr.getEventAt ComposedEvent i with
      | none => rfl | some ev => cases ev; simp only [hget_pq]
    · rw [hget_comp i, DY.Trace.getEventAt_eq_1,
        at?_eq_none_of_le (E := DY.ProtocolEvent.ExecEntryT ComposedEvent) tr hi]
  refine ⟨hshe, ?_, fun j hj => ?_, ?_, ?_, fun q opk => ?_⟩
  · unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt
    rw [hst_k, at?_eq_some_of_getLocalState_some hst_old]; simp only [Option.map_some, hsinfo, hshe]
  · unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt; rw [hst_ne j hj]
    cases (tr.at? j : Option StEntry) with | none => rfl | some _ => simp only [Option.map_some, hshe]
  · unfold bobDoneLrBaseKeysKg
    exact filterMap_range_eq_of_suffix_none hlen_le (fun i _ => by rw [hget_pq i])
      (fun i hi _ => by rw [hget_pq i, DY.Trace.getEventAt_eq_1,
        at?_eq_none_of_le (E := PqEvEntry) tr hi])
  · unfold bobDonePqPksKg
    exact filterMap_range_eq_of_suffix_none hlen_le (fun i _ => by rw [hget_pq i])
      (fun i hi _ => by rw [hget_pq i, DY.Trace.getEventAt_eq_1,
        at?_eq_none_of_le (E := PqEvEntry) tr hi])
  · unfold opkUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
    refine ⟨fun ⟨i, _, h⟩ => ?_, fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_of_lt_of_le hi hlen_le, by rwa [hget_pq i]⟩⟩
    rw [hget_pq i] at h
    by_cases hlt : i < tr.length
    · exact ⟨i, hlt, h⟩
    · rw [DY.Trace.getEventAt_eq_1,
        at?_eq_none_of_le (E := PqEvEntry) tr (Nat.le_of_not_lt hlt)] at h
      cases h

theorem pendingPreKey_old_of_nonPQ_nonMK_kg {tr T : ExecTrace} {j : Nat} {q : Participant}
    {st_q : TRState} (hshe : ∀ s0, sessionHandshakeEvents T s0 = sessionHandshakeEvents tr s0)
    (hst_j : (T.at? j : Option StEntry) = (tr.at? j : Option StEntry))
    (hj_at : (tr.at? j : Option StEntry) = some ⟨⟨q, st_q⟩⟩)
    (hmk_lt : ∀ i, i < j → T.getEventAt TREvent i = tr.getEventAt TREvent i) :
    pendingPreKey T j = pendingPreKey tr j := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt; rw [hst_j, hj_at]; simp only [Option.map_some]
  have hsd : sessionHasDecrypted T (st_q.sessionInfo q) j =
      sessionHasDecrypted tr (st_q.sessionInfo q) j := by
    unfold sessionHasDecrypted; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by rwa [hmk_lt i hi] at h⟩,
      fun ⟨i, hi, h⟩ => ⟨i, hi, by rwa [hmk_lt i hi]⟩⟩
  rw [hsd, hshe]

@[expose] def SkInvKg (interp : ExternInterpretation) (g : Ghost) (tr : ExecTrace)
    (me : Participant) (st : TRState) (rr : RecordRec) : Prop :=
  ∀ c_k ∈ rr.current.receiverChains, ∀ k_m ∈ c_k.messageKeys,
    ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k,
      tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st.sessionInfo me) pk_k
        (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
      !skippedKeyUsedB tr skIdx_k ∧
      !receiverKeyUsedB tr (st.sessionInfo me) seed_k (UInt32.ofBitVec k_m.1) rIdx_k ∧
      gamma interp (realOpaqueSem interp) g seed_k = k_m.2 ∧
      c_k.senderRatchetKey = serializedKey (gamma interp (realOpaqueSem interp) g pk_k) ∧
      (findRecvChain st.toDRState.recv pk_k).isSome = true

@[expose] def RcNodupLtKg (rr : RecordRec) : Prop :=
  (rr.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
  (∀ c_k ∈ rr.current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
  ∀ c_k ∈ rr.current.receiverChains,
    ∀ k_m ∈ c_k.messageKeys, ∃ ck, c_k.chainKey = some ck ∧ k_m.1 < ck.1

/-- Unified `StepInvAtKg` preservation across any single-snapshot non-PQXDH step
(`messageEncrypt`, `messageDecrypt`, `messageDecryptSkipped`). -/
theorem stepInvAtKg_of_single_snapshot_step {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} {ss_pre : List Step} {s_step : Step} {t : CliTurnKg} {evs₁ : List CliEventKg}
    {accepted : List HwBytes} {c : CliCallKg} {out : HwBytes} {files : DirectorySnapshot}
    {stB_pre : PqParty} {peerId' : Option IdentityKey} {x : RecordExtras} {g' : GhostState HwBytes}
    {rr_old rr_new : RecordRec} {st₀ st' : TRState} {stateIdx k : Nat}
    (hwf : KeygenSetupWF ks) (hbo : BobCallAllowedKg ks t c) (hnot_nm : ¬ PreKeyNoMatchKg ks t c)
    (hP_bob : c.party = ks.bob →
      PartyInvFor interp realPEParams ks accepted ks.bob stB_pre (t.dirs ks.bob))
    (hdeq_bob : c.party = ks.bob → DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        { stB_pre with peerId := peerId', session := some (x, g') })))
    (hi : StepInvAtKg interp ks (realOpaqueSem interp) g ss_pre t evs₁ accepted)
    (hparty_ab : c.party = ks.alice ∨ c.party = ks.bob)
    (hrec_old : t.records ks c.party = some (recordBytes rr_old))
    (hrec_new : (t.after ks c 0 out files).records ks c.party = some (recordBytes rr_new))
    (hrec_other : ∀ q, q ≠ c.party → (t.after ks c 0 out files).records ks q = t.records ks q)
    (hids_eq : finalInitIdsKg (evs₁ ++ [.run (runEventOfKg c (some (0, out)))]) = finalInitIdsKg evs₁)
    (habk_eq : rr_new.current.aliceBaseKey = rr_old.current.aliceBaseKey)
    (hle : runTraceN ks ss_pre ≤ runTraceN ks (ss_pre ++ [s_step]))
    (htr_le_k : (runTraceN ks ss_pre).length ≤ k)
    (hnon_pq : ∀ i, ((runTraceN ks (ss_pre ++ [s_step])).at? i : Option PqEvEntry) =
      ((runTraceN ks ss_pre).at? i : Option PqEvEntry))
    (hnon_comp : ∀ i, ((runTraceN ks (ss_pre ++ [s_step])).at? i :
      Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)))
    (hst_ne : ∀ i, i ≠ k → ((runTraceN ks (ss_pre ++ [s_step])).at? i : Option StEntry) =
      ((runTraceN ks ss_pre).at? i : Option StEntry))
    (hst_k : ((runTraceN ks (ss_pre ++ [s_step])).at? k : Option StEntry) = some ⟨⟨c.party, st'⟩⟩)
    (hst_old : ((getLocalState c.party stateIdx : Traceful TRState).run (runTraceN ks ss_pre)).1 = some st₀)
    (hcurr_old : isCurrentSnapshot (runTraceN ks ss_pre) stateIdx = true)
    (hsinfo : st'.sessionInfo c.party = st₀.sessionInfo c.party) (hinit : st'.initiator = st₀.initiator)
    (hrel' : Symbolic.Swarm.CREF.TR.StateRel interp (realOpaqueSem interp) g st' rr_new)
    (hsk_new' : SkInvKg interp g (runTraceN ks (ss_pre ++ [s_step])) c.party st' rr_new)
    (hks' : TRKeyShape interp (realOpaqueSem interp) g st')
    (hnd' : RcNodupLtKg rr_new)
    (hsk_other : ∀ {q : Participant} {st_q : TRState} {pk_q seed_q : Bytes} {n_q : UInt32}
      {rIdx_q srcIdx_q skIdx_q : Nat}, q ≠ c.party →
      (runTraceN ks ss_pre).EventLoggedAt
        (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored
          (st_q.sessionInfo q) pk_q n_q seed_q rIdx_q srcIdx_q) skIdx_q →
      !skippedKeyUsedB (runTraceN ks ss_pre) skIdx_q →
      !receiverKeyUsedB (runTraceN ks ss_pre) (st_q.sessionInfo q) seed_q n_q rIdx_q →
      !skippedKeyUsedB (runTraceN ks (ss_pre ++ [s_step])) skIdx_q ∧
      !receiverKeyUsedB (runTraceN ks (ss_pre ++ [s_step])) (st_q.sessionInfo q) seed_q n_q rIdx_q)
    (hcanon_self :
      RoleSnapshotsKg ks (runTraceN ks (ss_pre ++ [s_step])) →
      ((getLocalState c.party k : Traceful TRState).run (runTraceN ks (ss_pre ++ [s_step]))).1 = some st' →
      isCurrentSnapshot (runTraceN ks (ss_pre ++ [s_step])) k = true →
      RecordCanonOrPendingKg interp ks (realOpaqueSem interp) g (runTraceN ks (ss_pre ++ [s_step]))
        (finalInitIdsKg evs₁) c.party (recordBytes rr_new))
    (hns_new : st'.ns.toNat ≤ (t.after ks c 0 out files).sent.length)
    (hsent_le : t.sent.length ≤ (t.after ks c 0 out files).sent.length)
    (hnew_rk : ∀ c_r ∈ st'.recv,
      (gamma interp (realOpaqueSem interp) g c_r.ratchetKey).length = 32 ∧
      DY.X25519.isLowOrderKey ((gamma interp (realOpaqueSem interp) g c_r.ratchetKey).map BitVec.toNat) =
        false)
    (hnew_nd : (st'.recv.map fun c_r => gamma interp (realOpaqueSem interp) g c_r.ratchetKey).Nodup)
    (hbf' : SkippedInstallByteFreshKg interp (realOpaqueSem interp) g (runTraceN ks (ss_pre ++ [s_step]))) :
    StepInvAtKg interp ks (realOpaqueSem interp) g (ss_pre ++ [s_step])
      (t.after ks c 0 out files) (evs₁ ++ [.run (runEventOfKg c (some (0, out)))]) accepted := by
  set tr₁ := runTraceN ks ss_pre
  set T := runTraceN ks (ss_pre ++ [s_step])
  have hget_k : ((getLocalState c.party k : Traceful TRState).run T).1 = some st' := by
    rw [getLocalState_tr_fst, hst_k]; simp
  have hcurr_k : isCurrentSnapshot T k = true := by
    unfold isCurrentSnapshot getStoredLocalStateAt?
    rw [hst_k]; simp only [Option.map_some, List.all_eq_true, List.mem_range']
    rintro j ⟨m, _, rfl⟩
    rw [hst_ne _ (by omega), at?_eq_none_of_le tr₁ (by omega)]; rfl
  have hroles' : RoleSnapshotsKg ks T := fun q st_q i hat_q => by
    by_cases hik : i = k
    · subst hik; rw [hst_k] at hat_q; cases Option.some.inj hat_q; rw [hinit]
      exact hi.roles c.party st₀ stateIdx (at?_eq_some_of_getLocalState_some hst_old)
    · rw [hst_ne i hik] at hat_q; exact hi.roles q st_q i hat_q
  have hat_lt_of_ne : ∀ {q : Participant} {st_q : TRState} {idx : Nat}, q ≠ c.party →
      (T.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ →
      idx < tr₁.length ∧ (tr₁.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ := by
    intro q st_q idx hne hat_q
    have hne_k : idx ≠ k := fun heq => by
      subst heq; rw [hst_k] at hat_q; cases Option.some.inj hat_q; exact hne rfl
    have hat1 : (tr₁.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ := by rwa [hst_ne idx hne_k] at hat_q
    exact ⟨lt_length_of_at?_some hat1, hat1⟩
  have hcurr_of_ne : ∀ {q : Participant} {st_q : TRState} {idx : Nat}, q ≠ c.party →
      (tr₁.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ →
      isCurrentSnapshot tr₁ idx = true → isCurrentSnapshot T idx = true := by
    intro q st_q idx hne hat1 hcur1
    have hlt1 := lt_length_of_at?_some hat1
    have hatT : (T.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ := by rwa [hst_ne idx (by omega)]
    unfold isCurrentSnapshot getStoredLocalStateAt? at hcur1 ⊢
    rw [hat1] at hcur1; rw [hatT]; simp only [Option.map_some, List.all_eq_true] at hcur1 ⊢
    intro j hj; obtain ⟨m, _, rfl⟩ := List.mem_range'.mp hj
    by_cases hjk : idx + 1 + 1 * m = k
    · rw [hjk, hst_k]; simp [bne_iff_ne.mpr hne.symm]
    · rw [hst_ne _ hjk]
      by_cases hlt_tr : idx + 1 + 1 * m < tr₁.length
      · exact hcur1 _ (List.mem_range'.mpr ⟨m, by omega, rfl⟩)
      · rw [at?_eq_none_of_le tr₁ (Nat.le_of_not_lt hlt_tr)]; rfl
  obtain ⟨hshe, hsbk_k, hsbk_ne, hlr, hpq, hopk⟩ :=
    frame_sessionBaseKeys_and_pq_of_nonPQ_ext_kg hle hnon_pq hnon_comp hst_ne hst_k hst_old hsinfo
  have havail : ∀ st_a ∈ availableStatesKeygen ks T, st_a ∈ availableStatesKeygen ks tr₁ ∨ st_a = st' :=
    mem_availableStatesKeygen_of_cases fun i p st₀ hat => by
      by_cases hik : i = k
      · subst hik; rw [hst_k] at hat; exact Or.inr (congrArg (·.st.state) (Option.some.inj hat).symm)
      · exact Or.inl (by rwa [hst_ne i hik] at hat)
  have hpp_old : ∀ {q : Participant} {st_q : TRState} {idx : Nat}, idx < tr₁.length →
      (tr₁.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ → pendingPreKey T idx = pendingPreKey tr₁ idx :=
    fun hlt1 hat1 => pendingPreKey_old_of_nonPQ_nonMK_kg hshe (hst_ne _ (by omega)) hat1 fun i hi => by
      rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1,
        at?_mono_of_le (E := DY.ProtocolEvent.ExecEntryT TREvent) hle (Nat.lt_trans hi hlt1)]
  refine
    { recInv := fun q b hb => by
        by_cases hqc : q = c.party
        · subst hqc; rw [hrec_new] at hb; cases Option.some.inj hb
          exact ⟨hparty_ab, rr_new, st', k, Or.inl rfl, hget_k, hcurr_k, hrel', hsk_new', hks', hnd'⟩
        · rw [hrec_other q hqc] at hb
          obtain ⟨hq_ab, rec_q, st_q, idx_q, hrec_or, hget_q, hcur_q, hrel_q, hsk_q, hks_q, hnd_q⟩ :=
            hi.recInv q b hb
          have hat_q := at?_eq_some_of_getLocalState_some hget_q
          have hlt_q : idx_q < tr₁.length := lt_length_of_at?_some hat_q
          have hget_qT : ((getLocalState q idx_q : Traceful TRState).run T).1 = some st_q := by
            rw [getLocalState_tr_fst, hst_ne idx_q (by omega), hat_q]; simp
          refine ⟨hq_ab, rec_q, st_q, idx_q, hrec_or, hget_qT, hcurr_of_ne hqc hat_q hcur_q, hrel_q,
            fun c_k hc_k k_m hk_m => ?_, hks_q, hnd_q⟩
          obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog, hsu, hru, hgam, hsrk, hfind⟩ :=
            hsk_q c_k hc_k k_m hk_m
          have hlogT : T.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored
              (st_q.sessionInfo q) pk_k (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k := by
            rw [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
            rwa [at?_mono_of_le hle (lt_length_of_at?_some hlog)]
          obtain ⟨hsuT, hruT⟩ := hsk_other hqc hlog hsu hru
          exact ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlogT, hsuT, hruT, hgam, hsrk, hfind⟩
      recCanon := fun q b hb => by
        rw [hids_eq]
        by_cases hqc : q = c.party
        · subst hqc; rw [hrec_new] at hb; cases Option.some.inj hb
          exact hcanon_self hroles' hget_k hcurr_k
        · rw [hrec_other q hqc] at hb
          rcases hi.recCanon q b hb with ⟨hsteady, hpp_none⟩ | ⟨hqa, halice⟩ | hquar
          · refine Or.inl ⟨hsteady, fun st_q idx_q hget_q hcur_q => ?_⟩
            obtain ⟨hlt1, hat1⟩ := hat_lt_of_ne hqc (at?_eq_some_of_getLocalState_some hget_q)
            rw [hpp_old hlt1 hat1]
            exact hpp_none st_q idx_q (by rw [getLocalState_tr_fst, hat1]; simp)
              (isCurrentSnapshot_of_le hle hlt1 hcur_q)
          · subst hqa
            obtain ⟨sess₀, sc₀, remote₀, items₀, kpk₀, st_a, idx_a, ekIdx, ctIdx, ek, ct,
              hc1, hc2, hc3, hget_a, hcur_a, hinit_a, hpeer_a, hek_sent, hct_sent, hpp_a, hrest⟩ := halice
            have hat_a := at?_eq_some_of_getLocalState_some hget_a
            have hlt_a : idx_a < tr₁.length := lt_length_of_at?_some hat_a
            exact Or.inr (Or.inl ⟨rfl, sess₀, sc₀, remote₀, items₀, kpk₀, st_a, idx_a, ekIdx, ctIdx, ek, ct,
              hc1, hc2, hc3, by rw [getLocalState_tr_fst, hst_ne idx_a (by omega), hat_a]; simp,
              hcurr_of_ne hqc hat_a hcur_a, hinit_a, hpeer_a,
              Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle hek_sent,
              Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle hct_sent,
              (hpp_old hlt_a hat_a).trans hpp_a, hrest⟩)
          · exact Or.inr (Or.inr hquar)
      pkTrack :=
        { lr_baseKeys_iff := fun bk => by rw [hlr]; exact hi.pkTrack.lr_baseKeys_iff bk
          ot_kyber_fresh_of_unused := fun stB hB' kidx hkidx hky => by
            obtain ⟨stB₀, hB₀, hky₀⟩ :=
              (bobDir_of_step_same_keys hwf hbo hnot_nm hP_bob hdeq_bob hB').1 kidx hkidx hky
            rw [hpq]; exact hi.pkTrack.ot_kyber_fresh_of_unused stB₀ hB₀ kidx hkidx hky₀
          bob_opk_unused_of_present := fun stB hB' oidx hoidx hsk => by
            obtain ⟨stB₀, hB₀, hsk₀⟩ :=
              (bobDir_of_step_same_keys hwf hbo hnot_nm hP_bob hdeq_bob hB').2 oidx hoidx hsk
            rw [hopk]; exact hi.pkTrack.bob_opk_unused_of_present stB₀ hB₀ oidx hoidx hsk₀
          alice_opk_unused := fun opk => by rw [hopk]; exact hi.pkTrack.alice_opk_unused opk }
      bobBaseKey := fun rr hrr idx st_b hget_b hcur_b => by
        by_cases hcb : c.party = ks.bob
        · have hrec_new_b : (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr_new) :=
            hcb ▸ hrec_new
          rw [hrec_new_b] at hrr
          have habk_rr : rr.current.aliceBaseKey = rr_old.current.aliceBaseKey :=
            ((congrArg (fun r => r.current.aliceBaseKey)
              (recordBytes_injective (Option.some.inj hrr))).symm).trans habk_eq
          obtain ⟨hidx_k, _⟩ := isCurrentSnapshot_unique_of_role_kg hroles' hget_b (hcb ▸ hget_k)
            hcur_b hcurr_k
          subst hidx_k
          obtain ⟨ek, hek_mem, hek_eq⟩ := hi.bobBaseKey rr_old (hcb ▸ hrec_old) stateIdx st₀
            (hcb ▸ hst_old) hcurr_old
          exact ⟨ek, hsbk_k.symm ▸ hek_mem, habk_rr.symm ▸ hek_eq⟩
        · rw [hrec_other ks.bob (Ne.symm hcb)] at hrr
          obtain ⟨hlt1, hat1⟩ := hat_lt_of_ne (Ne.symm hcb) (at?_eq_some_of_getLocalState_some hget_b)
          obtain ⟨ek, hek_mem, hek_eq⟩ := hi.bobBaseKey rr hrr idx st_b
            (by rw [getLocalState_tr_fst, hat1]; simp) (isCurrentSnapshot_of_le hle hlt1 hcur_b)
          exact ⟨ek, (hsbk_ne idx (by omega)).symm ▸ hek_mem, hek_eq⟩
      nsBound := fun q idx st_q hget_q => by
        have hat_q := at?_eq_some_of_getLocalState_some hget_q
        by_cases hik : idx = k
        · subst hik; rw [hst_k] at hat_q; cases Option.some.inj hat_q; exact hns_new
        · rw [hst_ne idx hik] at hat_q
          exact Nat.le_trans (hi.nsBound q idx st_q (by rw [getLocalState_tr_fst, hat_q]; simp)) hsent_le
      chist :=
        ⟨fun st_a hmem c_r hc_r => (havail st_a hmem).elim
            (fun h => hi.chist.1 st_a h c_r hc_r) (fun h => by subst h; exact (hnew_rk c_r hc_r).1),
          fun st_a hmem c_r hc_r => (havail st_a hmem).elim
            (fun h => hi.chist.2.1 st_a h c_r hc_r) (fun h => by subst h; exact (hnew_rk c_r hc_r).2),
          hbf', fun st_a hmem => (havail st_a hmem).elim (hi.chist.2.2.2 st_a) (fun h => h ▸ hnew_nd)⟩
      roles := hroles' }

end Symbolic.Proofs.Keygen.SlotCommon
