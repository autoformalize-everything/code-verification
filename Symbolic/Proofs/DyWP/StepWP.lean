/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.DyWP.FsBootEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.DyWP.TraceWP -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves

/-!
# Shared CLI Slot & `StepInvAtKg` Transition Combinators (`DyWP.StepWP`)

Compact continuation-style transition lemmas shared across `RefinementKeygen`, `SlotInit`,
`SlotSend`, `SlotRecvW`, `SlotRecvProm`, and `SlotRecvNo`:
1. `caller_ctx_of_pqDirInvFor` / `pqDirInvFor_update_party` / `pqDirInvFor_after_reject_odeq`:
   single-call caller extraction, directory update, and reject closure.
2. `reachablePqxdhSessionFor_of_send` / `reachablePqxdhSessionFor_of_recv`:
   `ReachablePqxdhSessionFor` lifts across `SessionState.messageEncrypt` and `tryDecryptFromRecord`.
3. `markKyberUsed_removeOpk_partyInvFor`: unified Bob `markKyberUsed` + `removeOpk` transition
   (shared by `RefinementKeygen` and `SlotRecvNo`).
4. `recInv_extract_stateRel` / `not_isCurrentSnapshot_of_step_stateLoad_true`:
   trace-level `StepInvAtKg` record-coupling and snapshot-linearity bridges.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.StepWP

open scoped DY.Libsignal.Composed
open CryptoGames.LibsignalSession (GhostState IdentityKey Params SessionState SignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams PreKeyMessageFields RecordExtras djbKey encodeRecordUnderExtras pqxdhSpqrSession
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address Cmd DirReadEquiv Inputs OutcomeDirReadEquiv PqKyberKey PqParty baseKeysFile bundleDir
  fileCapBytes filesOf isPublicPath markKyberUsed realPEParams removeOpk sessionFile
)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (Ghost OpaqueSymbolSemantics Step)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot ValidCliAddress addrOfPair peerOfPair)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliTurnKg FilesBoundedKg InputsForKg KeygenSetup KeygenSetupWF
  keygenIkSec keygenLrKyberNonce keygenLrKyberSeed scrubDir
)
open DY.Libsignal.Rust (RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (TRState)
open LibsignalBinary.UntrustedSpecs.Cli (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair addrOfParty encodeDirFor
  pqInputsFor pqxdhSessionParamsFor serializedAddressesFor
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  coinsOfParty coinsOfParty_bob encodeDirForAddrs expectedKyberKey indexed_keys_nodup
  partyPublicMatches_of_agree_public validCliAddress_of_peerOfPair
)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor PqBobInvFor PqDirInvFor pqDirInvFor_after_reject
)

/-! ## 1. Caller Context, Reject Closure, & `PqDirInvFor` Update -/

theorem caller_ctx_of_pqDirInvFor {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {t : CliTurnKg} {accepted : List HwBytes}
    (hdir : PqDirInvFor interp realPEParams ks t accepted)
    {c : CliCallKg} (hbnd : FilesBoundedKg (t.dirs c.party))
    (hbo : BobCallAllowedKg ks t c) (hparty : c.party = ks.alice ∨ c.party = ks.bob) :
    ∃ st : PqParty,
      PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party) ∧
      addrOfParty ks.aliceAddr ks.bobAddr st.party = addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party ∧
      addrOfParty ks.aliceAddr ks.bobAddr st.party.other = peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party ∧
      ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) ∧
      PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st ∧
      (∃ k_lr seen_lr, st.kyberLastResort = [(1#32, k_lr, seen_lr)]) ∧
      DirReadEquiv (t.dirs c.party)
        (filesOf (encodeDirForAddrs realPEParams
          (addrOfParty ks.aliceAddr ks.bobAddr st.party)
          (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
  have hP_ex : ∃ st, PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party) := by
    rcases hparty with hca | hcb
    · rw [hca]; exact hdir.1
    · have hboF : t.bobOff = false := by cases h : t.bobOff <;> [rfl; exact absurd hcb (hbo h)]
      obtain ⟨stB, hB⟩ := hdir.2.1
      rw [hboF] at hB; exact ⟨stB, hcb ▸ by simpa [PqBobInvFor] using hB⟩
  obtain ⟨st, hP⟩ := hP_ex
  obtain ⟨hmy_eq, hpr_eq⟩ := Symbolic.Proofs.DyWP.FsBootEnv.addrOfParty_eq_addrOfPair hP.party_eq
  have hklr_ex : ∃ k_lr seen_lr, st.kyberLastResort = [(1#32, k_lr, seen_lr)] := by
    have hklr := hP.kyberLastResort_inv
    rcases coinsOfParty ks c.party with ⟨_, _⟩
    obtain ⟨seen, hklr_eq, _⟩ := hklr; exact ⟨_, seen, hklr_eq⟩
  exact ⟨st, hP, hmy_eq, hpr_eq, hpr_eq ▸ validCliAddress_of_peerOfPair hwf c.party,
    Symbolic.Proofs.DyWP.FsBootEnv.wfPqFor_of_partyInvFor_cap hwf hP hbnd, hklr_ex,
    by rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv⟩

theorem partyInvFor_alice_accepted_mono {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted accepted' : List HwBytes}
    {stA : PqParty} {d : DirectorySnapshot}
    (hA : PartyInvFor interp P ks accepted ks.alice stA d) :
    PartyInvFor interp P ks accepted' ks.alice stA d :=
  { hA with
    kyberLastResort_inv := by
      obtain ⟨seen, h1, h2, _⟩ := hA.kyberLastResort_inv
      exact ⟨seen, h1, h2, fun h => absurd h hwf.1⟩ }

theorem pqDirInvFor_update_party {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {t : CliTurnKg} {accepted accepted' : List HwBytes} {c : CliCallKg}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot} {st' : PqParty}
    (hdir : PqDirInvFor interp P ks t accepted)
    (hbo : BobCallAllowedKg ks t c) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hbo_eq : (t.after ks c code out files).bobOff = t.bobOff)
    (hP' : PartyInvFor interp P ks accepted' c.party st' (scrubDir files))
    (haccA : c.party = ks.alice → accepted' = accepted) :
    PqDirInvFor interp P ks (t.after ks c code out files) accepted' := by
  rcases hparty with hca | hcb
  · have hacc_eq := haccA hca; subst hacc_eq
    refine ⟨⟨st', by simpa [CliTurnKg.after, hca] using hP'⟩, ?_, fun q hqa hqb => by
        simpa [CliTurnKg.after, hca, hqa] using hdir.2.2 q hqa hqb⟩
    rw [hbo_eq]; simpa [CliTurnKg.after, hca, hwf.1.symm] using hdir.2.1
  · have hboF : t.bobOff = false := by cases h : t.bobOff <;> [rfl; exact absurd hcb (hbo h)]
    obtain ⟨stA, hA⟩ := hdir.1
    refine ⟨⟨stA, by simpa [CliTurnKg.after, hcb, hwf.1] using partyInvFor_alice_accepted_mono hwf hA⟩,
      ⟨st', by unfold PqBobInvFor; rw [hbo_eq, hboF]; simpa [CliTurnKg.after, hcb] using hP'⟩,
      fun q hqa hqb => by simpa [CliTurnKg.after, hcb, hqb] using hdir.2.2 q hqa hqb⟩

theorem pqDirInvFor_after_reject_odeq {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {t : CliTurnKg} {accepted : List HwBytes} {c : CliCallKg} {i : Inputs}
    {st : PqParty} {cmd : Cmd} {refExtra : List (String × HwBytes)}
    {coins stdin out : HwBytes} {c₁ code : Nat} {files : DirectorySnapshot}
    {k_lr : PqKyberKey} {seen_lr : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hdir : PqDirInvFor interp realPEParams ks t accepted)
    (hbo : BobCallAllowedKg ks t c) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hpeer : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k_lr, seen_lr)])
    (hdeq_d : DirReadEquiv (t.dirs c.party)
      (filesOf (encodeDirForAddrs realPEParams
        (addrOfParty ks.aliceAddr ks.bobAddr st.party)
        (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)))
    (hin : InputsForKg c (t.dirs c.party) i)
    (hreg_re : Symbolic.Swarm.CREF.Cli.RegularFileList refExtra)
    (hhead_re : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hreg_cb : Symbolic.Swarm.CREF.Cli.RegularFileList c.bundle)
    (hhead_cb : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hc₁ : c₁ ≠ 0)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd refExtra coins stdin).files)
      (filesOf i.files)
      (.exited c₁ [] (filesOf (pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd refExtra coins stdin).files))
      (.exited code out files)) :
    ∃ accepted', PqDirInvFor interp realPEParams ks (t.after ks c code out files) accepted' := by
  obtain ⟨hcode, hdeq_r, hpub_r⟩ := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_reject
    realPEParams ks.aliceAddr ks.bobAddr hpeer hklr hdeq_d hin hreg_re hhead_re hreg_cb hhead_cb hodeq
  exact ⟨accepted, pqDirInvFor_after_reject hwf (hcode ▸ hc₁) hparty hdir hbo hdeq_r hpub_r⟩

/-! ## 2. `ReachablePqxdhSessionFor` Lifts Across `send` and `recv` -/

private theorem encodeRecordUnderExtras_eq_of_session_eq {x : RecordExtras}
    {g₀ g_s : GhostState HwBytes} (hs : g₀.session = g_s.session) :
    encodeRecordUnderExtras (fun _ => x) g₀ = encodeRecordUnderExtras (fun _ => x) g_s := by
  rw [Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession,
      Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession]
  apply congrArg (fun sess => CryptoVerification.E2E.Record.encodeRecord ⟨some sess⟩)
  simp [Symbolic.Swarm.CREF.Cli.pqSession, hs]

private theorem specDomain_session_of_wf {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g_s : GhostState HwBytes}
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (hsess : st.session = some (x, g_s)) :
    (∃ g₀, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₀ ∧
      g₀.party = g_s.party ∧ g₀.session = g_s.session ∧
      (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31) ∧
    g_s.party = st.party := by
  obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen31⟩ := hwf_st.1 x g_s hsess
  exact ⟨⟨g₀, hR₀, hp₀, hs₀, by rw [encodeRecordUnderExtras_eq_of_session_eq hs₀]; exact hlen31⟩, hgp⟩

theorem reachablePqxdhSessionFor_of_send {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g_s : GhostState HwBytes} {pt coins : HwBytes}
    {inner : SignalMessage} {s' : CryptoGames.LibsignalSession.SessionState HwBytes}
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (hsess : st.session = some (x, g_s))
    (hsp : SessionState.messageEncrypt realPEParams.C protoSignalCodec
      (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g_s.party)
      pt coins g_s.session = (.ok inner, s')) :
    (∃ g₁, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₁ ∧
      g₁.party = g_s.party ∧ g₁.session = s') ∧ g_s.party = st.party := by
  obtain ⟨⟨g₀, hR₀, hp₀, hs₀, hlen31_g0⟩, hgp⟩ := specDomain_session_of_wf hwf_st hsess
  have hsp₀ : SessionState.messageEncrypt realPEParams.C protoSignalCodec
      (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g₀.party)
      pt coins g₀.session = (.ok inner, s') := by rwa [hp₀, hs₀]
  refine ⟨⟨((pqxdhSessionParamsFor realPEParams aA aB).send g₀ pt coins).1,
    .send pt coins hR₀ hlen31_g0, ?_, ?_⟩, hgp⟩
  · unfold Params.send; simp only [pqxdhSessionParamsFor] at hsp₀ ⊢; rw [hsp₀]; exact hp₀
  · unfold Params.send; simp only [pqxdhSessionParamsFor] at hsp₀ ⊢; rw [hsp₀]

theorem reachablePqxdhSessionFor_of_recv {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g_s : GhostState HwBytes} {body pt : HwBytes} {rc : BitVec 256}
    {msg : SignalMessage} {s' : CryptoGames.LibsignalSession.SessionState HwBytes}
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (hsess : st.session = some (x, g_s))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok msg)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g_s.party)
      msg .whisper rc g_s.session = (.ok pt, s')) :
    (∃ g₁, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₁ ∧
      g₁.party = g_s.party ∧ g₁.session = s') ∧ g_s.party = st.party := by
  obtain ⟨⟨g₀, hR₀, hp₀, hs₀, hlen31_g0⟩, hgp⟩ := specDomain_session_of_wf hwf_st hsess
  have hdec₀ : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g₀.party)
      msg .whisper rc g₀.session = (.ok pt, s') := by rwa [hp₀, hs₀]
  obtain ⟨g₁, _, hr, hp1, hs1⟩ : ∃ g₁ r,
      (pqxdhSessionParamsFor realPEParams aA aB).receive g₀ body rc = some (g₁, r) ∧
      g₁.party = g₀.party ∧ g₁.session = s' := by
    unfold Params.receive; simp only [pqxdhSessionParamsFor] at hdec₀ ⊢
    simp only [htry, hdec₀]; exact ⟨_, _, rfl, rfl, rfl⟩
  exact ⟨⟨g₁, .recv hR₀ hlen31_g0 hr, hp1.trans hp₀, hs1⟩, hgp⟩

theorem sessionFile_ne_baseKeysFile {a : Address} (hv : ValidCliAddress a) (i : BitVec 32) :
    sessionFile a ≠ baseKeysFile i := fun heq => by
  have hcon := congrArg Arm64.normalizePath heq
  rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hv,
    Symbolic.Proofs.DyWP.FsBootEnv.norm_baseKeysFile] at hcon; simp at hcon

theorem pqxdhPartyInSpecDomainFor_update_session {aA aB : Address} (hv : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes} {s' : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hsess : st.session = some (x, g))
    (hreach : (∃ g₁, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₁ ∧
        g₁.party = g.party ∧ g₁.session = s') ∧ g.party = st.party) :
    PqxdhPartyInSpecDomainFor realPEParams aA aB
      { st with session := some (x, { g with session := s' }) } := by
  let st' : PqParty := { st with session := some (x, { g with session := s' }) }
  obtain ⟨⟨g₁, hR₁, hp₁, hs₁⟩, hgp⟩ := hreach
  have hmy_v : ValidCliAddress (addrOfParty aA aB st'.party) := by
    cases st.party <;> [exact hv.1; exact hv.2.1]
  have hpr_v : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hv.2.1; exact hv.1]
  have hcap' :=
    LibsignalBinary.UntrustedSpecs.SignalSession.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      realPEParams (addrOfParty aA aB st'.party) (addrOfParty aA aB st'.party.other)
      (Symbolic.Proofs.DyWP.FsBootEnv.textBytes_validCliAddress_le_fileCap hmy_v)
      (serializedAddressesFor CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (serializedAddressesFor CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st'
      (fun _ _ hs₁' => by
        rcases Prod.mk.inj (Option.some.inj hs₁') with ⟨rfl, rfl⟩
        exact ⟨g₁, Symbolic.Proofs.DyWP.FsBootEnv.reachablePqxdhSessionWithAddrs_of_for hR₁, hs₁⟩)
  have hfiles' : ∀ f ∈ encodeDirFor realPEParams aA aB st',
      f.2.length < 2 ^ 31 ∧ ((∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes) := fun f hf => by
    have hnbk := hcap' f hf; refine ⟨?_, hnbk⟩
    by_cases hbk : ∀ i, f.1 ≠ baseKeysFile i
    · have := hnbk hbk; unfold fileCapBytes at this; omega
    · refine (hwf.2.1 f ?_).1
      unfold encodeDirFor at hf ⊢
      simp only [st', hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hf ⊢
      rcases hf with h | h | h | h | h | h | h | h | h <;>
        try exact False.elim (hbk fun i => by rw [h]; exact sessionFile_ne_baseKeysFile hpr_v i)
      all_goals simp [h]
  refine ⟨fun _ _ hs₁' => ?_, hfiles', hwf.2.2⟩
  rcases Prod.mk.inj (Option.some.inj hs₁') with ⟨rfl, rfl⟩
  exact ⟨⟨g₁, hR₁, hp₁, hs₁⟩, hgp, (hfiles' (sessionFile (addrOfParty aA aB st.party.other),
    encodeRecordUnderExtras (fun _ => x) { g with session := s' })
    (by unfold encodeDirFor; simp [st'])).1⟩

theorem recordCanon_triple_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩ ∧
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩ ∧
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g) (Symbolic.Swarm.CREF.Cli.pqSession x g) := by
  obtain ⟨⟨_, hseeds, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩, _, hlen31⟩ :=
    Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess
  let sx := Symbolic.Swarm.CREF.Cli.pqSession x g
  have hpk_kyb : ∀ k ∈ sx.pendingKyberPreKey, k.ciphertext.length = 1569 := fun k hk => by
    simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey] at hk
    split at hk <;> [exact hkyb k hk; cases hk]
  have hscope := Symbolic.Swarm.CREF.Cli.recordScopeP_of_encodeRecordX_length x g (by omega)
  have hin : Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP ⟨some sx⟩ := fun _ hs => by
    cases Option.some.inj hs
    exact ⟨hseeds,
      by dsimp [sx, Symbolic.Swarm.CREF.Cli.pqSession]
         unfold CryptoGames.LibsignalSession.maxReceiverChains at hrcLe; omega,
      fun k hk => by have := hpk_kyb k hk; omega⟩
  have hdeser : Symbolic.Swarm.CREF.TR.Pure.slots_DeserializeScopeP_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q ⟨some sx⟩ :=
    ⟨⟨hin, hscope, fun _ hs => by
        cases Option.some.inj hs
        exact ⟨hrep.1, hrep.2,
          by dsimp [CryptoGames.LibsignalSessionApi.Session.Wf, sx, Symbolic.Swarm.CREF.Cli.pqSession]
             cases g.session.pendingPreKey <;> rfl,
          by simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey]; omega⟩⟩,
     sx, rfl,
     ⟨hrcLe, fun _ hp => by
        simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_pendingPreKey] at hp
        split at hp <;> [exact Option.some.inj hp ▸ hts; cases hp],
      hpk_kyb, Or.inr (by simpa only [sx, Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey] using habk)⟩⟩
  exact ⟨hscope, hin, Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g, hdeser,
    Symbolic.Swarm.CREF.Cli.pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩

theorem encodeRecordX_eq_recordBytesPending_of_wfPqFor {W : PEParams} {aA aB : Address}
    {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    encodeRecordUnderExtras (fun _ => x) g =
      recordBytes (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
        (Symbolic.Swarm.CREF.Cli.pqSession x g)) := by
  have hlen31 := (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess).2.2
  have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g
  rw [henc, Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _
    (by rw [← henc]; omega)]

/-! ## 3. Unified Bob `markKyberUsed` + `removeOpk` Invariant Preservation -/

theorem mem_of_lookup_eq_some {α : Type} {l : List (BitVec 32 × α)} {id : BitVec 32}
    {v : α} (h : List.lookup id l = some v) : (id, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    cases hbeq : (id == hd.1) <;> rw [hbeq] at h
    · exact List.mem_cons_of_mem _ (ih h)
    · cases Option.some.inj h; exact eq_of_beq hbeq ▸ List.mem_cons_self

private def clearKeyOpt {α : Type} (l : List (BitVec 32 × Option α)) :
    Option (BitVec 32) → List (BitVec 32 × Option α)
  | none => l
  | some j => l.map fun (i, k) => if i = j then (i, none) else (i, k)

private theorem clearKeyOpt_props {α : Type} {l : List (BitVec 32 × Option α)}
    {n base : Nat} {val : Nat → α} (target : Option (BitVec 32))
    (hlen : l.length = n) (hn : n ≤ 100) (hbase : base ≤ 2)
    (hent : ∀ k < n, l[k]? = some (BitVec.ofNat 32 (k + base), some (val k)) ∨
      l[k]? = some (BitVec.ofNat 32 (k + base), none)) :
    let l' := clearKeyOpt l target
    l'.length = n ∧
    (∀ k < n, l'[k]? = some (BitVec.ofNat 32 (k + base), some (val k)) ∨
      l'[k]? = some (BitVec.ofNat 32 (k + base), none)) ∧
    l'.map Prod.fst = l.map Prod.fst ∧
    (l'.map Prod.fst).Nodup ∧
    (∀ k < n, (∃ v, l'[k]? = some (BitVec.ofNat 32 (k + base), some v)) →
      (∃ v₀, l[k]? = some (BitVec.ofNat 32 (k + base), some v₀)) ∧
        target ≠ some (BitVec.ofNat 32 (k + base))) := by
  have hlen' : (clearKeyOpt l target).length = n := by cases target <;> simp [clearKeyOpt, hlen]
  have hent' : ∀ k < n,
      (clearKeyOpt l target)[k]? = some (BitVec.ofNat 32 (k + base), some (val k)) ∨
      (clearKeyOpt l target)[k]? = some (BitVec.ofNat 32 (k + base), none) := fun k hk => by
    cases target with
    | none => exact hent k hk
    | some j =>
      simp only [clearKeyOpt, List.getElem?_map]
      rcases hent k hk with h | h <;> (rw [h]; simp only [Option.map_some]; split_ifs <;> simp)
  have hfst : (clearKeyOpt l target).map Prod.fst = l.map Prod.fst := by
    cases target with
    | none => rfl
    | some j =>
      simp only [clearKeyOpt, List.map_map]
      exact List.map_congr_left fun ⟨_, _⟩ _ => by simp only [Function.comp_def]; split_ifs <;> rfl
  refine ⟨hlen', hent', hfst,
    indexed_keys_nodup hlen' (by omega) fun k hk => (hent' k hk).elim (⟨_, ·⟩) (⟨_, ·⟩),
    fun k hk ⟨v, hget⟩ => ?_⟩
  cases target with
  | none => exact ⟨⟨v, hget⟩, by simp⟩
  | some j =>
    simp only [clearKeyOpt, List.getElem?_map] at hget
    rcases hent k hk with hs | hn'
    · rw [hs, Option.map_some] at hget; dsimp only at hget
      split_ifs at hget with heq
      · cases (Prod.mk.inj (Option.some.inj hget)).2
      · exact ⟨⟨_, hs⟩, fun h => heq (Option.some.inj h).symm⟩
    · rw [hn', Option.map_some] at hget; dsimp only at hget
      split_ifs at hget <;> cases (Prod.mk.inj (Option.some.inj hget)).2

theorem markKyberUsed_removeOpk_partyInvFor {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {stB st1 : PqParty} {m : PreKeyMessageFields}
    {x' : RecordExtras} {g' : GhostState HwBytes} {d : DirectorySnapshot}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB d)
    (hspk : m.spkId = 1#32) (htrust : stB.trusts ⟨⟨m.idPub⟩⟩ = true)
    (hmk : markKyberUsed stB m = some st1)
    (hreach' : ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr stB.me x' g')
    (hg'_party : g'.party = stB.party) :
    let st' : PqParty := { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') }
    let accepted' : List HwBytes := if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted
    st'.party = stB.party ∧
    (∃ seen', st'.kyberLastResort = [(1#32, expectedKyberKey (keygenIkSec ks.coinsB)
      (keygenLrKyberSeed ks.coinsB) (keygenLrKyberNonce ks.coinsB), seen')]) ∧
    ((st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup) ∧
    (∀ f ∈ encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stB,
      ∃ g ∈ encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st',
        Arm64.normalizePath f.1 = Arm64.normalizePath g.1) ∧
    (∀ kidx < ks.nB,
      (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId) ∧
    (∀ oidx < ks.nB,
      (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧
        m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1))) ∧
    (∀ d₀ : DirectorySnapshot,
      DirReadEquiv d₀
        (filesOf (encodeDirForAddrs realPEParams
          (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st')) →
      (∀ path, isPublicPath path = true → d₀ path = d path) →
      PartyInvFor interp realPEParams ks accepted' ks.bob st' d₀) := by
  intro st' accepted'
  have hcoinsB := coinsOfParty_bob hwf.1
  have hpeer_eq : some (⟨⟨m.idPub⟩⟩ : IdentityKey) = stB.peerId := by
    rw [hB.peerId_eq, Symbolic.Proofs.DyWP.FsBootEnv.peerId_eq_of_trusts hB.peerId_eq htrust]
  obtain ⟨seen₀, hklr₀, hspk₀, hacc₀⟩ := by
    have h1 := hB.kyberLastResort_inv; rw [hcoinsB] at h1; exact h1
  have hkot_len₀ : stB.kyberOneTime.length = ks.nB := by have h1 := hB.kyberOneTime_len; rwa [hcoinsB] at h1
  have hkot_ent₀ := by have h1 := hB.kyberOneTime_entries; rw [hcoinsB] at h1; exact h1
  have hne1 : ∀ k < ks.nB, BitVec.ofNat 32 (k + 2) ≠ 1#32 := fun k hk h => by
    have hnat := congrArg BitVec.toNat h; have := hwf.2.2.2.1; simp [BitVec.toNat_ofNat] at hnat; omega
  have hst1_cases :
      (m.kpkId ≠ 1#32 ∧ st1 = { stB with kyberOneTime := clearKeyOpt stB.kyberOneTime (some m.kpkId) }) ∨
      (m.kpkId = 1#32 ∧
        st1 = { stB with kyberLastResort := [(1#32, expectedKyberKey (keygenIkSec ks.coinsB)
          (keygenLrKyberSeed ks.coinsB) (keygenLrKyberNonce ks.coinsB), seen₀ ++ [(1#32, m.baseKey)])] }) := by
    unfold markKyberUsed at hmk
    rcases hlk : List.lookup m.kpkId stB.kyberOneTime with _ | (_ | ky) <;> simp only [hlk] at hmk
    case some.some =>
      obtain ⟨kidx, hkidx_len, hkidx_eq⟩ := List.getElem_of_mem (mem_of_lookup_eq_some hlk)
      have hget : stB.kyberOneTime[kidx]? = some (m.kpkId, some ky) := by
        rw [List.getElem?_eq_getElem hkidx_len, hkidx_eq]
      have hk_id : m.kpkId = BitVec.ofNat 32 (kidx + 2) := by
        rcases hkot_ent₀ kidx (hkot_len₀ ▸ hkidx_len) with hs | hn <;> rw [hget] at *
        · exact (Prod.mk.inj (Option.some.inj hs)).1
        · cases (Prod.mk.inj (Option.some.inj hn)).2
      exact Or.inl ⟨hk_id ▸ hne1 kidx (hkot_len₀ ▸ hkidx_len), (Option.some.inj hmk).symm⟩
    all_goals
      rw [hklr₀] at hmk; simp only [List.lookup] at hmk
      cases h1 : m.kpkId == 1#32
      · simp [h1] at hmk
      · have hk1 : m.kpkId = 1#32 := eq_of_beq h1
        simp only [h1, hspk] at hmk; split_ifs at hmk
        exact Or.inr ⟨hk1, by rw [← Option.some.inj hmk]; simp [hk1]⟩
  have hrem : removeOpk st1 m = { st1 with oneTime := clearKeyOpt st1.oneTime m.opkId } := by
    unfold removeOpk; cases m.opkId <;> rfl
  let kTarget : Option (BitVec 32) := if m.kpkId = 1#32 then none else some m.kpkId
  let seen' := if m.kpkId = 1#32 then seen₀ ++ [(1#32, m.baseKey)] else seen₀
  have hst'_eq : st' = { stB with
      peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g'),
      oneTime := clearKeyOpt stB.oneTime m.opkId,
      kyberOneTime := clearKeyOpt stB.kyberOneTime kTarget,
      kyberLastResort := [(1#32, expectedKyberKey (keygenIkSec ks.coinsB)
        (keygenLrKyberSeed ks.coinsB) (keygenLrKyberNonce ks.coinsB), seen')] } := by
    dsimp only [st']; rw [hrem]
    rcases hst1_cases with ⟨hne, rfl⟩ | ⟨heq, rfl⟩ <;> simp [kTarget, seen', clearKeyOpt, *]
  obtain ⟨hot_len', hot_ent', hot_fst, hot_nd', hot_pres⟩ :=
    clearKeyOpt_props (base := 1) m.opkId (by have h1 := hB.oneTime_len; rwa [hcoinsB] at h1)
      hwf.2.2.2.1 (by omega) (by have h1 := hB.oneTime_entries; rw [hcoinsB] at h1; exact h1)
  obtain ⟨hkot_len', hkot_ent', hkot_fst, hkot_nd', hkot_pres₀⟩ :=
    clearKeyOpt_props (base := 2) kTarget hkot_len₀ hwf.2.2.2.1 (by omega) hkot_ent₀
  have hkot_pres : ∀ kidx < ks.nB,
      (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId := fun kidx hkidx h => by
    obtain ⟨h0, hne⟩ := hkot_pres₀ kidx hkidx (by rwa [hst'_eq] at h)
    refine ⟨h0, fun heq => ?_⟩
    by_cases h1 : m.kpkId = 1#32
    · exact hne1 kidx hkidx (heq.trans h1)
    · exact hne (by simp [kTarget, h1, heq])
  have hnd' : (st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup := by
    rw [hst'_eq]
    exact ⟨by rw [hB.signed_eq]; simp, hot_nd', hkot_nd', by simp⟩
  have hpaths := Symbolic.Proofs.DyWP.FsBootEnv.same_paths_of_session_update realPEParams
    ks.aliceAddr ks.bobAddr stB st' (by rw [hst'_eq]) (by rw [hst'_eq]; exact hpeer_eq)
    (Or.inr (by rw [hst'_eq]; rfl)) (by rw [hst'_eq]) (by rw [hst'_eq]; exact hot_fst)
    (by rw [hst'_eq]; exact hkot_fst) (by rw [hst'_eq, hklr₀]; rfl)
  refine ⟨by rw [hst'_eq], ⟨seen', by rw [hst'_eq]⟩, hnd', hpaths, hkot_pres,
    fun k hk h => hot_pres k hk (by rwa [hst'_eq] at h), fun d₀ hdeq_d0 hpub_d0 => ?_⟩
  rw [hst'_eq] at hdeq_d0 ⊢
  refine
    { party_eq := hB.party_eq, me_eq := hB.me_eq, peerId_eq := hpeer_eq.trans hB.peerId_eq,
      signed_eq := hB.signed_eq,
      oneTime_len := by rw [hcoinsB]; exact hot_len',
      oneTime_entries := by rw [hcoinsB]; exact hot_ent',
      kyberOneTime_len := by rw [hcoinsB]; exact hkot_len',
      kyberOneTime_entries := by rw [hcoinsB]; exact hkot_ent',
      kyberLastResort_inv := by
        rw [hcoinsB]; refine ⟨seen', rfl, ?_, fun _ bk => ?_⟩
        · intro q hq; dsimp only [seen'] at hq; split_ifs at hq
          · exact (List.mem_append.mp hq).elim (hspk₀ q) (fun h2 => by rw [List.mem_singleton.mp h2])
          · exact hspk₀ q hq
        · dsimp only [accepted', seen']; split_ifs
          · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, true_and]
            exact ⟨fun h => h.elim (fun hm => let ⟨v, hv⟩ := (hacc₀ rfl bk).mp hm; ⟨v, hv.1, .inl hv.2⟩)
                (fun he => ⟨m.baseKey, he, .inr rfl⟩),
              fun ⟨v, he, hv⟩ => hv.elim (fun h => .inl ((hacc₀ rfl _).mpr ⟨v, he, h⟩))
                (fun h => .inr (he ▸ h ▸ rfl))⟩
          · exact hacc₀ rfl bk
      session_reach := fun _ _ hs0 => by
        rcases Prod.mk.inj (Option.some.inj hs0) with ⟨rfl, rfl⟩
        exact ⟨⟨g', hreach', rfl, rfl⟩, hg'_party⟩
      dir_read_equiv := hdeq_d0
      public_matches := by
        have hpm := hB.public_matches; rw [hcoinsB] at hpm ⊢
        exact (partyPublicMatches_of_agree_public hpub_d0).mpr hpm }

/-! ## 4. Trace-Level `StepInvAtKg` Record & Snapshot Helpers -/

theorem recInv_extract_stateRel {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {st₀ : TRState} {rr : RecordRec}
    {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes}
    (hrr_or : recordBytes rr = recordBytes (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old) ∨
      ∃ rr₁, recordBytes rr₁ = recordBytes (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old) ∧
        rr = { rr₁ with previous := [] })
    (hrel_rr : Symbolic.Swarm.CREF.TR.StateRel interp S g st₀ rr) :
    Symbolic.Swarm.CREF.TR.StateRel interp S g st₀
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_old) ∧
    rr.current.receiverChains =
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_old).current.receiverChains := by
  have hcur_norm : Symbolic.Swarm.CREF.TR.normPendingS rr.current =
      Symbolic.Swarm.CREF.TR.normPendingS (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old).current := by
    rcases hrr_or with h | ⟨_, h, rfl⟩ <;>
      exact congrArg RecordRec.current (Symbolic.Swarm.CREF.TR.recordBytes_injective h)
  have hrel_pend : Symbolic.Swarm.CREF.TR.StateRel interp S g st₀
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old) := by
    refine ⟨rfl, ?_⟩
    have heq_er : Symbolic.Swarm.CREF.TR.eraseSkipped (Symbolic.Swarm.CREF.TR.eraseUnmodelled rr.current) =
        Symbolic.Swarm.CREF.TR.eraseSkipped (Symbolic.Swarm.CREF.TR.eraseUnmodelled
          (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old).current) := by
      have hcur' := congrArg (fun x => Symbolic.Swarm.CREF.TR.eraseSkipped
        (Symbolic.Swarm.CREF.TR.eraseUnmodelled x)) hcur_norm
      simpa [Symbolic.Swarm.CREF.TR.normPendingS, Symbolic.Swarm.CREF.TR.eraseUnmodelled] using hcur'
    rw [← heq_er]; exact hrel_rr.2
  refine ⟨(Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.stateRel_sessionToRecordRecPending_iff
      interp S g st₀ s_old).mp hrel_pend, ?_⟩
  simpa [Symbolic.Swarm.CREF.TR.normPendingS, Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending,
    Swarm.Phase0WholeFunctionBridge.sessionToRecordRec,
    Swarm.Phase0WholeFunctionBridge.sessionToSessionRec] using
    congrArg DY.Libsignal.Rust.SessionRec.receiverChains hcur_norm

private theorem isSome_run_bind_pure_eq {α : Type} (m : DY.Traceful α) (tr : ExecTrace) :
    ((do let _ ← m; pure () : DY.Traceful Unit).run tr).1.isSome = (m.run tr).1.isSome := by
  change ((m >>= fun _ => Pure.pure ()).run tr).1.isSome = _
  rw [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.run_bind_fst]
  cases h : (m.run tr).1 <;> simp [DY.Traceful.run_pure]

theorem not_isCurrentSnapshot_of_step_stateLoad_true {s : Step} {p : Participant} {k : Nat}
    {tr₀ tr₁ : ExecTrace} (hload : s.stateLoad? = some (p, k, true))
    (hok : s.ok tr₀ = true) (hle : s.next tr₀ ≤ tr₁) :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr₁ k = false := by
  have hmv : ∃ mv, Symbolic.Proofs.DyWP.TraceWP.stepToMove? s = some mv ∧
      mv.stateLoad? = some (p, k, true) ∧ (mv.act.run tr₀).1.isSome = true := by
    cases s <;> simp only [Step.stateLoad?] at hload <;> try cases hload
    all_goals
      refine ⟨_, rfl, by simp [DY.Libsignal.Composed.Refinement.Move.stateLoad?], ?_⟩
      unfold DY.Libsignal.Composed.Refinement.Move.act; rw [isSome_run_bind_pure_eq]
      exact (Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok _ _ tr₀).symm.trans hok
  obtain ⟨mv, hsm, hm_load, hm_ok⟩ := hmv
  exact Symbolic.Swarm.CREF.not_isCurrentSnapshot_of_stateLoad_true_ok hm_load hm_ok
    (Symbolic.Proofs.DyWP.TraceWP.step_next_eq_move_next hsm tr₀ ▸ hle)

end Symbolic.Proofs.DyWP.StepWP
