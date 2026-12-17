/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.BootBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.TR.Leaks
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# Shared Environment, Setup Layout, Break/Invert, and Leak Slot for `ExplainsKeygen` (`S03a`)

Provides the common foundation shared across all directory-opaque `keygen` refinement slots
for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair`:
1. Address-parametric directory invariants (`PartyInvFor`, `PqBobInvFor`, `PqDirInvFor`) and
   post-boot functional contract `PostBootCliCorrectFor`.
2. Full `setupTraceN` layout (`setupTraceN_full_layout`) and `gamma` / step-algebra lemmas.
3. Shared trace/record coupling invariants (`StepInvAtKg`, `StepInvKg`, `AppendsOnlyEnv`).
4. Complete `breakDH`/`breakKEM`/`invertDH`/`invertKEM` and `LeaksFromKeygen` transitions.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotEnv

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Arm64.Process (initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey SenderChain SessionState SignalMessage
)
open CryptoGames.LibsignalSessionApi (PendingKyberPreKey PendingPreKey Session)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E
  (PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives
   encodeRecordUnderExtras initiateTapeLen pqxdhSpqrSession wirePrekey wireWhisper)
open CryptoVerification.SignalSession (
  Address DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv PqParty
  PqSessionMatches baseKeysFile cliProcessInputs fileCapBytes filesOf
  isPublicPath maxPlaintextBytes oneTimeKyberPreKeyFile oneTimePreKeyFile realPEParams sessionFile
  stdinCapBytes
)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace TraceEntryHas Traceful)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics PreKeyFields Step StepClass StepsWF VisByteLayout VisEntry
  allFuns clamp concretizeAll concretizeDhPk concretizeKemPk concretizeLit concretizeRandom
  ecKey exposures gamma gamma' kemFuns kyberKey lastSent litFuns litOf newIndices parsePreKey
  pendingPreKey pqExposureAt pubBytes randTerm runSteps sessionBaseKeys
  sessionHandshakeEvents sessionHasDecrypted stepIn stepView trExposureAt vec32
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch ValidCliAddress addrOfPair emptyDir peerOfPair
  preKeyOfBody? sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobCallAllowedKg BundlePreKeyIdsKg CliCallKg CliEventKg CliTurnKg EnvMatchesKeygen ExplainsKeygen
   ExternContractsHoldKeygen FilesBoundedKg GhostAndSemMatchKeygenSetup GhostWFKeygen InputsForKg
   InvertsGuardedKeygen IsLeakKg KeygenBoot KeygenSetup KeygenSetupWF LeaksFromKeygen
   MatchesEventsAtKeygen MatchesEventsKeygen ModelRunWFN PartyPreKeyInDir ReadCollisionKeygen
   RealPrimsMatchKg RunMatchesKeygen RunRejectedKg StepsStateFaithfulN activeBobBaseKeyKg
   allKeygenKemSeeds availableStatesKeygen bobDoneBaseKeysKg bobDoneLrBaseKeysKg bobDonePqPksKg
   genPrekeyPairs invertEntryKg keygenIkSec keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce
   keygenOtKyberSeed keygenRegId keygenSpkSec nextBobBaseKeyKg nextBundleIdsKg partyKemSeeds
   realCliHooksKg realKemDecap realKemPk realOpaqueSem runEventOfKg runTraceN samePath scrubDir
   sentBodyKg setupActN setupRandomsAtN setupTraceN storedStatesN)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState brokenDHB brokenKEMB encodeEC encodeKEM opkUsedB)
open DY.Libsignal.Rust (ChainRec KeyInRecord RecordRec SessionRec recordBytes)
open DY.Libsignal.TripleRatchet (
  TREvent TRState anyEventOnTrace guardTrace isCurrentSnapshot isSkippedChainCurrent
  receiverKeyUsedB skippedKeyUsedB
)
open DY.PersistentLocalState (getLocalState)
open DY.PQKem (kemPk)
open DY.Signature (sign vk)
open DY.Trace (
  EventLoggedAt_eq_1 append_eq_1 getEventAt_eq_1 getMessageSentAt_eq_1 length_eq_1 length_eq_2
)
open LibsignalBinary.UntrustedSpecs.Cli
  (NoMatchSessionFilePureFor OutcomeMatchesModelExceptPathFor PqxdhPartyInSpecDomainFor ValidAddressPair
   addrOfParty encodeDirFor pqInitInputsFor pqInitModelFor pqRecvInputsFor pqRecvPrekeyModelFor
   pqRecvWhisperModelFor pqSendInputsFor pqSendModelFor pqxdhExpectedOutcomeFor pqxdhSessionParamsFor)
open Symbolic.Proofs.DyWP.CompStepWP (
  preserves_breakDH preserves_breakKEM preserves_compromiseIK preserves_compromiseOPK
  preserves_compromisePQSPK preserves_compromiseSPK preserves_genOneTimePrekey
  preserves_genPQPrekey preserves_genSignedPrekey preserves_invertDH preserves_invertKEM
  preserves_logEvent_tr preserves_registerIdentity preserves_sendMessage
)
open Symbolic.Proofs.Keygen.BootBridge (
  KeygenRunMatchesModel keygenBoot_establishes_pqDirInv_session_none keygenBoot_publicMatches
  toByteVec_toList_of_len
)
open Symbolic.Proofs.Keygen.MultiKeySetup (setupRandomsN_length setupTraceN_reachable)
open Symbolic.Proofs.Keygen.PqPartyInvN
  (coinsOfParty coinsOfParty_bob dirReadEquiv_symm dirReadEquiv_trans encodeDirForAddrs
   encodeDirForAddrs_norm_nodup encodeDirForAddrs_norm_nodup_and_heads expectedKyberKey
   indexed_keys_nodup isPublicPath_false_of_head_ne n_le_100_of_coinsOfParty
   normalizePath_sessionFile_of_valid not_isBaseKeysPath_of_head_ne partyPublicMatches_of_agree_public
   partyTagOf regularFileList_encodeDirForAddrs validCliAddress_of_peerOfPair)
open Symbolic.Swarm.CREF (COooAll SpqrOooBounded)
open Symbolic.Swarm.CREF.Cli (
  encodeRecordX_ne_nil filesOf_eq_none_of_forall_ne filesOf_eq_optFold
  filesOf_eq_some_of_mem_nodup head_norm_dir_nat_suf normalizePath_dir_nat_suf
)
open Symbolic.Swarm.COMPOSED.CompTrace (PQEvE PQStE Preserves TREvE)
open Symbolic.Swarm.CREF.TR (
  AppendsOnlyExposure EvE NetE RndE Runs StE StateRel TRKeyShape
  at?_append_eq at?_append_eq_of_proj at?_append_of_lt at?_append_self
  eraseSkipped eraseUnmodelled exposeKey_next_eq exposeSkipped_next_eq exposeSpqr_next_eq
  getLocalState_fst getLocalState_fst_of_appendsOnlyExposure
  isCurrentSnapshot_of_appendsOnlyExposure keyInRecord_of_recordBytes_eq
  runs_registerIdentity_a runs_registerIdentity_b serializedKey sessionOf setupTr1 setupTr2
  setupTr2_length visOf_exposeKey_ckr visOf_exposeKey_cks visOf_exposeKey_dhs
  visOf_exposeKey_rk visOf_exposeSkipped visOf_exposeSpqr
)
open Symbolic.Swarm.CREF.TR.Pure (
  slots_NonEmptyV1Q slots_RecordCanonical_Q slots_RecordInScopeP slots_RecordScopeP
)

abbrev TrStE :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)

private abbrev TrEvE := DY.ProtocolEvent.ExecEntryT TREvent
private abbrev PqEvE := DY.ProtocolEvent.ExecEntryT PQXDHEvent

/-! ## 1. Address-Parametric `PartyInvFor` / `PqDirInvFor` and `PostBootCliCorrectFor` -/

/-- Address-parametric per-party directory invariant for `keygen`-bootstrapped runs. -/
abbrev PartyInvFor := Symbolic.Proofs.Keygen.PqPartyInvN.PartyInvFor

/-- Address-parametric responder directory invariant accounting for `bobOff` quarantine. -/
@[expose] def PqBobInvFor (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (accepted : List HwBytes) (bobOff : Bool) (stB : PqParty) (d : DirectorySnapshot) : Prop :=
  if bobOff then
    ∃ d₀, PartyInvFor interp P ks accepted ks.bob stB d₀ ∧
      ∀ q, samePath q (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = false →
        d q = d₀ q
  else
    PartyInvFor interp P ks accepted ks.bob stB d

/-- Address-parametric two-party CLI directory invariant for `keygen`-bootstrapped turns. -/
@[expose] def PqDirInvFor (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (t : CliTurnKg) (accepted : List HwBytes) : Prop :=
  (∃ stA, PartyInvFor interp P ks accepted ks.alice stA (t.dirs ks.alice)) ∧
  (∃ stB, PqBobInvFor interp P ks accepted t.bobOff stB (t.dirs ks.bob)) ∧
  (∀ p, p ≠ ks.alice → p ≠ ks.bob → t.dirs p = emptyDir)

theorem partyInvFor_keys_nodup {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d) :
    (st.signed.map Prod.fst).Nodup ∧ (st.oneTime.map Prod.fst).Nodup ∧
      (st.kyberOneTime.map Prod.fst).Nodup ∧ (st.kyberLastResort.map Prod.fst).Nodup := by
  have hn := n_le_100_of_coinsOfParty hwf p
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hn
  have hsig := h.signed_eq; rw [hc] at hsig
  have hotl := h.oneTime_len; rw [hc] at hotl
  have hote := h.oneTime_entries; rw [hc] at hote
  have hkotl := h.kyberOneTime_len; rw [hc] at hkotl
  have hkote := h.kyberOneTime_entries; rw [hc] at hkote
  have hklr := h.kyberLastResort_inv; rw [hc] at hklr
  obtain ⟨seen, hklr_eq, _⟩ := hklr
  refine ⟨by rw [hsig]; simp, ?_, ?_, by rw [hklr_eq]; simp⟩
  · exact indexed_keys_nodup (base := 1) hotl (by omega) fun k hk =>
      (hote k hk).elim (fun h1 => ⟨_, h1⟩) (fun h1 => ⟨_, h1⟩)
  · exact indexed_keys_nodup (base := 2) hkotl (by omega) fun k hk =>
      (hkote k hk).elim (fun h1 => ⟨_, h1⟩) (fun h1 => ⟨_, h1⟩)

private theorem encodeDirForAddrs_head_ne_sessions {W : PEParams} {myAddr : Address}
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) {st : PqParty}
    (hsig : (st.signed.map Prod.fst).Nodup) (hot : (st.oneTime.map Prod.fst).Nodup)
    (hkot : (st.kyberOneTime.map Prod.fst).Nodup) (hklr : (st.kyberLastResort.map Prod.fst).Nodup)
    (hsess : st.session = none) {f : String × HwBytes}
    (hf : f ∈ encodeDirForAddrs W myAddr peerAddr st) :
    (Arm64.normalizePath f.1).head? ≠ some "sessions" := by
  obtain ⟨t, ht, hhd⟩ :=
    (encodeDirForAddrs_norm_nodup_and_heads W myAddr hpeer st hsig hot hkot hklr).2
      (Arm64.normalizePath f.1) (List.mem_map.mpr ⟨f, hf, rfl⟩)
  rw [hsess] at ht
  intro heq
  rw [heq] at hhd
  have hts : t = "sessions" := (Option.some.inj hhd).symm
  subst hts
  exact absurd ht (by decide)

theorem dir_sessionPathOfPair_of_partyInvFor {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d) :
    d (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) =
      st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p) hpeer st
    hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs P (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p) hpeer st
  have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p)).head? =
      some "sessions" := by
    unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  rw [h.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hsh (by decide))
    (not_isBaseKeysPath_of_head_ne hsh (by decide))]
  cases hsess : st.session with
  | some xg =>
    exact filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirForAddrs sessionPathOfPair; simp [hsess]) rfl
  | none =>
    exact filesOf_eq_none_of_forall_ne hreg fun f hf heq =>
      encodeDirForAddrs_head_ne_sessions hpeer hsig hot hkot hklr hsess hf (by rw [← heq, hsh])

theorem records_of_partyInvFor {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg}
    {p : Participant} {st : PqParty} (h : PartyInvFor interp P ks accepted p st (t.dirs p)) :
    t.records ks p = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  unfold CliTurnKg.records
  rw [dir_sessionPathOfPair_of_partyInvFor hwf h]
  cases st.session with
  | none => rfl
  | some xg => simp [encodeRecordX_ne_nil xg.1 xg.2]

theorem wfPqFor_of_partyInvFor {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d)
    (hbnd : FilesBoundedKg d)
    (hcap : ∀ f ∈ encodeDirForAddrs P (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st,
      (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes) :
    PqxdhPartyInSpecDomainFor P ks.aliceAddr ks.bobAddr st := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let peerAddr := peerOfPair ks.alice ks.aliceAddr ks.bobAddr p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P myAddr hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs P myAddr hpeer st
  have hmem_or_empty_bk : ∀ f ∈ encodeDirFor P ks.aliceAddr ks.bobAddr st,
      f ∈ encodeDirForAddrs P myAddr peerAddr st ∨ ∃ i, f = (baseKeysFile i, []) := by
    intro f hf
    have hmy : addrOfParty ks.aliceAddr ks.bobAddr st.party = myAddr := by
      by_cases hpa : p = ks.alice <;> simp [myAddr, addrOfPair, addrOfParty, h.party_eq, partyTagOf, hpa]
    have hpr : addrOfParty ks.aliceAddr ks.bobAddr st.party.other = peerAddr := by
      by_cases hpa : p = ks.alice <;>
        simp [peerAddr, peerOfPair, addrOfParty, h.party_eq, partyTagOf, Party.other, hpa]
    unfold encodeDirFor at hf; dsimp only at hf; rw [hmy, hpr] at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatten, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | h1 | h1 | h1 | ⟨⟨a, b⟩, hab, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩ |
        ⟨_, ⟨⟨i, k, seen⟩, hmem_klr, rfl⟩, hfl⟩
    · exact Or.inl <| by unfold encodeDirForAddrs; simp [Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
    · exact Or.inl <| by unfold encodeDirForAddrs; simp
    · exact Or.inl <| by unfold encodeDirForAddrs; simp
    · cases hp : st.peerId <;> simp [hp] at h1; exact Or.inl <| by unfold encodeDirForAddrs; simp [hp, h1]
    · cases hs : st.session <;> simp [hs] at h1; exact Or.inl <| by unfold encodeDirForAddrs; simp [hs, h1]
    · exact Or.inl <| by unfold encodeDirForAddrs; simp [h1]
    · exact Or.inl <| by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨(a, b), hab, rfl⟩))
    · exact Or.inl <| by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact .inl (.inr ⟨(a, b), hab, rfl⟩)
    · rcases List.mem_cons.mp hfl with rfl | hfl'
      · exact Or.inl <| by
          unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_flatten, List.mem_map]
          exact Or.inr ⟨_, ⟨(i, k, seen), hmem_klr, rfl⟩, List.mem_cons_self ..⟩
      · rw [List.mem_singleton] at hfl'; subst hfl'
        cases hse : seen with
        | nil => exact Or.inr ⟨i, by simp [CryptoVerification.SignalSession.baseKeysBytes]⟩
        | cons hd tl =>
          exact Or.inl <| by
            unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_flatten, List.mem_map]
            exact Or.inr ⟨_, ⟨(i, k, hd :: tl), hse ▸ hmem_klr, rfl⟩, by simp⟩
  refine ⟨fun x g hsess => ?_, fun f hf => ?_, hsig, hot, hkot, hklr⟩
  · obtain ⟨hreach, hpty⟩ := h.session_reach x g hsess
    have hdir_eq := dir_sessionPathOfPair_of_partyInvFor hwf h
    rw [hsess, Option.map_some] at hdir_eq
    exact ⟨hreach, hpty, hbnd _ _ hdir_eq⟩
  · rcases hmem_or_empty_bk f hf with hf | ⟨i, rfl⟩
    · refine ⟨?_, hcap f hf⟩
      by_cases hbk : ∀ i, f.1 ≠ baseKeysFile i
      · have hle := hcap f hf hbk; unfold fileCapBytes at hle; omega
      · push Not at hbk; obtain ⟨i, hfi⟩ := hbk
        have hbi := h.dir_read_equiv.2 i
        rw [show filesOf (encodeDirForAddrs P myAddr peerAddr st) (baseKeysFile i) = some f.2 by
          rw [← hfi]; exact filesOf_eq_some_of_mem_nodup hreg hnd hf rfl] at hbi
        cases hd : d (baseKeysFile i) with
        | none => rw [hd] at hbi; rw [(by simpa using hbi.symm : f.2 = [])]; decide
        | some bs => rw [hd] at hbi; exact (by simpa using hbi : bs = f.2) ▸ hbnd _ _ hd
    · exact ⟨by dsimp only; decide, fun hnbk => False.elim (hnbk i rfl)⟩

private theorem partyInvFor_clear_same {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d) :
    PartyInvFor interp P ks accepted p { st with session := none }
      (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) then none else d path) := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let sp := sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let peerAddr := peerOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let st₀ : PqParty := { st with session := none }
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf h
  have hreg := regularFileList_encodeDirForAddrs P myAddr hpeer st
  have hreg₀ := regularFileList_encodeDirForAddrs P myAddr hpeer st₀
  have hsh : (Arm64.normalizePath sp).head? = some "sessions" := by
    unfold sp sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have hfold_ne : ∀ path, samePath path sp = false →
      filesOf (encodeDirForAddrs P myAddr peerAddr st) path =
        filesOf (encodeDirForAddrs P myAddr peerAddr st₀) path := fun path hsp => by
    rcases hsess : st.session with _ | ⟨x, g⟩
    · cases st; cases hsess; rfl
    · rw [filesOf_eq_optFold hreg, filesOf_eq_optFold hreg₀]; dsimp only [st₀, peerAddr]; unfold encodeDirForAddrs; dsimp only
      have hne : (Arm64.normalizePath path == Arm64.normalizePath (sessionFile (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p))) = false := hsp
      simp only [hsess, List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hne, Bool.false_eq_true, ↓reduceIte]
  show PartyInvFor interp P ks accepted p st₀ (fun path => if samePath path sp then none else d path)
  refine ⟨h.party_eq, h.me_eq, h.peerId_eq, h.signed_eq, h.oneTime_len, h.oneTime_entries,
    h.kyberOneTime_len, h.kyberOneTime_entries, h.kyberLastResort_inv, (fun _ _ hs => by cases hs), ⟨?_, ?_⟩, ?_⟩
  · intro path hpub hnbk
    cases hsp : samePath path sp with
    | true =>
      simp only [hsp, ↓reduceIte]
      exact (filesOf_eq_none_of_forall_ne hreg₀ fun f hf heq =>
        encodeDirForAddrs_head_ne_sessions (st := st₀) hpeer hsig hot hkot hklr rfl hf
          (by rw [← heq, beq_iff_eq.mp hsp, hsh])).symm
    | false =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      exact (h.dir_read_equiv.1 path hpub hnbk).trans (hfold_ne path hsp)
  · intro i
    have hsp : samePath (baseKeysFile i) sp = false :=
      beq_false_of_ne fun heq => by
        have hbh := head_norm_dir_nat_suf "last-resort-kyber-pre-keys" ".base-keys" i.toNat
          (by decide) (by decide) (by decide) (by decide)
        change (Arm64.normalizePath (baseKeysFile i)).head? = _ at hbh
        rw [heq, hsh] at hbh; exact absurd (Option.some.inj hbh) (by decide)
    simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [h.dir_read_equiv.2 i, hfold_ne (baseKeysFile i) hsp]
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hpm := h.public_matches; rw [hc] at hpm
    refine (partyPublicMatches_of_agree_public fun path hpub => ?_).mpr hpm
    have hph : (Arm64.normalizePath path).head? = some "public" := by
      unfold isPublicPath at hpub
      cases hn : Arm64.normalizePath path with
      | nil => rw [hn] at hpub; cases hpub
      | cons hd tl => rw [hn] at hpub; split at hpub <;> simp_all
    have hsp : samePath path sp = false :=
      beq_false_of_ne fun heq => by rw [heq, hsh] at hph; exact absurd (Option.some.inj hph) (by decide)
    simp [sp, hsp]

theorem pqDirInvFor_clear {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {t : CliTurnKg} (p : Participant) (hinv : PqDirInvFor interp P ks t accepted) :
    PqDirInvFor interp P ks (t.clearSession ks p) accepted := by
  obtain ⟨⟨stA, hA⟩, ⟨stB, hB⟩, hother⟩ := hinv
  by_cases hpA : p = ks.alice
  · subst hpA
    exact ⟨⟨_, by simpa [CliTurnKg.clearSession] using partyInvFor_clear_same hwf hA⟩,
      ⟨stB, by simpa [CliTurnKg.clearSession, hwf.1, hwf.1.symm] using hB⟩,
      fun q hqa hqb => by simp [CliTurnKg.clearSession, hqa, hother q hqa hqb]⟩
  · by_cases hpB : p = ks.bob
    · subst hpB
      refine ⟨⟨stA, by simpa [CliTurnKg.clearSession, hwf.1] using hA⟩,
        ⟨{ stB with session := none }, ?_⟩,
        fun q hqa hqb => by simp [CliTurnKg.clearSession, hqb, hother q hqa hqb]⟩
      unfold PqBobInvFor at hB ⊢; simp only [CliTurnKg.clearSession, ↓reduceIte]
      cases hbo : t.bobOff
      · rw [hbo] at hB; exact partyInvFor_clear_same hwf hB
      · rw [hbo] at hB; rcases hB with ⟨d₀, hB₀, hag⟩
        have hd_eq :
            (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
              then none else t.dirs ks.bob path) =
            (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
              then none else d₀ path) := by
          funext path
          cases hsp : samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) <;>
            simp [hag path, hsp]
        rw [hd_eq]; exact partyInvFor_clear_same hwf hB₀
    · refine ⟨⟨stA, by simpa [CliTurnKg.clearSession, Ne.symm hpA] using hA⟩,
        ⟨stB, by simpa [CliTurnKg.clearSession, hpB, Ne.symm hpB] using hB⟩, fun q hqa hqb => ?_⟩
      by_cases hqp : q = p
      · subst hqp; funext path; simp [CliTurnKg.clearSession, hother q hqa hqb, emptyDir]
      · simp [CliTurnKg.clearSession, hqp, hother q hqa hqb]

/-- Bootstrapping via `KeygenBoot` establishes both `PqDirInvFor` (with `accepted = []`) and empty
initial session records for every participant. -/
theorem pqDirInvFor_of_boot {Rel : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel Rel) (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks) :
    PqDirInvFor interp realPEParams ks (CliTurnKg.init kb.initDirs) [] ∧
    ∀ p, (CliTurnKg.init kb.initDirs).records ks p = none := by
  obtain ⟨⟨stA, hA, hsA⟩, ⟨stB, hB, hsB⟩, hother⟩ :=
    keygenBoot_establishes_pqDirInv_session_none hmod interp hcontracts hmatch ks hwf kb
  refine ⟨⟨⟨stA, hA⟩, ⟨stB, by simpa [PqBobInvFor, CliTurnKg.init] using hB⟩, hother⟩, fun p => ?_⟩
  by_cases hpa : p = ks.alice
  · subst hpa; simpa [hsA] using records_of_partyInvFor hwf hA
  · by_cases hpb : p = ks.bob
    · subst hpb; simpa [hsB] using records_of_partyInvFor hwf hB
    · unfold CliTurnKg.records; rw [hother p hpa hpb]; rfl

private theorem partyInvFor_of_dir_equiv {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant} {st : PqParty}
    {d d' : DirectorySnapshot} (hP : PartyInvFor interp P ks accepted p st d)
    (hde : DirReadEquiv d' d) (hp : ∀ path, isPublicPath path = true → d' path = d path) :
    PartyInvFor interp P ks accepted p st d' :=
  ⟨hP.party_eq, hP.me_eq, hP.peerId_eq, hP.signed_eq, hP.oneTime_len, hP.oneTime_entries,
   hP.kyberOneTime_len, hP.kyberOneTime_entries, hP.kyberLastResort_inv, hP.session_reach,
   dirReadEquiv_trans hde hP.dir_read_equiv, by
     rcases hc : coinsOfParty ks p with ⟨_, _⟩
     have hpm := hP.public_matches; rw [hc] at hpm
     exact (partyPublicMatches_of_agree_public hp).mpr hpm⟩

theorem pqDirInvFor_after_reject {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {t : CliTurnKg} {c : CliCallKg} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hcode : code ≠ 0) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hinv : PqDirInvFor interp P ks t accepted)
    (hbo : BobCallAllowedKg ks t c)
    (hdeq : DirReadEquiv (scrubDir files) (t.dirs c.party))
    (hpub : ∀ path, isPublicPath path = true → scrubDir files path = t.dirs c.party path) :
    PqDirInvFor interp P ks (t.after ks c code out files) accepted := by
  obtain ⟨⟨stA, hA⟩, ⟨stB, hB⟩, hother⟩ := hinv
  have hbo_eq : (t.after ks c code out files).bobOff = t.bobOff := by simp [CliTurnKg.after, hcode]
  by_cases hpA : c.party = ks.alice
  · exact ⟨⟨stA, by simpa [CliTurnKg.after, hpA] using partyInvFor_of_dir_equiv hA (hpA ▸ hdeq) (hpA ▸ hpub)⟩,
      ⟨stB, by rw [hbo_eq]; simpa [CliTurnKg.after, hpA, hwf.1.symm] using hB⟩,
      fun q hqa hqb => by simp [CliTurnKg.after, hpA, hqa, hother q hqa hqb]⟩
  · have hpB : c.party = ks.bob := hparty.resolve_left hpA
    have hboF : t.bobOff = false := by
      cases h : t.bobOff with | false => rfl | true => exact absurd hpB (hbo h)
    exact ⟨⟨stA, by simpa [CliTurnKg.after, hpB, hwf.1] using hA⟩,
      ⟨stB, by
        rw [hbo_eq, hboF]; unfold PqBobInvFor
        simp only [Bool.false_eq_true, ↓reduceIte, CliTurnKg.after, hpB]
        exact partyInvFor_of_dir_equiv (by simpa [PqBobInvFor, hboF] using hB) (hpB ▸ hdeq) (hpB ▸ hpub)⟩,
      fun q hqa hqb => by simp [CliTurnKg.after, hpB, hqb, hother q hqa hqb]⟩

/-- Address-parametric matching-session pre-key `recv` model on parsed `PreKeyFields`. -/
@[expose] def pqRecvMatchingFieldsModelFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (x : RecordExtras) (g : GhostState HwBytes) (q : PreKeyFields) (rc : BitVec 256) :
    Option (Option (PqParty × HwBytes)) :=
  let idA : IdentityKey := ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
  if !st.trusts idA then some none
  else if g.session.remoteIdentity ≠ some idA then some none
  else
    match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) q.inner .preKey rc g.session with
    | (.ok pt, s) =>
      some (some ({ st with peerId := some idA, session := some (x, { g with session := s }) }, pt))
    | (.error .panic, _) => none
    | (.error _, _) => some none

/-- Reusable post-boot input-matching wrapper for `PostBootCliCorrectFor` (`rfl`-transparent). -/
abbrev CliMatchAt (R : Inputs → Option Outcome → Prop) (ref i : Inputs)
    (code : Nat) (out : HwBytes) (files : DirectorySnapshot) (P : Prop) : Prop :=
  InputsFsValid i → i.argv = ref.argv → i.stdin = ref.stdin →
  FsReadEquiv (initFsState (cliProcessInputs ref)) (initFsState (cliProcessInputs i)) →
  R i (some (.exited code out files)) → P

/-- Reusable post-boot `OutcomeDirReadEquiv` obligation for `PostBootCliCorrectFor`. -/
abbrev CliPostAt (R : Inputs → Option Outcome → Prop) (ref i : Inputs)
    (code : Nat) (out : HwBytes) (files : DirectorySnapshot) (exp : Outcome) : Prop :=
  CliMatchAt R ref i code out files
    (OutcomeDirReadEquiv (filesOf ref.files) (filesOf i.files) exp (.exited code out files))

/-- Reusable post-boot reject-outcome obligation for `PostBootCliCorrectFor`. -/
abbrev CliPostRej (R : Inputs → Option Outcome → Prop) (ref i : Inputs)
    (code : Nat) (out : HwBytes) (files : DirectorySnapshot) (c : Nat) : Prop :=
  CliPostAt R ref i code out files (.exited c [] (filesOf ref.files))

/-- Reusable post-boot model-outcome obligation for `PostBootCliCorrectFor`. -/
abbrev CliPostMod (R : Inputs → Option Outcome → Prop) (aA aB : Address) (ref i : Inputs)
    (code : Nat) (out : HwBytes) (files : DirectorySnapshot)
    (m : Option (Option (PqParty × HwBytes))) : Prop :=
  CliPostAt R ref i code out files (pqxdhExpectedOutcomeFor realPEParams aA aB ref m)

/-- Post-boot CLI functional-correctness contract for `R` over arbitrary `ValidAddressPair aA aB`
and `FsReadEquiv`. -/
structure PostBootCliCorrectFor (R : Inputs → Option Outcome → Prop) : Prop where
  init : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (X : UnreachedPqxdhPrimitives) (st : PqParty) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → st.session = none →
    CliPostMod R aA aB (pqInitInputsFor realPEParams aA aB st b t) i code out files
      (pqInitModelFor X realPEParams st b t)
  send : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (m : HwBytes) (coins : List.Vector (BitVec 8) 64)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → m.length < 2 ^ 32 →
    let ref := pqSendInputsFor realPEParams aA aB st m coins
    CliPostAt R ref i code out files
      (if m.length > stdinCapBytes then .exited 2 [] (filesOf ref.files)
       else if m.length > maxPlaintextBytes then .exited 1 [] (filesOf ref.files)
       else pqxdhExpectedOutcomeFor realPEParams aA aB ref
         (pqSendModelFor realPEParams aA aB st m coins.toList))
  recvWhisper : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (body : HwBytes) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → body.length < 2 ^ 32 →
    let ref := pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc
    CliPostAt R ref i code out files
      (if (wireWhisper :: body).length > stdinCapBytes then .exited 2 [] (filesOf ref.files)
       else pqxdhExpectedOutcomeFor realPEParams aA aB ref
         (pqRecvWhisperModelFor realPEParams aA aB st body rc))
  recvOther : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (c : HwBytes) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → c.length < 2 ^ 32 →
    c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
    let ref := pqRecvInputsFor realPEParams aA aB st c rc
    CliPostAt R ref i code out files
      (if c.length > stdinCapBytes then .exited 2 [] (filesOf ref.files)
       else .exited 1 [] (filesOf ref.files))
  recvOverStdinCap : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (body : HwBytes) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → (wirePrekey :: body).length < 2 ^ 32 →
    (wirePrekey :: body).length > stdinCapBytes →
    CliPostRej R (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc) i code out files 2
  recvPrekeyReject : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (body : HwBytes) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes → parsePreKey body = none →
    CliPostRej R (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc) i code out files 1
  recvPrekeyUntyped : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    parsePreKey body = some q → preKeyOfBody? body = none →
    (∀ x g, st.session = some (x, g) → ¬ PqFieldsMatch x g q) →
    CliPostRej R (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc) i code out files 1
  recvPrekeyMatching : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
      (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → st.session = some (x, g) →
    body.length < 2 ^ 32 → (wirePrekey :: body).length ≤ stdinCapBytes →
    parsePreKey body = some q → PqFieldsMatch x g q →
    CliPostMod R aA aB (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc) i code out files
      (pqRecvMatchingFieldsModelFor realPEParams aA aB st x g q rc)
  recvPrekeyParsed : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (X : UnreachedPqxdhPrimitives) (st : PqParty) (body : HwBytes)
      (m : PreKeyMessageFields) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 →
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
    CliPostMod R aA aB (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc) i code out files
      (pqRecvPrekeyModelFor X realPEParams aA aB st m rc)
  recvPrekeyParsedNoMatch : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
      (body : HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → st.session = some (x, g) →
    body.length < 2 ^ 32 → (wirePrekey :: body).length ≤ stdinCapBytes →
    preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
    let ref := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    CliMatchAt R ref i code out files
      (∃ o₁,
        OutcomeMatchesModelExceptPathFor realPEParams aA aB ref
          (sessionFile (addrOfParty aA aB st.party.other))
          (pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc) o₁ ∧
        NoMatchSessionFilePureFor X realPEParams aA aB st x g m rc o₁ ∧
        OutcomeDirReadEquiv (filesOf ref.files) (filesOf i.files) o₁ (.exited code out files))

/-! ## 2. Universal `setupTraceN` Layout (`0 ≤ nA, nB ≤ 100`) and `gamma` Helpers -/

theorem step_le_next (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

theorem runSteps_append : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | s :: xs, ys, tr => runSteps_append xs ys (s.next tr)

theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr => Trace.le_trans _ _ _ (step_le_next s tr) (runSteps_le ss (s.next tr))

theorem at?_some_of_le {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace} (hle : t ≤ T)
    {j : Nat} {x : E} (h : (t.at? j : Option E) = some x) : (T.at? j : Option E) = some x := by
  have h' := Trace.at?_le (EntryT := E) t T j hle
  rwa [h] at h'

theorem lt_length_of_at?_some {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    {j : Nat} {x : E} (h : (tr.at? j : Option E) = some x) : j < tr.length := by
  by_cases hlt : j < tr.length
  · exact hlt
  · simp [Trace.at?, hlt] at h

theorem stepIn_preCond_of (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) (h : c.PreCond x tr) :
    reachability.PreCond (stepIn c x) tr :=
  (inst.pf_pre x tr).mp h

theorem stepIn_next (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

theorem stepIn_ok (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem at?_append_of_some {E₁ E₂ : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    {tr : ExecTrace} {i : Nat} {x : E₁} (e : E₂)
    (h : (tr.at? i : Option E₁) = some x) :
    ((tr.append e).at? i : Option E₁) = some x :=
  (at?_append_of_lt tr e (lt_length_of_at?_some h)).trans h

private theorem le_append_trans {E : Type} [ExecTraceTypes.Has E] {t₁ t₂ : ExecTrace}
    (e : E) (h : t₁ ≤ t₂) : t₁ ≤ t₂.append e :=
  Trace.le_trans _ _ _ h (Trace.append_le t₂ e)

local macro "at?_app" : tactic =>
  `(tactic| repeat first
    | (apply at?_append_eq; simp [setupTr1, length_eq_1, append_eq_1, length_eq_2])
    | apply at?_append_of_some)

local macro "le_app" : tactic =>
  `(tactic| repeat first | exact Trace.append_le _ _ | apply le_append_trans)

private theorem setupTr1_entries (a : Participant) :
    (setupTr1 a).at? 0 = some (RndE 32) ∧
    (setupTr1 a).at? 1 = some (EvE (.IdentityRegistered a (dhPk (randTerm 0 32)) (vk (randTerm 0 32)) true)) ∧
    (setupTr1 a).at? 2 = some (NetE (dhPk (randTerm 0 32))) ∧
    (setupTr1 a).at? 4 = some (StE a { kind := .identity, sk := randTerm 0 32 }) := by
  unfold setupTr1; exact ⟨by at?_app, by at?_app, by at?_app, by at?_app⟩

private theorem setupTr2_entries (a b : Participant) :
    setupTr1 a ≤ setupTr2 a b ∧
    (setupTr2 a b).at? 5 = some (RndE 32) ∧
    (setupTr2 a b).at? 6 = some (EvE (.IdentityRegistered b (dhPk (randTerm 5 32)) (vk (randTerm 5 32)) true)) ∧
    (setupTr2 a b).at? 7 = some (NetE (dhPk (randTerm 5 32))) ∧
    (setupTr2 a b).at? 9 = some (StE b { kind := .identity, sk := randTerm 5 32 }) := by
  unfold setupTr2; exact ⟨by le_app, by at?_app, by at?_app, by at?_app, by at?_app⟩

private theorem runs_genKey6 {tr : ExecTrace} {p : Participant} {hId sz : Nat}
    {ik : DY.Bytes} (act : Traceful Nat) (kind : DY.Libsignal.PQXDH.KeyKind)
    (mkPk encPk : DY.Bytes → DY.Bytes) (mkEv : Participant → DY.Bytes → PQXDHEvent)
    (hact : act = do
        let ik' ← DY.Libsignal.PQXDH.getKey p hId .identity
        let sk' ← DY.Random.genRand sz
        let nonce ← DY.Random.genRand 64
        let pk' := mkPk sk'
        DY.ProtocolEvent.logEvent (mkEv p pk')
        let h ← DY.PersistentLocalState.storeLocalState p ({ kind := kind, sk := sk' } : PQXDHState)
        let _ ← DY.Network.sendMessage pk'
        let _ ← DY.Network.sendMessage (sign ik' nonce (encPk pk'))
        pure h)
    (hst : tr.at? hId = some (StE p { kind := .identity, sk := ik })) :
    let sk := randTerm tr.length sz; let pk := mkPk sk
    let sig := sign ik (randTerm (tr.length + 1) 64) (encPk pk)
    ∃ tr', Runs act tr (tr.length + 3) tr' ∧
      tr ≤ tr' ∧ tr'.length = tr.length + 6 ∧
      tr'.at? tr.length = some (RndE sz) ∧ tr'.at? (tr.length + 1) = some (RndE 64) ∧
      tr'.at? (tr.length + 3) = some (StE p { kind := kind, sk := sk }) ∧
      tr'.at? (tr.length + 4) = some (NetE pk) ∧ tr'.at? (tr.length + 5) = some (NetE sig) := by
  intro sk pk sig; rw [hact]
  refine ⟨((((((tr.append (RndE sz)).append (RndE 64)).append (EvE (mkEv p pk))).append
      (StE p { kind := kind, sk := sk })).append (NetE pk)).append (NetE sig)),
    ?_, by le_app, by simp [append_eq_1, length_eq_2],
    by at?_app, by at?_app, by at?_app, by at?_app, by at?_app⟩
  refine Runs.bind (Runs.getKey hst) (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _) ?_))
  rw [show (tr.append (RndE sz)).length = tr.length + 1 by simp [append_eq_1, length_eq_2]]
  refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _)
    (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  convert Runs.pure _ _ using 2; simp [append_eq_1, length_eq_2]

private theorem runs_genOneTimePrekey_full (tr : ExecTrace) (p : Participant) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genOneTimePrekey p) tr (tr.length + 2) tr' ∧
      tr ≤ tr' ∧ tr'.length = tr.length + 4 ∧
      tr'.at? tr.length = some (RndE 32) ∧
      tr'.at? (tr.length + 2) = some (StE p { kind := .oneTimePrekey, sk := randTerm tr.length 32 }) ∧
      tr'.at? (tr.length + 3) = some (NetE (dhPk (randTerm tr.length 32))) := by
  let opk := randTerm tr.length 32
  refine ⟨((((tr.append (RndE 32)).append (EvE (.OneTimePrekeyPublished p (dhPk opk)))).append
      (StE p { kind := .oneTimePrekey, sk := opk })).append (NetE (dhPk opk))),
    ?_, by le_app, by simp [append_eq_1, length_eq_2], by at?_app, by at?_app, by at?_app⟩
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.logEvent _ _)
    (Runs.bind (Runs.storeLocalState _ _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  convert Runs.pure _ _ using 2; simp [append_eq_1, length_eq_2]

private theorem runs_genPrekeyPairs_full {tr : ExecTrace} {p : Participant} {hId : Nat}
    {ik : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk := ik })) :
    ∀ n : Nat, ∃ tr', Runs (genPrekeyPairs p hId n) tr () tr' ∧
      tr ≤ tr' ∧ tr'.length = tr.length + 10 * n ∧
      (∀ idx, idx < n →
        tr'.at? (tr.length + 10 * idx) = some (RndE 32) ∧
        tr'.at? (tr.length + 10 * idx + 2) =
          some (StE p { kind := .oneTimePrekey, sk := randTerm (tr.length + 10 * idx) 32 }) ∧
        tr'.at? (tr.length + 10 * idx + 3) = some (NetE (dhPk (randTerm (tr.length + 10 * idx) 32))) ∧
        tr'.at? (tr.length + 10 * idx + 4) = some (RndE 64) ∧
        tr'.at? (tr.length + 10 * idx + 5) = some (RndE 64) ∧
        tr'.at? (tr.length + 10 * idx + 7) =
          some (StE p { kind := .pqPrekey, sk := randTerm (tr.length + 10 * idx + 4) 64 }) ∧
        tr'.at? (tr.length + 10 * idx + 8) = some (NetE (kemPk (randTerm (tr.length + 10 * idx + 4) 64))) ∧
        tr'.at? (tr.length + 10 * idx + 9) =
          some (NetE (sign ik (randTerm (tr.length + 10 * idx + 5) 64)
            (encodeKEM (kemPk (randTerm (tr.length + 10 * idx + 4) 64))))))
  | 0 => ⟨tr, Runs.pure () tr, Trace.le_refl tr, by omega, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨tr1, hr1, he1, hlen1, hent1⟩ := runs_genPrekeyPairs_full hst n
    obtain ⟨tr2, hr2, he2, hlen2, hrnd_opk, hst_opk, hnet_opk⟩ := runs_genOneTimePrekey_full tr1 p
    obtain ⟨tr3, hr3, he3, hlen3, hrnd_pq, hrnd_pqn, hst_pq, hnet_pq, hsig_pq⟩ :=
      runs_genKey6 (DY.Libsignal.PQXDH.genPQPrekey p hId) (sz := 64) .pqPrekey kemPk encodeKEM .PQPrekeyPublished rfl
        (at?_some_of_le (Trace.le_trans _ _ _ he1 he2) hst)
    refine ⟨tr3, Runs.bind hr1 (Runs.bind hr2 (Runs.bind hr3 (Runs.pure () tr3))),
      Trace.le_trans _ _ _ he1 (Trace.le_trans _ _ _ he2 he3), by omega, fun idx hidx => ?_⟩
    by_cases hlt : idx < n
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hent1 idx hlt
      have a : ∀ {E : Type} [ExecTraceTypes.Has E] {j : Nat} {x : E},
          (tr1.at? j : Option E) = some x → (tr3.at? j : Option E) = some x :=
        fun h => at?_some_of_le (Trace.le_trans _ _ _ he2 he3) h
      exact ⟨a h1, a h2, a h3, a h4, a h5, a h6, a h7, a h8⟩
    · have hidx_eq : idx = n := by omega
      subst hidx_eq
      have h4 : tr2.length = tr.length + 10 * idx + 4 := by omega
      exact ⟨hlen1 ▸ at?_some_of_le he3 hrnd_opk, hlen1 ▸ at?_some_of_le he3 hst_opk,
        hlen1 ▸ at?_some_of_le he3 hnet_opk, h4 ▸ hrnd_pq,
        (show tr2.length + 1 = tr.length + 10 * idx + 5 by omega) ▸ hrnd_pqn,
        by rw [show tr2.length + 3 = tr.length + 10 * idx + 7 by omega, h4] at hst_pq; exact hst_pq,
        by rw [show tr2.length + 4 = tr.length + 10 * idx + 8 by omega, h4] at hnet_pq; exact hnet_pq,
        by rw [show tr2.length + 5 = tr.length + 10 * idx + 9 by omega,
               show tr2.length + 1 = tr.length + 10 * idx + 5 by omega, h4] at hsig_pq; exact hsig_pq⟩

abbrev RndEntry (sz : Nat) : DY.Random.ExecEntryT := ⟨sz⟩
abbrev PqEvEntry (e : PQXDHEvent) : DY.ProtocolEvent.ExecEntryT PQXDHEvent := ⟨e⟩
abbrev NetEntry (m : DY.Bytes) : DY.Network.ExecEntryT := ⟨m⟩
abbrev PqStEntry (p : Participant) (s : PQXDHState) :
    DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState) :=
  ⟨⟨p, s⟩⟩

/-- Complete Alice and Bob trace-entry layout of `setupTraceN ks` for arbitrary `0 ≤ nA, nB ≤ 100`. -/
structure SetupTraceNLayout (ks : KeygenSetup) : Prop where
  length_eq : (setupTraceN ks).length = 34 + 10 * ks.nB + 10 * ks.nA
  rnd_ikA : (setupTraceN ks).at? 0 = some (RndEntry 32)
  ev_ikA : (setupTraceN ks).at? 1 =
    some (PqEvEntry (.IdentityRegistered ks.alice (dhPk (randTerm 0 32)) (vk (randTerm 0 32)) true))
  net_ikA : (setupTraceN ks).at? 2 = some (NetEntry (dhPk (randTerm 0 32)))
  st_ikA : (setupTraceN ks).at? 4 = some (PqStEntry ks.alice { kind := .identity, sk := randTerm 0 32 })
  rnd_ikB : (setupTraceN ks).at? 5 = some (RndEntry 32)
  ev_ikB : (setupTraceN ks).at? 6 =
    some (PqEvEntry (.IdentityRegistered ks.bob (dhPk (randTerm 5 32)) (vk (randTerm 5 32)) true))
  net_ikB : (setupTraceN ks).at? 7 = some (NetEntry (dhPk (randTerm 5 32)))
  st_ikB : (setupTraceN ks).at? 9 = some (PqStEntry ks.bob { kind := .identity, sk := randTerm 5 32 })
  rnd_spkB : (setupTraceN ks).at? 10 = some (RndEntry 32)
  rnd_spkNB : (setupTraceN ks).at? 11 = some (RndEntry 64)
  st_spkB : (setupTraceN ks).at? 13 =
    some (PqStEntry ks.bob { kind := .signedPrekey, sk := randTerm 10 32 })
  net_spkB : (setupTraceN ks).at? 14 = some (NetEntry (dhPk (randTerm 10 32)))
  sig_spkB : (setupTraceN ks).at? 15 =
    some (NetEntry (sign (randTerm 5 32) (randTerm 11 64) (encodeEC (dhPk (randTerm 10 32)))))
  rnd_lrB : (setupTraceN ks).at? 16 = some (RndEntry 64)
  rnd_lrNB : (setupTraceN ks).at? 17 = some (RndEntry 64)
  st_lrB : (setupTraceN ks).at? 19 =
    some (PqStEntry ks.bob { kind := .pqPrekey, sk := randTerm 16 64 })
  net_lrB : (setupTraceN ks).at? 20 = some (NetEntry (kemPk (randTerm 16 64)))
  sig_lrB : (setupTraceN ks).at? 21 =
    some (NetEntry (sign (randTerm 5 32) (randTerm 17 64) (encodeKEM (kemPk (randTerm 16 64)))))
  bob_pairs : ∀ idx, idx < ks.nB →
    (setupTraceN ks).at? (22 + 10 * idx) = some (RndEntry 32) ∧
    (setupTraceN ks).at? (24 + 10 * idx) =
      some (PqStEntry ks.bob { kind := .oneTimePrekey, sk := randTerm (22 + 10 * idx) 32 }) ∧
    (setupTraceN ks).at? (25 + 10 * idx) = some (NetEntry (dhPk (randTerm (22 + 10 * idx) 32))) ∧
    (setupTraceN ks).at? (26 + 10 * idx) = some (RndEntry 64) ∧
    (setupTraceN ks).at? (27 + 10 * idx) = some (RndEntry 64) ∧
    (setupTraceN ks).at? (29 + 10 * idx) =
      some (PqStEntry ks.bob { kind := .pqPrekey, sk := randTerm (26 + 10 * idx) 64 }) ∧
    (setupTraceN ks).at? (30 + 10 * idx) = some (NetEntry (kemPk (randTerm (26 + 10 * idx) 64))) ∧
    (setupTraceN ks).at? (31 + 10 * idx) =
      some (NetEntry (sign (randTerm 5 32) (randTerm (27 + 10 * idx) 64)
        (encodeKEM (kemPk (randTerm (26 + 10 * idx) 64)))))
  rnd_spkA : (setupTraceN ks).at? (22 + 10 * ks.nB) = some (RndEntry 32)
  rnd_spkNA : (setupTraceN ks).at? (22 + 10 * ks.nB + 1) = some (RndEntry 64)
  st_spkA : (setupTraceN ks).at? (22 + 10 * ks.nB + 3) =
    some (PqStEntry ks.alice { kind := .signedPrekey, sk := randTerm (22 + 10 * ks.nB) 32 })
  net_spkA : (setupTraceN ks).at? (22 + 10 * ks.nB + 4) =
    some (NetEntry (dhPk (randTerm (22 + 10 * ks.nB) 32)))
  rnd_lrA : (setupTraceN ks).at? (22 + 10 * ks.nB + 6) = some (RndEntry 64)
  rnd_lrNA : (setupTraceN ks).at? (22 + 10 * ks.nB + 7) = some (RndEntry 64)
  st_lrA : (setupTraceN ks).at? (22 + 10 * ks.nB + 9) =
    some (PqStEntry ks.alice { kind := .pqPrekey, sk := randTerm (22 + 10 * ks.nB + 6) 64 })
  net_lrA : (setupTraceN ks).at? (22 + 10 * ks.nB + 10) =
    some (NetEntry (kemPk (randTerm (22 + 10 * ks.nB + 6) 64)))
  alice_pairs : ∀ idx, idx < ks.nA →
    let base := 22 + 10 * ks.nB + 12
    (setupTraceN ks).at? (base + 10 * idx) = some (RndEntry 32) ∧
    (setupTraceN ks).at? (base + 10 * idx + 2) =
      some (PqStEntry ks.alice { kind := .oneTimePrekey, sk := randTerm (base + 10 * idx) 32 }) ∧
    (setupTraceN ks).at? (base + 10 * idx + 3) =
      some (NetEntry (dhPk (randTerm (base + 10 * idx) 32))) ∧
    (setupTraceN ks).at? (base + 10 * idx + 4) = some (RndEntry 64) ∧
    (setupTraceN ks).at? (base + 10 * idx + 5) = some (RndEntry 64) ∧
    (setupTraceN ks).at? (base + 10 * idx + 7) =
      some (PqStEntry ks.alice { kind := .pqPrekey, sk := randTerm (base + 10 * idx + 4) 64 }) ∧
    (setupTraceN ks).at? (base + 10 * idx + 8) =
      some (NetEntry (kemPk (randTerm (base + 10 * idx + 4) 64)))

/-- Proves the complete Alice and Bob `setupTraceN` layout for arbitrary `0 ≤ nA, nB ≤ 100`. -/
theorem setupTraceN_full_layout (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    SetupTraceNLayout ks := by
  obtain ⟨hr0, he1, hn2, hst4⟩ := setupTr1_entries ks.alice
  obtain ⟨hle12, hr5, he6, hn7, hst9⟩ := setupTr2_entries ks.alice ks.bob
  have hst4_2 := at?_some_of_le hle12 hst4
  obtain ⟨tr3, hr3, he3, hlen3, hrnd10, hrnd11, hst13, hnet14, hsig15⟩ :=
    runs_genKey6 (DY.Libsignal.PQXDH.genSignedPrekey ks.bob 9) (sz := 32) .signedPrekey dhPk encodeEC .SignedPrekeyPublished rfl hst9
  obtain ⟨tr4, hr4, he4, hlen4, hrnd16, hrnd17, hst19, hnet20, hsig21⟩ :=
    runs_genKey6 (DY.Libsignal.PQXDH.genPQPrekey ks.bob 9) (sz := 64) .pqPrekey kemPk encodeKEM .PQPrekeyPublished rfl (at?_some_of_le he3 hst9)
  obtain ⟨tr5, hr5p, he5, hlen5, hent5⟩ :=
    runs_genPrekeyPairs_full (at?_some_of_le (Trace.le_trans _ _ _ he3 he4) hst9) ks.nB
  have hst4_5 := at?_some_of_le (Trace.le_trans _ _ _ he3 (Trace.le_trans _ _ _ he4 he5)) hst4_2
  obtain ⟨tr6, hr6, he6p, hlen6, hrndSA, hrndSNA, hstSA, hnetSA, _⟩ :=
    runs_genKey6 (DY.Libsignal.PQXDH.genSignedPrekey ks.alice 4) (sz := 32) .signedPrekey dhPk encodeEC .SignedPrekeyPublished rfl hst4_5
  obtain ⟨tr7, hr7, he7, hlen7, hrndLA, hrndLNA, hstLA, hnetLA, _⟩ :=
    runs_genKey6 (DY.Libsignal.PQXDH.genPQPrekey ks.alice 4) (sz := 64) .pqPrekey kemPk encodeKEM .PQPrekeyPublished rfl (at?_some_of_le he6p hst4_5)
  obtain ⟨tr8, hr8, he8, hlen8, hent8⟩ :=
    runs_genPrekeyPairs_full (at?_some_of_le (Trace.le_trans _ _ _ he6p he7) hst4_5) ks.nA
  have hrun : Runs (setupActN ks.alice ks.bob ks.nA ks.nB) Trace.nil () tr8 :=
    Runs.bind (runs_registerIdentity_a ks.alice) (Runs.bind (runs_registerIdentity_b hwf.1)
      (Runs.bind hr3 (Runs.bind hr4 (Runs.bind hr5p (Runs.bind hr6 (Runs.bind hr7 hr8))))))
  have htr : tr8 = setupTraceN ks := hrun.2.symm; subst htr
  have he68 := Trace.le_trans _ _ _ he7 he8; have he58 := Trace.le_trans _ _ _ he6p he68
  have he48 := Trace.le_trans _ _ _ he5 he58; have he38 := Trace.le_trans _ _ _ he4 he48
  have he28 := Trace.le_trans _ _ _ he3 he38; have he18 := Trace.le_trans _ _ _ hle12 he28
  have hlen2 : (setupTr2 ks.alice ks.bob).length = 10 := setupTr2_length ks.alice ks.bob
  rw [hlen2] at hrnd10 hrnd11 hst13 hnet14 hsig15
  rw [show tr3.length = 16 by omega] at hrnd16 hrnd17 hst19 hnet20 hsig21
  rw [show tr4.length = 22 by omega] at hent5
  rw [show tr5.length = 22 + 10 * ks.nB by omega] at hrndSA hrndSNA hstSA hnetSA
  rw [show tr6.length = 22 + 10 * ks.nB + 6 by omega] at hrndLA hrndLNA hstLA hnetLA
  rw [show tr7.length = 22 + 10 * ks.nB + 12 by omega] at hent8
  have a : ∀ {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace} {j : Nat} {x : E},
      t ≤ T → (t.at? j : Option E) = some x → (T.at? j : Option E) = some x :=
    fun hle h => at?_some_of_le hle h
  exact
    { length_eq := by omega
      rnd_ikA := a he18 hr0, ev_ikA := a he18 he1
      net_ikA := a he18 hn2, st_ikA := a he18 hst4
      rnd_ikB := a he28 hr5, ev_ikB := a he28 he6
      net_ikB := a he28 hn7, st_ikB := a he28 hst9
      rnd_spkB := a he38 hrnd10, rnd_spkNB := a he38 hrnd11
      st_spkB := a he38 hst13, net_spkB := a he38 hnet14, sig_spkB := a he38 hsig15
      rnd_lrB := a he48 hrnd16, rnd_lrNB := a he48 hrnd17
      st_lrB := a he48 hst19, net_lrB := a he48 hnet20, sig_lrB := a he48 hsig21
      bob_pairs := fun idx hidx => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hent5 idx hidx
        have ha4 : 22 + 10 * idx + 4 = 26 + 10 * idx := by omega
        have ha5 : 22 + 10 * idx + 5 = 27 + 10 * idx := by omega
        rw [show 22 + 10 * idx + 2 = 24 + 10 * idx by omega] at h2
        rw [show 22 + 10 * idx + 3 = 25 + 10 * idx by omega] at h3
        rw [ha4] at h4; rw [ha5] at h5
        rw [show 22 + 10 * idx + 7 = 29 + 10 * idx by omega, ha4] at h6
        rw [show 22 + 10 * idx + 8 = 30 + 10 * idx by omega, ha4] at h7
        rw [show 22 + 10 * idx + 9 = 31 + 10 * idx by omega, ha4, ha5] at h8
        exact ⟨a he58 h1, a he58 h2, a he58 h3, a he58 h4, a he58 h5, a he58 h6, a he58 h7, a he58 h8⟩
      rnd_spkA := a he68 hrndSA, rnd_spkNA := a he68 hrndSNA
      st_spkA := a he68 hstSA, net_spkA := a he68 hnetSA
      rnd_lrA := a he8 hrndLA, rnd_lrNA := a he8 hrndLNA
      st_lrA := a he8 hstLA, net_lrA := a he8 hnetLA
      alice_pairs := fun idx hidx => let ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hent8 idx hidx; ⟨h1, h2, h3, h4, h5, h6, h7⟩ }

theorem mem_setupRandomsAtN_of_at? {ks : KeygenSetup} {i sz : Nat}
    (hat : (setupTraceN ks).at? i = some (RndEntry sz)) :
    (i, sz) ∈ setupRandomsAtN ks := by
  unfold setupRandomsAtN
  refine List.mem_filterMap.mpr ⟨i, ?_, by rw [hat]; rfl⟩
  unfold newIndices
  have hlt := lt_length_of_at?_some hat
  have hnil : (Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  rw [hnil]
  simpa [Nat.sub_zero] using List.mem_map.mpr ⟨i, List.mem_range.mpr hlt, Nat.zero_add i⟩

theorem ghost_sigma_of_setup_rnd {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs)
    {ts sz : Nat} (hat : (setupTraceN ks).at? ts = some (RndEntry sz)) :
    g.σ ts sz = ks.fresh ts sz :=
  h.2.1.1 (ts, sz) (mem_setupRandomsAtN_of_at? hat)

unseal DY.Bytes in
private instance subRandomSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeRandom g) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩
unseal DY.Bytes in
private instance subDhPkSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeDhPk interp) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩
unseal DY.Bytes in
private instance subKemPkSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeKemPk S) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, kemFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩
unseal DY.Bytes in
private instance subLitSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction concretizeLit (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, litFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

theorem gamma_randTerm_pos (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (idx sz : Nat) (hsz : sz ≠ 0) : gamma interp S g (randTerm idx sz) = g.σ idx sz := by
  unfold gamma gamma' randTerm
  show ((({ timestamp := idx, size := sz } : DY.Random.Random DY.Bytes).pack).rec (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]; simp [concretizeRandom, hsz, DY.Libsignal.Composed.Refinement.node]

theorem gamma_randTerm_zero (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (idx : Nat) : gamma interp S g (randTerm idx 0) = [] := by
  unfold gamma gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]; rfl

theorem gamma_dhPk_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (sk : DY.Bytes) :
    gamma interp S g (dhPk sk) = pubBytes interp (gamma interp S g sk) := by
  unfold gamma gamma' dhPk
  show ((({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)]; rfl

theorem gamma_kemPk_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (seed : DY.Bytes) :
    gamma interp S g (kemPk seed) = S.kemPk (gamma interp S g seed) := by
  unfold gamma gamma' kemPk
  show ((({ sk := seed } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g)]; rfl

private theorem gamma_litOf_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (b : HwBytes) :
    gamma interp S g (litOf b) = b := by
  unfold gamma gamma' litOf
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g)]; exact DY.Libsignal.Refinement.ofByteArray_toByteArray b

private theorem realOpaqueSem_kemPk_eq (interp : ExternInterpretation) (s : HwBytes) :
    (realOpaqueSem interp).kemPk s = (kyber1024KeyPair s).1 := by
  dsimp only [realOpaqueSem, DY.Libsignal.Composed.Refinement.Keygen.realKemPk]

/-! ## 3. Core `ExplainsKeygen` & `¬ ReadCollisionKeygen` Step Algebra -/

/-- Initial ghost assigning `ks.fresh` to every `(ts, sz)` and `[]` to every `addr`. -/
@[expose] def initGhostKg (ks : KeygenSetup) : Ghost := ⟨ks.fresh, fun _ => []⟩

theorem stepsWF_append_iff : ∀ (xs ys : List Step) (tr : ExecTrace),
    StepsWF (xs ++ ys) tr ↔ StepsWF xs tr ∧ StepsWF ys (runSteps xs tr)
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | _ :: xs, ys, tr => by
    constructor
    · rintro ⟨hpre, hloc, hrest⟩
      obtain ⟨h1, h2⟩ := (stepsWF_append_iff xs ys _).mp hrest
      exact ⟨⟨hpre, hloc, h1⟩, h2⟩
    · rintro ⟨⟨hpre, hloc, h1⟩, h2⟩
      exact ⟨hpre, hloc, (stepsWF_append_iff xs ys _).mpr ⟨h1, h2⟩⟩

theorem stepsStateFaithfulN_append_noLoad {ks : KeygenSetup} {ss extra : List Step}
    (hsf : StepsStateFaithfulN ks ss) (hno : ∀ s ∈ extra, s.stateLoad? = none) :
    StepsStateFaithfulN ks (ss ++ extra) := by
  intro i j si sj p k b hij hi hj hload hok hload'
  by_cases hjlt : j < ss.length
  · have hilt : i < ss.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi
    rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    exact hsf i j si sj p k b hij hi hj hload hok hload'
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
    rw [hno sj (List.mem_of_getElem? hj)] at hload'
    cases hload'

theorem modelRunWFN_append_noLoad {ks : KeygenSetup} {ss extra : List Step}
    (hm : ModelRunWFN ks ss) (hsteps : StepsWF extra (runTraceN ks ss))
    (hno : ∀ s ∈ extra, s.stateLoad? = none) :
    ModelRunWFN ks (ss ++ extra) :=
  ⟨hm.1, hm.2.1,
   (stepsWF_append_iff ss extra (setupTraceN ks)).mpr ⟨hm.2.2.1, hsteps⟩,
   stepsStateFaithfulN_append_noLoad hm.2.2.2 hno⟩

private theorem ghostWFKeygen_append_nonRng {ks : KeygenSetup} {g : Ghost} {vis v : List VisEntry}
    (hg : GhostWFKeygen ks g vis) (hv : ∀ ve ∈ v, ve.kind ≠ .rng ∧ ve.kind ≠ .send) :
    GhostWFKeygen ks g (vis ++ v) :=
  ⟨fun w hw hwk => (List.mem_append.mp hw).elim (fun h => hg.1 w h hwk) (fun h => absurd hwk (hv w h).1),
   hg.2.1,
   fun w hw hwk => (List.mem_append.mp hw).elim (fun h => hg.2.2 w h hwk) (fun h => absurd hwk (hv w h).2)⟩

private theorem runSteps_reachable : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, htr, _ => htr
  | s :: ss, _, htr, ⟨hpre, _, hrest⟩ =>
    runSteps_reachable ss (Trace.Reachable.Step s.toInput hpre htr) hrest

/-- Every `ModelRunWFN` trace is reachable in `DY.Libsignal.Composed.reachability`. -/
theorem modelRunWFN_reachable {ks : KeygenSetup} {ss : List Step} (h : ModelRunWFN ks ss) :
    (runTraceN ks ss).Reachable reachability :=
  runSteps_reachable ss h.2.1 h.2.2.1

/-- Inner `SignalMessage` bodies emitted by exit-0 `send` calls along `evs`. -/
@[expose] def sentBodiesKg : List CliEventKg → List HwBytes
  | [] => []
  | .run ev :: rest =>
    (match ev.exit, ev.cmd with
     | some (0, out), .send _ => (sentBodyKg out).toList
     | _, _ => []) ++ sentBodiesKg rest
  | .env _ :: rest => sentBodiesKg rest
  | .clear _ :: rest => sentBodiesKg rest

theorem sentBodiesKg_append : ∀ (evs₁ evs₂ : List CliEventKg),
    sentBodiesKg (evs₁ ++ evs₂) = sentBodiesKg evs₁ ++ sentBodiesKg evs₂
  | [], _ => rfl
  | .run ev :: rest, evs₂ => by
    simp only [List.cons_append, sentBodiesKg, sentBodiesKg_append rest evs₂, List.append_assoc]
  | .env _ :: rest, evs₂ => sentBodiesKg_append rest evs₂
  | .clear _ :: rest, evs₂ => sentBodiesKg_append rest evs₂

/-- Updates `initIds` on exit-0 `init` events only. -/
@[expose] def nextBundleIdsOfEventKg (initIds : Option BundlePreKeyIdsKg) (ev : RunEvent) :
    Option BundlePreKeyIdsKg :=
  match ev.exit with
  | some (0, _) => nextBundleIdsKg initIds ev
  | _ => initIds

/-- Tracks the active `BundlePreKeyIdsKg` from `initIds` across a sequence of CLI events. -/
@[expose] def finalInitIdsKgFrom (initIds : Option BundlePreKeyIdsKg) :
    List CliEventKg → Option BundlePreKeyIdsKg
  | [] => initIds
  | .run ev :: rest => finalInitIdsKgFrom (nextBundleIdsOfEventKg initIds ev) rest
  | .env _ :: rest => finalInitIdsKgFrom initIds rest
  | .clear _ :: rest => finalInitIdsKgFrom initIds rest

/-- Active `BundlePreKeyIdsKg` after replaying `evs` from `none`. -/
@[expose] def finalInitIdsKg (evs : List CliEventKg) : Option BundlePreKeyIdsKg :=
  finalInitIdsKgFrom none evs

theorem nextBundleIdsOfEventKg_of_exit0 (initIds : Option BundlePreKeyIdsKg) {ev : RunEvent}
    {out : HwBytes} (hex : ev.exit = some (0, out)) :
    nextBundleIdsOfEventKg initIds ev = nextBundleIdsKg initIds ev := by
  simp [nextBundleIdsOfEventKg, hex]

private theorem nextBundleIdsOfEventKg_of_rejected (initIds : Option BundlePreKeyIdsKg)
    {ev : RunEvent} (hrej : RunRejectedKg ev) : nextBundleIdsOfEventKg initIds ev = initIds := by
  unfold nextBundleIdsOfEventKg
  rcases hex : ev.exit with _ | ⟨_ | _, out⟩ <;> [rfl; exact False.elim (hrej out hex); rfl]

private theorem nextBobBaseKeyKg_of_rejected (ks : KeygenSetup) (bobBk : Option HwBytes)
    {ev : RunEvent} (hrej : RunRejectedKg ev) : nextBobBaseKeyKg ks bobBk (.run ev) = bobBk := by
  unfold nextBobBaseKeyKg
  rcases hex : ev.exit with _ | ⟨_ | _, out⟩ <;>
    [simp [hex]; exact False.elim (hrej out hex); simp [hex]]

private theorem finalInitIdsKgFrom_append : ∀ (evs₁ evs₂ : List CliEventKg)
    (initIds : Option BundlePreKeyIdsKg),
    finalInitIdsKgFrom initIds (evs₁ ++ evs₂) =
      finalInitIdsKgFrom (finalInitIdsKgFrom initIds evs₁) evs₂
  | [], _, _ => rfl
  | .run ev :: rest, evs₂, initIds =>
    finalInitIdsKgFrom_append rest evs₂ (nextBundleIdsOfEventKg initIds ev)
  | .env _ :: rest, evs₂, initIds => finalInitIdsKgFrom_append rest evs₂ initIds
  | .clear _ :: rest, evs₂, initIds => finalInitIdsKgFrom_append rest evs₂ initIds

theorem finalInitIdsKg_snoc_run (evs : List CliEventKg) (ev : RunEvent) :
    finalInitIdsKg (evs ++ [.run ev]) = nextBundleIdsOfEventKg (finalInitIdsKg evs) ev := by
  unfold finalInitIdsKg; rw [finalInitIdsKgFrom_append]; rfl

theorem activeBobBaseKeyKg_snoc_run (ks : KeygenSetup) (evs : List CliEventKg) (ev : RunEvent) :
    activeBobBaseKeyKg ks (evs ++ [.run ev]) =
      nextBobBaseKeyKg ks (activeBobBaseKeyKg ks evs) (.run ev) := by
  unfold activeBobBaseKeyKg; rw [List.foldl_append]; rfl

section PrivateMatch

variable {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
  {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
  {S : OpaqueSymbolSemantics} {g : Ghost}

private theorem matchesEventsAtKeygen_prepend_inv {tr : ExecTrace} {ss₀ : List Step}
    (hinv₀ : ∀ x ∈ ss₀, x.cls = .invisible) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
      {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps ss₀ tr) ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss₀ ++ ss) evs vis
  | _, _, _, _, _, .nil hinv => .nil fun x hx => (List.mem_append.mp hx).elim (hinv₀ x) (hinv x)
  | _, _, _, _, _, .run1 hpre hrm hrest => by
    simpa only [List.append_assoc] using
      MatchesEventsAtKeygen.run1 (fun x hx => (List.mem_append.mp hx).elim (hinv₀ x) (hpre x))
        (by simpa only [runSteps_append] using hrm) (by simpa only [runSteps_append] using hrest)
  | _, _, _, _, _, .run0 hpre hrej hrest => by
    simpa only [List.append_assoc] using
      MatchesEventsAtKeygen.run0 (fun x hx => (List.mem_append.mp hx).elim (hinv₀ x) (hpre x))
        hrej (by simpa only [runSteps_append] using hrest)
  | _, _, _, _, _, .env hpre hem hrest => by
    simpa only [List.append_assoc] using
      MatchesEventsAtKeygen.env (fun x hx => (List.mem_append.mp hx).elim (hinv₀ x) (hpre x))
        (by simpa only [runSteps_append] using hem) (by simpa only [runSteps_append] using hrest)
  | _, _, _, _, _, .clear hrest => .clear (matchesEventsAtKeygen_prepend_inv hinv₀ hrest)

theorem matchesEventsAtKeygen_append :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss₁ ss₂ : List Step} {evs₁ evs₂ : List CliEventKg} {vis₁ vis₂ : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss₁ evs₁ vis₁ →
      MatchesEventsAtKeygen interp kemKeyGen ks S g (finalInitIdsKgFrom initIds evs₁)
        (evs₁.foldl (nextBobBaseKeyKg ks) bobBk) (runSteps ss₁ tr) ss₂ evs₂ vis₂ →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss₁ ++ ss₂) (evs₁ ++ evs₂) (vis₁ ++ vis₂)
  | _, _, _, _, _, _, _, _, _, .nil hinv, h2 => matchesEventsAtKeygen_prepend_inv hinv h2
  | initIds, _, _, _, _, _, _, _, _, .run1 hpre hrm hrest, h2 => by
    obtain ⟨_, hex₀⟩ := hrm.2.2.2.2.2.1
    have ih := matchesEventsAtKeygen_append hrest
      (by simpa only [runSteps_append, runSteps, finalInitIdsKgFrom,
        nextBundleIdsOfEventKg_of_exit0 initIds hex₀, List.foldl_cons] using h2)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run1 hpre hrm ih
  | initIds, bobBk, _, _, _, _, _, _, _, .run0 hpre hrej hrest, h2 => by
    have ih := matchesEventsAtKeygen_append hrest
      (by simpa only [runSteps_append, finalInitIdsKgFrom, nextBundleIdsOfEventKg_of_rejected initIds hrej,
        List.foldl_cons, nextBobBaseKeyKg_of_rejected ks bobBk hrej] using h2)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run0 hpre hrej ih
  | _, _, _, _, _, _, _, _, _, .env hpre hem hrest, h2 => by
    have ih := matchesEventsAtKeygen_append hrest
      (by simpa only [runSteps_append, runSteps, finalInitIdsKgFrom, List.foldl_cons, nextBobBaseKeyKg] using h2)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.env hpre hem ih
  | _, _, _, _, _, _, _, _, _, .clear hrest, h2 =>
    .clear (matchesEventsAtKeygen_append hrest (by simpa only [finalInitIdsKgFrom, List.foldl_cons] using h2))

private theorem explainsKeygen_snoc_env {ss : List Step} {vis v : List VisEntry}
    {evs : List CliEventKg} {s : Step} {ev : EnvEvent}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs)
    (hpre : s.PreCond (runTraceN ks ss)) (hlok : s.LocalOk (runTraceN ks ss))
    (hnoload : s.stateLoad? = none) (hv : ∀ ve ∈ v, ve.kind ≠ .rng ∧ ve.kind ≠ .send)
    (hem : EnvMatchesKeygen interp kemKeyGen ks S g (runTraceN ks ss) s ev v) :
    ExplainsKeygen interp kemKeyGen ks kb S g (ss ++ [s]) (vis ++ v) (evs ++ [.env ev]) :=
  ⟨h.1, h.2.1, ghostWFKeygen_append_nonRng h.2.2.1 hv,
   modelRunWFN_append_noLoad h.2.2.2.1 ⟨hpre, hlok, trivial⟩
     (fun x hx => by rw [List.mem_singleton.mp hx]; exact hnoload),
   by simpa only [List.append_nil, List.nil_append] using matchesEventsAtKeygen_append h.2.2.2.2
       (MatchesEventsAtKeygen.env (pre := []) (fun _ hx => nomatch hx) hem (.nil (ss := []) (fun _ hx => nomatch hx)))⟩

private theorem append_singleton_eq_append_cons {α : Type} {xs ys zs : List α} {a b : α}
    (heq : xs ++ [a] = ys ++ b :: zs) (hne : a ≠ b) :
    ∃ zs', zs = zs' ++ [a] ∧ xs = ys ++ b :: zs' := by
  induction zs using List.reverseRecOn with
  | nil =>
    have hab := List.append_inj_right' heq rfl
    injection hab with h'; exact False.elim (hne h')
  | append_singleton zs' z _ =>
    have heq' : xs ++ [a] = (ys ++ b :: zs') ++ [z] := by simpa [List.append_assoc] using heq
    have haz := List.append_inj_right' heq' rfl
    injection haz with hza; subst hza
    exact ⟨zs', rfl, List.append_inj_left' heq' rfl⟩

private theorem append_list_eq_append_cons_of_not_mem {α : Type} {xs ext ys zs : List α} {b : α}
    (heq : xs ++ ext = ys ++ b :: zs) (hnot : b ∉ ext) :
    ∃ zs', zs = zs' ++ ext ∧ xs = ys ++ b :: zs' := by
  induction ext using List.reverseRecOn generalizing zs with
  | nil => exact ⟨zs, by simp, by simpa using heq⟩
  | append_singleton ext' a ih =>
    have heq' : (xs ++ ext') ++ [a] = ys ++ b :: zs := by simpa [List.append_assoc] using heq
    obtain ⟨zs₁, rfl, hxs⟩ := append_singleton_eq_append_cons heq' fun h => hnot (by subst h; simp)
    obtain ⟨zs₂, rfl, rfl⟩ := ih hxs fun h => hnot (List.mem_append_left _ h)
    exact ⟨zs₂, by simp [List.append_assoc], rfl⟩

private theorem not_readCollisionKeygen_snoc_nonRun {ss ext : List Step} {evs : List CliEventKg} {e : CliEventKg}
    (hnotRun : ∀ ev, e ≠ .run ev) (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs)
    (hnonParty : ∀ x ∈ ext, x.cls ≠ .party) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss ++ ext) (evs ++ [e]) := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩
  obtain ⟨evs₂', _, rfl⟩ := append_singleton_eq_append_cons hevs (hnotRun ev)
  have hm_party : m.cls = .party := by cases m <;> first | rfl | exact False.elim hcol
  obtain ⟨ss₂', _, rfl⟩ := append_list_eq_append_cons_of_not_mem hss fun hm => hnonParty m hm hm_party
  exact hnrc ⟨evs₁, ev, evs₂', ss₁, ss₂', m, vis₁, out, rfl, rfl, hcmd, hexit, hm₁, hcol⟩

private theorem matchesEventsAtKeygen_nil_inv {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (h : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss [] vis) :
    (∀ x ∈ ss, x.cls = .invisible) ∧ vis = [] := by
  cases h with | nil hinv => exact ⟨hinv, rfl⟩

private theorem matchesEventsAtKeygen_append_split :
    ∀ (evs₁ evs₂ : List CliEventKg) {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
      {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (evs₁ ++ evs₂) vis →
      ∃ ss₁ ss₂ vis₁ vis₂,
        ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
        MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss₁ evs₁ vis₁ ∧
        MatchesEventsAtKeygen interp kemKeyGen ks S g (finalInitIdsKgFrom initIds evs₁)
          (evs₁.foldl (nextBobBaseKeyKg ks) bobBk) (runSteps ss₁ tr) ss₂ evs₂ vis₂
  | [], _, _, _, _, ss, vis, hm => ⟨[], ss, [], vis, rfl, rfl, .nil (fun _ hx => nomatch hx), hm⟩
  | _ :: evs₁, evs₂, initIds, bobBk, _, _, _, hm => by
    cases hm with
    | run1 hpre hrm hrest =>
      obtain ⟨_, hex₀⟩ := hrm.2.2.2.2.2.1
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs₁ evs₂ hrest
      exact ⟨_ ++ _ :: ss₁, ss₂, _ ++ vis₁, vis₂, by simp [List.append_assoc], by simp [List.append_assoc],
        .run1 hpre hrm hm₁,
        by simpa only [runSteps_append, runSteps, finalInitIdsKgFrom,
          nextBundleIdsOfEventKg_of_exit0 initIds hex₀, List.foldl_cons] using hm₂⟩
    | run0 hpre hrej hrest =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs₁ evs₂ hrest
      exact ⟨_ ++ ss₁, ss₂, vis₁, vis₂, by simp [List.append_assoc], rfl, .run0 hpre hrej hm₁,
        by simpa only [runSteps_append, finalInitIdsKgFrom, nextBundleIdsOfEventKg_of_rejected initIds hrej,
          List.foldl_cons, nextBobBaseKeyKg_of_rejected ks bobBk hrej] using hm₂⟩
    | env hpre hem hrest =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs₁ evs₂ hrest
      exact ⟨_ ++ _ :: ss₁, ss₂, _ ++ vis₁, vis₂, by simp [List.append_assoc], by simp [List.append_assoc],
        .env hpre hem hm₁,
        by simpa only [runSteps_append, runSteps, finalInitIdsKgFrom, List.foldl_cons, nextBobBaseKeyKg] using hm₂⟩
    | clear hrest =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs₁ evs₂ hrest
      exact ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, .clear hm₁, hm₂⟩

private theorem explainsKeygen_prefix_of_split {ss₁ ss₂ : List Step} {vis₁ vis₂ : List VisEntry}
    {evs₁ evs₂ : List CliEventKg}
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g (ss₁ ++ ss₂) (vis₁ ++ vis₂) (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss₁ ++ ss₂) (evs₁ ++ evs₂))
    (hm₁ : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss₁ evs₁ vis₁) :
    ExplainsKeygen interp kemKeyGen ks kb S g ss₁ vis₁ evs₁ ∧
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss₁ evs₁ := by
  refine ⟨⟨hE.1, hE.2.1,
    ⟨fun v hv => hE.2.2.1.1 v (List.mem_append_left _ hv), hE.2.2.1.2.1,
     fun v hv => hE.2.2.1.2.2 v (List.mem_append_left _ hv)⟩,
    ⟨hE.2.2.2.1.1, hE.2.2.2.1.2.1,
     ((stepsWF_append_iff ss₁ ss₂ (setupTraceN ks)).mp hE.2.2.2.1.2.2.1).1, ?_⟩, hm₁⟩, ?_⟩
  · intro i j si sj p k b hij hi hj hload hok hload'
    have hilt : i < ss₁.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
    have hjlt : j < ss₁.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
    exact hE.2.2.2.1.2.2.2 i j si sj p k b hij
      (by rwa [List.getElem?_append_left hilt]) (by rwa [List.getElem?_append_left hjlt])
      hload (by rwa [List.take_append_of_le_length (Nat.le_of_lt hilt)]) hload'
  · rintro ⟨evs₁', ev, evs₂', ss₁', ss₂', m, vis₁', out, hevs, hss, hcmd, hexit, hm', hcol⟩
    exact hnrc ⟨evs₁', ev, evs₂' ++ evs₂, ss₁', ss₂' ++ ss₂, m, vis₁', out,
      by simp [hevs], by simp [hss], hcmd, hexit, hm', hcol⟩

end PrivateMatch

/-- Appends an exit-0 party run `pre ++ [s]` matching `ev` at the end of `MatchesEventsAtKeygen`. -/
theorem matchesEventsAtKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pre : List Step} {s : Step} {ev : RunEvent} {v : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hrm : RunMatchesKeygen interp kemKeyGen ks S g (runSteps pre (runSteps ss tr)) s ev v
      (finalInitIdsKgFrom initIds evs) (evs.foldl (nextBobBaseKeyKg ks) bobBk)) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ (pre ++ [s]))
      (evs ++ [.run ev]) (vis ++ v) :=
  matchesEventsAtKeygen_append hm
    (by simpa only [List.append_nil] using MatchesEventsAtKeygen.run1 hpre hrm (.nil (ss := []) (fun _ hx => nomatch hx)))

theorem explainsKeygen_snoc_rejected_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {ev : RunEvent}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) (hrej : RunRejectedKg ev) :
    ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.run ev]) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by
    simpa only [List.append_nil] using matchesEventsAtKeygen_append h.2.2.2.2
      (MatchesEventsAtKeygen.run0 (pre := []) (fun _ hx => nomatch hx) hrej (.nil (ss := []) (fun _ hx => nomatch hx)))⟩

theorem not_readCollisionKeygen_snoc_rejected {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {evs : List CliEventKg} {ev : RunEvent}
    (hrej : RunRejectedKg ev)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.run ev]) := by
  rintro ⟨evs₁, ev₀, evs₂, ss₁, ss₂, m, vis₁, out, heq, hss, hcmd, hexit, hme, hcol⟩
  cases hrev : evs₂.reverse with
  | nil =>
    have hnil := List.reverse_eq_nil_iff.mp hrev; subst hnil
    have hlast := List.append_inj_right' (by simpa using heq : evs ++ [.run ev] = evs₁ ++ [.run ev₀]) rfl
    exact hrej out (CliEventKg.run.inj (List.cons.inj hlast).1 ▸ hexit)
  | cons last init_rev =>
    have hevs2_eq : evs₂ = init_rev.reverse ++ [last] := by simpa using congrArg List.reverse hrev
    rw [hevs2_eq] at heq
    have hpre := List.append_inj_left' (by simpa [List.append_assoc] using heq :
      evs ++ [.run ev] = (evs₁ ++ .run ev₀ :: init_rev.reverse) ++ [last]) rfl
    exact hnrc ⟨evs₁, ev₀, init_rev.reverse, ss₁, ss₂, m, vis₁, out, hpre, hss, hcmd, hexit, hme, hcol⟩

theorem invertsGuardedKeygen_prefix {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {evs more : List CliEventKg}
    (h : InvertsGuardedKeygen interp kemKeyGen ks (evs ++ more)) :
    InvertsGuardedKeygen interp kemKeyGen ks evs :=
  fun pre post e heq => h pre (post ++ more) e (by rw [heq]; simp)

/-! ## 4. Shared Coupling Invariants and Non-Session Preservation -/

/-- Links a participant's serialized session record `b` to its current symbolic `TRState` snapshot. -/
@[expose] def RecordEntryInvKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (p : Participant) (b : HwBytes) : Prop :=
  ∃ (rec : RecordRec) (st : TRState) (stateIdx : Nat),
    (b = recordBytes rec ∨
      ∃ rr : RecordRec, b = recordBytes rr ∧ rec = { rr with previous := [] }) ∧
    ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st ∧
    isCurrentSnapshot tr stateIdx = true ∧
    StateRel interp S g st rec ∧
    (∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys,
      ∃ pk rIdx srcIdx skIdx seed,
        tr.EventLoggedAt
          (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec k.1) seed rIdx srcIdx)
          skIdx ∧
        !DY.Libsignal.TripleRatchet.skippedKeyUsedB tr skIdx ∧
        !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr (st.sessionInfo p) seed
          (UInt32.ofBitVec k.1) rIdx ∧
        gamma interp S g seed = k.2 ∧
        c.senderRatchetKey = serializedKey (gamma interp S g pk) ∧
        (DY.Libsignal.TripleRatchet.findRecvChain st.toDRState.recv pk).isSome = true) ∧
    TRKeyShape interp S g st ∧
    ((rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
      (∀ c ∈ rec.current.receiverChains, (c.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys, ∃ ck, c.chainKey = some ck ∧ k.1 < ck.1)

/-- Per-explanation record-to-model coupling across all active session files in `t`. -/
@[expose] def TrRecordStateInvKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (t : CliTurnKg) : Prop :=
  ∀ p b, t.records ks p = some b →
    (p = ks.alice ∨ p = ks.bob) ∧ RecordEntryInvKg interp S g tr p b

/-- Send counter `ns` of every stored `TRState` on `tr` is bounded by `sent.length`. -/
@[expose] def TRNsBoundKg (tr : ExecTrace) (sent : List HwBytes) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState),
    ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st →
    st.ns.toNat ≤ sent.length

/-- Pre-key consumption and replay-log tracking on `tr`. -/
structure PreKeyTrackKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (t : CliTurnKg) (accepted : List HwBytes) : Prop where
  lr_baseKeys_iff :
    ∀ bk : HwBytes, bk ∈ accepted ↔
      ∃ ek ∈ bobDoneLrBaseKeysKg tr, bk = ecKey (gamma interp S g ek)
  ot_kyber_fresh_of_unused :
    ∀ stB, PqBobInvFor interp realPEParams ks accepted t.bobOff stB (t.dirs ks.bob) →
    ∀ kidx, kidx < ks.nB →
      (∃ ky, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      kemPk (randTerm (26 + 10 * kidx) 64) ∉ bobDonePqPksKg tr
  bob_opk_unused_of_present :
    ∀ stB, PqBobInvFor interp realPEParams ks accepted t.bobOff stB (t.dirs ks.bob) →
    ∀ oidx, oidx < ks.nB →
      (∃ sk, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      opkUsedB tr ks.bob (dhPk (randTerm (22 + 10 * oidx) 32)) = false
  alice_opk_unused :
    ∀ opk, opkUsedB tr ks.alice opk = false

/-- Steady-state canonical session record (`pendingPreKey = none`, `SpqrOooBounded`). -/
@[expose] def SteadyRecordCanonKg (bs : HwBytes) : Prop :=
  ∃ sess : Session (List (BitVec 8)),
    slots_RecordCanonical_Q slots_NonEmptyV1Q bs sess ∧
    slots_RecordInScopeP ⟨some sess⟩ ∧
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ ∧
    sess.state.remoteIdentity.isSome ∧
    bs.length < 2 ^ 62 ∧
    sess.pendingPreKey = none ∧
    bs.length < 2 ^ 32 - 2 ^ 20 ∧
    SpqrOooBounded sess.state.pqRatchetState

/-- Unacknowledged initiator pre-key session record coupled to `tr` and active `initIds`. -/
@[expose] def AliceInitPendingKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (initIds : Option BundlePreKeyIdsKg) (rec : HwBytes) : Prop :=
  ∃ (sess : Session (List (BitVec 8))) (sc : SenderChain) (remote : IdentityKey)
    (items : PendingPreKey) (kpk : PendingKyberPreKey) (st : TRState)
    (stateIdx ekIdx ctIdx : Nat) (ek ct : DY.Bytes),
    slots_RecordCanonical_Q slots_NonEmptyV1Q rec sess ∧
    slots_RecordInScopeP ⟨some sess⟩ ∧
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ ∧
    ((getLocalState ks.alice stateIdx : Traceful TRState).run tr).1 = some st ∧
    isCurrentSnapshot tr stateIdx = true ∧
    st.initiator = true ∧ st.peer = ks.bob ∧
    tr.getMessageSentAt ekIdx = some ek ∧
    tr.getMessageSentAt ctIdx = some ct ∧
    pendingPreKey tr stateIdx = some (ek, ct) ∧
    initIds = some (items.preKeyId, items.signedPreKeyId, kpk.preKeyId) ∧
    sess.localRegistrationId = keygenRegId ks.coinsA ∧
    sess.state.sessionVersion = 4#32 ∧
    sess.state.previousCounter = st.pn.toBitVec ∧
    sess.state.localIdentity.serialize = gamma interp S g st.myIk ∧
    sess.state.remoteIdentity = some remote ∧
    remote.serialize = gamma interp S g st.peerIk ∧
    sess.state.senderChain = some sc ∧
    sc.ratchetKey.publicKey.bytes.toList = gamma interp S g (dhPk st.dhs) ∧
    keyToBytes32 sc.chainKey.key = gamma interp S g st.cks ∧
    sc.chainKey.index = st.ns.toBitVec ∧
    sess.pendingPreKey = some items ∧
    items.timestamp = 0#64 ∧
    items.baseKey.serialize = ecKey (gamma interp S g ek) ∧
    sess.pendingKyberPreKey = some kpk ∧
    kpk.ciphertext = kyberKey (gamma interp S g ct) ∧
    sess.state.pqRatchetState = gamma interp S g st.spqr ∧
    ∃ recR : RecordRec, rec = recordBytes recR ∧
      StateRel interp S g st recR ∧
      TRKeyShape interp S g st ∧
      (∀ c ∈ recR.current.receiverChains, c.messageKeys = []) ∧
      (recR.current.receiverChains.map ChainRec.senderRatchetKey).Nodup

/-- Active record canonicality: steady-state, Alice pending pre-key, or quarantined archived record. -/
@[expose] def RecordCanonOrPendingKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (initIds : Option BundlePreKeyIdsKg) (p : Participant) (b : HwBytes) : Prop :=
  ((b.length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanonKg b) ∧
    ∀ st stateIdx,
      ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st →
      isCurrentSnapshot tr stateIdx = true →
      pendingPreKey tr stateIdx = none) ∨
  (p = ks.alice ∧ AliceInitPendingKg interp ks S g tr initIds b) ∨
  (∃ rr : RecordRec, b = recordBytes rr ∧ rr.previous ≠ [] ∧
    ((recordBytes { rr with previous := [] }).length < 2 ^ 32 - 2 ^ 20 →
      SteadyRecordCanonKg (recordBytes { rr with previous := [] })))

/-- Bob's active session record `aliceBaseKey` matches some `ek ∈ sessionBaseKeys tr stateIdx`. -/
@[expose] def BobRecordBaseKeyInSessionKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (t : CliTurnKg) : Prop :=
  ∀ rr : RecordRec, t.records ks ks.bob = some (recordBytes rr) →
    ∀ (stateIdx : Nat) (st : TRState),
      ((getLocalState ks.bob stateIdx : Traceful TRState).run tr).1 = some st →
      isCurrentSnapshot tr stateIdx = true →
      ∃ ek ∈ sessionBaseKeys tr stateIdx,
        rr.current.aliceBaseKey = ecKey (gamma interp S g ek)

/-- Every `RecordRec` encoding of Bob's active session record has `pendingKyberPreKey = none`. -/
@[expose] def BobRecordKyberNoneKg (ks : KeygenSetup) (t : CliTurnKg) : Prop :=
  ∀ rr : RecordRec, t.records ks ks.bob = some (recordBytes rr) →
    rr.current.pendingKyberPreKey = none

/-- Every receiver chain of every available `TRState` on `tr` has a 32-byte concretized ratchet key. -/
@[expose] def RecvRkLensAllKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ st ∈ availableStatesKeygen ks tr, ∀ c ∈ st.recv, (gamma interp S g c.ratchetKey).length = 32

/-- Every receiver chain of every available `TRState` on `tr` has a non-low-order ratchet key. -/
@[expose] def RecvRkNotLowAllKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ st ∈ availableStatesKeygen ks tr, ∀ c ∈ st.recv,
    DY.X25519.isLowOrderKey ((gamma interp S g c.ratchetKey).map BitVec.toNat) = false

/-- Fresh-chain `SkippedKeyStored` installs on `tr` are byte-fresh against `st₀.recv`. -/
@[expose] def SkippedInstallByteFreshKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ (s : DY.Libsignal.TripleRatchet.SessionInfo) (pk : DY.Bytes) (n : UInt32) (seed : DY.Bytes)
    (rIdx src i : Nat) (p₀ : Participant) (st₀ : TRState)
    (c₀ : DY.Libsignal.TripleRatchet.RecvChain),
    tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i →
    (tr.at? src : Option TrStE) = some ⟨⟨p₀, st₀⟩⟩ →
    DY.Libsignal.TripleRatchet.recvChainFor st₀.toDRState pk = some (c₀, true) →
    ∀ c ∈ st₀.recv, gamma interp S g c.ratchetKey ≠ gamma interp S g pk

/-- Every available `TRState` on `tr` has `Nodup` concretized receiver ratchet keys. -/
@[expose] def RecvHistInvTRKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ st ∈ availableStatesKeygen ks tr, (st.recv.map fun c => gamma interp S g c.ratchetKey).Nodup

/-- Receiver-chain history invariants on `tr`. -/
@[expose] def CHistKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  RecvRkLensAllKg interp ks S g tr ∧
  RecvRkNotLowAllKg interp ks S g tr ∧
  SkippedInstallByteFreshKg interp S g tr ∧
  RecvHistInvTRKg interp ks S g tr

/-- Every stored `TRState` snapshot for `p` on `tr` has `st.initiator = decide (p = ks.alice)`. -/
@[expose] def RoleSnapshotsKg (ks : KeygenSetup) (tr : ExecTrace) : Prop :=
  ∀ (p : Participant) (st : TRState) (i : Nat),
    (tr.at? i : Option TrStE) = some ⟨⟨p, st⟩⟩ →
    st.initiator = decide (p = ks.alice)

/-- Per-explanation trace/record coupling invariant for any clean explanation `(g, ss, vis)`. -/
structure StepInvAtKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (t : CliTurnKg) (evs : List CliEventKg) (accepted : List HwBytes) : Prop where
  recInv : TrRecordStateInvKg interp ks S g (runTraceN ks ss) t
  recCanon : ∀ p b, t.records ks p = some b →
    RecordCanonOrPendingKg interp ks S g (runTraceN ks ss) (finalInitIdsKg evs) p b
  pkTrack : PreKeyTrackKg interp ks S g (runTraceN ks ss) t accepted
  bobBaseKey : BobRecordBaseKeyInSessionKg interp ks S g (runTraceN ks ss) t
  nsBound : TRNsBoundKg (runTraceN ks ss) t.sent
  chist : CHistKg interp ks S g (runTraceN ks ss)
  roles : RoleSnapshotsKg ks (runTraceN ks ss)

/-- Every exit-0 `.send` output recorded in `evs` fits below `2 ^ 64` bytes. -/
@[expose] def SendsFitKg (evs : List CliEventKg) : Prop :=
  ∀ ev, CliEventKg.run ev ∈ evs → ∀ peer out,
    ev.cmd = .send peer → ev.exit = some (0, out) → out.length < 2 ^ 64

theorem sendsFitKg_snoc_run {evs : List CliEventKg} {ev : RunEvent}
    (h : SendsFitKg evs)
    (hcur : ∀ peer out, ev.cmd = .send peer → ev.exit = some (0, out) → out.length < 2 ^ 64) :
    SendsFitKg (evs ++ [.run ev]) := fun ev' hmem peer out hcmd hex =>
  (List.mem_append.mp hmem).elim (fun h1 => h ev' h1 peer out hcmd hex) fun h2 => by
    injection List.mem_singleton.mp h2 with heq; subst heq; exact hcur peer out hcmd hex

theorem sendsFitKg_snoc_run_nonSend {evs : List CliEventKg} {ev : RunEvent}
    (hns : ∀ peer, ev.cmd ≠ .send peer) (h : SendsFitKg evs) :
    SendsFitKg (evs ++ [.run ev]) :=
  sendsFitKg_snoc_run h fun peer _ hcmd _ => False.elim (hns peer hcmd)

private theorem sendsFitKg_snoc_nonRun {evs : List CliEventKg} {e : CliEventKg}
    (hnotRun : ∀ ev, e ≠ .run ev) (h : SendsFitKg evs) : SendsFitKg (evs ++ [e]) :=
  fun ev hmem peer out hcmd hex =>
    (List.mem_append.mp hmem).elim (fun h1 => h ev h1 peer out hcmd hex) fun h2 =>
      absurd (List.mem_singleton.mp h2).symm (hnotRun ev)

/-- Whole-turn induction invariant shared by all 5 CLI refinement slots and assembly. -/
structure StepInvKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (kb : KeygenBoot Rel ks)
    (t : CliTurnKg) (evs : List CliEventKg) (accepted : List HwBytes) : Prop where
  dirInv : PqDirInvFor interp realPEParams ks t accepted
  oooAll : COooAll (t.records ks)
  bobKyberNone : BobRecordKyberNoneKg ks t
  bobActiveBk :
    (t.records ks ks.bob = none → activeBobBaseKeyKg ks evs = none) ∧
    (∀ rr : RecordRec, t.records ks ks.bob = some (recordBytes rr) →
      activeBobBaseKeyKg ks evs = some rr.current.aliceBaseKey)
  sendsFit : SendsFitKg evs
  sentMatch : t.sent = sentBodiesKg evs
  witness : ∃ g ss vis,
    ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
    ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs
  clean : ∀ g ss vis,
    ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs →
    ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs →
    StepInvAtKg interp ks (realOpaqueSem interp) g ss t evs accepted

/-- Local copy of Triple Ratchet exposure-event predicate. -/
@[expose] def IsTrExposureEvKg : TREvent → Prop
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK ..
  | .ExposedSpqr .. => True
  | _ => False

/-- Entry appended by any environment or setup step. -/
@[expose] def IsEnvAppendEntry (ent : ExecTrace.Entry) : Prop :=
  (TraceEntryHas.proj ent : Option TrStE) = none ∧
  (∀ ev : DY.ProtocolEvent.ExecEntryT TREvent,
    TraceEntryHas.proj ent = some ev → IsTrExposureEvKg ev.ev) ∧
  (∀ ev : DY.ProtocolEvent.ExecEntryT PQXDHEvent,
    TraceEntryHas.proj ent = some ev →
      (∀ b a ikB ikA spk pqpk opk ek ct keys,
        ev.ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) ∧
      (∀ b opk, ev.ev ≠ .OPKUsed b opk) ∧
      (∀ a b ikA ikB spk pqpk opk ek ct keys,
        ev.ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys)) ∧
  (TraceEntryHas.proj ent : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = none

/-- Trace extension appending only `IsEnvAppendEntry` entries. -/
@[expose] def AppendsOnlyEnv (t t' : ExecTrace) : Prop :=
  t ≤ t' ∧ ∀ i (h : i < t'.length), t.length ≤ i → IsEnvAppendEntry (t'.at i h)

theorem AppendsOnlyEnv.refl (t : ExecTrace) : AppendsOnlyEnv t t :=
  ⟨Trace.le_refl t, fun _ h hi => by omega⟩

theorem AppendsOnlyEnv.trans {t₁ t₂ t₃ : ExecTrace}
    (h₁ : AppendsOnlyEnv t₁ t₂) (h₂ : AppendsOnlyEnv t₂ t₃) : AppendsOnlyEnv t₁ t₃ := by
  refine ⟨Trace.le_trans _ _ _ h₁.1 h₂.1, fun i hi hge => ?_⟩
  by_cases hlt : i < t₂.length
  · rw [(Trace.at_le _ _ i hlt h₂.1).symm]; exact h₁.2 i hlt hge
  · exact h₂.2 i hi (Nat.le_of_not_lt hlt)

private theorem AppendsOnlyEnv.toAppendsOnlyExposure {t t' : ExecTrace}
    (h : AppendsOnlyEnv t t') : AppendsOnlyExposure t t' :=
  ⟨h.1, fun i hi hge => ⟨(h.2 i hi hge).1, fun ev hev => by
    have hx := (h.2 i hi hge).2.1 ev hev
    cases h_ev : ev.ev <;> rw [h_ev] at hx <;> exact hx⟩⟩

private theorem appendsOnlyEnv_of_entry {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) (he : IsEnvAppendEntry (TraceEntryHas.inj e)) :
    AppendsOnlyEnv tr (tr.append e) := by
  refine ⟨Trace.append_le tr e, fun i hi hge => ?_⟩
  have hlen : (tr.append e).length = tr.length + 1 := by simp [append_eq_1, length_eq_2]
  have hieq : i = tr.length := by omega
  subst hieq; simpa [append_eq_1, DY.Trace.at_eq_2] using he

theorem at?_eq_of_le_lt {E : Type} [ExecTraceTypes.Has E] {t t' : ExecTrace} (hle : t ≤ t')
    {i : Nat} (hi : i < t.length) : (t'.at? i : Option E) = (t.at? i : Option E) := by
  have hi' : i < t'.length := Nat.lt_of_lt_of_le hi (Trace.length_le _ _ hle)
  simp [DY.Trace.at?, hi', hi, (Trace.at_le _ _ i hi hle).symm]

theorem at?_stE_eq_of_appendsOnlyEnv {t t' : ExecTrace} (h : AppendsOnlyEnv t t') (i : Nat) :
    (t'.at? i : Option TrStE) = (t.at? i : Option TrStE) := by
  by_cases hi : i < t.length
  · exact at?_eq_of_le_lt h.1 hi
  · by_cases hi' : i < t'.length
    · simp [DY.Trace.at?, hi, hi', (h.2 i hi' (Nat.le_of_not_lt hi)).1]
    · simp [DY.Trace.at?, hi, hi']

private theorem anyEventOnTrace_eq_of_appendsOnly {E : Type}
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    {t t' : ExecTrace} (hle : t ≤ t') (p : E → Bool)
    (hnew : ∀ i (hi : i < t'.length), t.length ≤ i →
      ∀ ev : DY.ProtocolEvent.ExecEntryT E, TraceEntryHas.proj (t'.at i hi) = some ev → p ev.ev = false) :
    anyEventOnTrace E t' p = anyEventOnTrace E t p := by
  unfold anyEventOnTrace
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨i, hi, hp⟩
  · by_cases hlt : i < t.length
    · exact ⟨i, hlt, by rwa [getEventAt_eq_1, at?_eq_of_le_lt hle hlt, ← getEventAt_eq_1] at hp⟩
    · rw [getEventAt_eq_1, show (t'.at? i : Option (DY.ProtocolEvent.ExecEntryT E)) =
        TraceEntryHas.proj (t'.at i hi) by simp [DY.Trace.at?, hi]] at hp
      cases hproj : (TraceEntryHas.proj (t'.at i hi) : Option (DY.ProtocolEvent.ExecEntryT E)) with
      | none => rw [hproj] at hp; cases hp
      | some ev => rw [hproj] at hp; dsimp only at hp; rw [hnew i hi (Nat.le_of_not_lt hlt) ev hproj] at hp; cases hp
  · exact ⟨i, Nat.lt_of_lt_of_le hi (Trace.length_le _ _ hle),
      by rwa [getEventAt_eq_1, at?_eq_of_le_lt hle hi, ← getEventAt_eq_1]⟩

private theorem opkUsedB_eq_of_appendsOnlyEnv {t t' : ExecTrace} (h : AppendsOnlyEnv t t')
    (b : Participant) (opk : DY.Bytes) : opkUsedB t' b opk = opkUsedB t b opk :=
  anyEventOnTrace_eq_of_appendsOnly h.1 _ fun i hi hge ev hproj => by
    have hno := ((h.2 i hi hge).2.2.1 ev hproj).2.1
    cases hev : ev.ev with
    | OPKUsed b' o => exact False.elim (hno b' o hev)
    | _ => rfl

private theorem bobDone_filterMap_back {t t' : ExecTrace} (h : AppendsOnlyEnv t t') {α : Type}
    (f : Option PQXDHEvent → Option α) (hf0 : f none = none)
    (hf : ∀ ev, (∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) → f (some ev) = none)
    {x : α} (hx : x ∈ (List.range t'.length).filterMap fun i => f (t'.getEventAt PQXDHEvent i)) :
    x ∈ (List.range t.length).filterMap fun i => f (t.getEventAt PQXDHEvent i) := by
  obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hx
  have hi := List.mem_range.mp hi_mem
  by_cases hlt : i < t.length
  · refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hlt, ?_⟩
    rwa [getEventAt_eq_1, at?_eq_of_le_lt h.1 hlt, ← getEventAt_eq_1] at hi_eq
  · rw [getEventAt_eq_1,
      show (t'.at? i : Option PqEvE) = TraceEntryHas.proj (t'.at i hi) by simp [DY.Trace.at?, hi]] at hi_eq
    cases hproj : (TraceEntryHas.proj (t'.at i hi) : Option PqEvE) with
    | none => rw [hproj] at hi_eq; dsimp only at hi_eq; rw [hf0] at hi_eq; cases hi_eq
    | some ev =>
      rw [hproj] at hi_eq; dsimp only at hi_eq
      rw [hf ev.ev ((h.2 i hi (Nat.le_of_not_lt hlt)).2.2.1 ev hproj).1] at hi_eq; cases hi_eq

private theorem bobDoneLrBaseKeysKg_back {t t' : ExecTrace} (h : AppendsOnlyEnv t t') {ek : DY.Bytes}
    (hx : ek ∈ bobDoneLrBaseKeysKg t') : ek ∈ bobDoneLrBaseKeysKg t :=
  bobDone_filterMap_back h
    (fun | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) => if pqpk = kemPk (randTerm 16 64) then some ek else none | _ => none)
    rfl (fun ev hnb => by cases ev with | BobDone b a ikB ikA spk pqpk opk ek ct keys => exact absurd rfl (hnb b a ikB ikA spk pqpk opk ek ct keys) | _ => rfl) hx

private theorem bobDonePqPksKg_back {t t' : ExecTrace} (h : AppendsOnlyEnv t t') {pqpk : DY.Bytes}
    (hx : pqpk ∈ bobDonePqPksKg t') : pqpk ∈ bobDonePqPksKg t :=
  bobDone_filterMap_back h
    (fun | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk | _ => none)
    rfl (fun ev hnb => by cases ev with | BobDone b a ikB ikA spk pqpk opk ek ct keys => exact absurd rfl (hnb b a ikB ikA spk pqpk opk ek ct keys) | _ => rfl) hx

private theorem getMessageSentAt_of_le {t t' : ExecTrace} (hle : t ≤ t') {i : Nat} {m : DY.Bytes}
    (h : t.getMessageSentAt i = some m) : t'.getMessageSentAt i = some m := by
  rw [getMessageSentAt_eq_1] at h ⊢
  cases hat : (t.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some _ => rw [hat] at h; rw [at?_some_of_le hle hat]; exact h

private theorem filterMap_findSome?_eq {α β γ : Type} (l : List α) (g₁ g₂ : α → Option β)
    (f : β → Option γ) (heq : ∀ a ∈ l, (g₁ a).bind f = (g₂ a).bind f) :
    (l.filterMap g₁).findSome? f = (l.filterMap g₂).findSome? f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hhead := heq a (List.mem_cons_self ..)
    have htl := ih fun x hx => heq x (List.mem_cons_of_mem _ hx)
    cases hg1 : g₁ a <;> cases hg2 : g₂ a <;> simp_all [List.findSome?_cons]

private theorem pendingPreKey_eq_of_appendsOnlyEnv {t t' : ExecTrace} (h : AppendsOnlyEnv t t')
    (stateIdx : Nat) : pendingPreKey t' stateIdx = pendingPreKey t stateIdx := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [at?_stE_eq_of_appendsOnlyEnv h stateIdx]
  cases hat : (t.at? stateIdx : Option TrStE) with
  | none => rfl
  | some ls =>
    dsimp only [Option.map_some]
    have hidx_lt : stateIdx < t.length := lt_length_of_at?_some hat
    have hdec : sessionHasDecrypted t' (ls.st.state.sessionInfo ls.st.participant) stateIdx =
        sessionHasDecrypted t (ls.st.state.sessionInfo ls.st.participant) stateIdx := by
      unfold sessionHasDecrypted; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
      constructor <;> · rintro ⟨j, hj, hm⟩; refine ⟨j, hj, ?_⟩
                        have heq := at?_eq_of_le_lt (E := TrEvE) h.1 (Nat.lt_trans hj hidx_lt)
                        first | rwa [getEventAt_eq_1, heq, ← getEventAt_eq_1] at hm
                              | rwa [getEventAt_eq_1, ← heq, ← getEventAt_eq_1] at hm
    rw [hdec]; split
    · rfl
    · unfold sessionHandshakeEvents
      rw [show List.range t'.length = List.range t.length ++ (List.range (t'.length - t.length)).map (t.length + ·) by
            rw [← List.range_add, Nat.add_sub_of_le (Trace.length_le _ _ h.1)],
          List.filterMap_append,
          (List.filterMap_eq_nil_iff (l := (List.range (t'.length - t.length)).map (t.length + ·))).mpr (fun i hi => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
            have hilt : t.length + k < t'.length := by have := List.mem_range.mp hk; omega
            have hat_c : (t'.at? (t.length + k) : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = none := by
              simp [DY.Trace.at?, hilt, (h.2 _ hilt (Nat.le_add_right _ _)).2.2.2]
            simp [getEventAt_eq_1, hat_c]), List.append_nil]
      refine filterMap_findSome?_eq (List.range t.length) _ _ _ fun i hi => ?_
      rw [show t'.getEventAt ComposedEvent i = t.getEventAt ComposedEvent i by
        simp [getEventAt_eq_1, at?_eq_of_le_lt h.1 (List.mem_range.mp hi)]]
      cases t.getEventAt ComposedEvent i with
      | none => rfl
      | some ce =>
        cases ce with | HandshakeSession s d =>
        dsimp only; split
        · by_cases hd : d < t.length
          · simp [getEventAt_eq_1, at?_eq_of_le_lt h.1 hd]
          · rw [show t.getEventAt PQXDHEvent d = none by simp [getEventAt_eq_1, DY.Trace.at?, hd]]
            by_cases hd' : d < t'.length
            · rw [getEventAt_eq_1, show (t'.at? d : Option PqEvE) = TraceEntryHas.proj (t'.at d hd') by simp [DY.Trace.at?, hd']]
              cases hproj : (TraceEntryHas.proj (t'.at d hd') : Option PqEvE) with
              | none => rfl
              | some ev =>
                have hna := ((h.2 d hd' (Nat.le_of_not_lt hd)).2.2.1 ev hproj).2.2
                cases hev : ev.ev with
                | AliceDone a b ikA ikB spk pqpk opk ek ct keys => exact absurd hev (hna a b ikA ikB spk pqpk opk ek ct keys)
                | _ => simp [hev]
            · simp [getEventAt_eq_1, DY.Trace.at?, hd']
        · rfl

/-- `sessionBaseKeys` is monotone along any trace extension `t ≤ t'`. -/
theorem mem_sessionBaseKeys_of_le {t t' : ExecTrace} (hle : t ≤ t') {stateIdx : Nat}
    {ek : DY.Bytes} (h : ek ∈ sessionBaseKeys t stateIdx) : ek ∈ sessionBaseKeys t' stateIdx := by
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt at h ⊢
  cases hat : (t.at? stateIdx : Option TrStE) with
  | none => rw [hat] at h; cases h
  | some ls =>
    rw [hat] at h; rw [at?_some_of_le hle hat]
    obtain ⟨ev, hev_mem, hev_eq⟩ := List.mem_filterMap.mp h
    refine List.mem_filterMap.mpr ⟨ev, ?_, hev_eq⟩
    unfold sessionHandshakeEvents at hev_mem ⊢
    obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hev_mem
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hi_mem) (Trace.length_le _ _ hle)), ?_⟩
    rw [getEventAt_eq_1] at hi_eq ⊢
    cases hc : (t.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) with
    | none => rw [hc] at hi_eq; cases hi_eq
    | some ce =>
      rw [hc] at hi_eq; rw [at?_some_of_le hle hc]; rcases ce with ⟨⟨s, d⟩⟩; dsimp only at hi_eq ⊢
      split at hi_eq
      · rename_i heqs; simp only [heqs, ↓reduceIte]; rw [getEventAt_eq_1] at hi_eq ⊢
        cases hpq : (t.at? d : Option PqEvE) with
        | none => rw [hpq] at hi_eq; cases hi_eq
        | some pe => rw [hpq] at hi_eq; rw [at?_some_of_le hle hpq]; exact hi_eq
      · cases hi_eq

/-- Every `ek ∈ sessionBaseKeys tr stateIdx` is recorded by some `BobDone` event in `bobDoneBaseKeysKg tr`. -/
theorem mem_bobDoneBaseKeysKg_of_sessionBaseKeys {tr : ExecTrace} {stateIdx : Nat}
    {ek : DY.Bytes} (h : ek ∈ sessionBaseKeys tr stateIdx) : ek ∈ bobDoneBaseKeysKg tr := by
  unfold sessionBaseKeys at h
  cases hls : tr.getLocalStateAt TRState stateIdx with
  | none => rw [hls] at h; cases h
  | some ls =>
    rw [hls] at h; dsimp only at h
    obtain ⟨ev, hev_mem, hev_eq⟩ := List.mem_filterMap.mp h
    unfold sessionHandshakeEvents at hev_mem
    obtain ⟨i, _, hi_eq⟩ := List.mem_filterMap.mp hev_mem
    cases hce : tr.getEventAt ComposedEvent i with
    | none => rw [hce] at hi_eq; cases hi_eq
    | some ce =>
      rw [hce] at hi_eq; cases ce with | HandshakeSession s d =>
      dsimp only at hi_eq; split at hi_eq
      · have hd_lt : d < tr.length := by
          rw [getEventAt_eq_1] at hi_eq
          cases hat : (tr.at? d : Option PqEvE) with | none => rw [hat] at hi_eq; cases hi_eq | some _ => exact lt_length_of_at?_some hat
        exact List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt, by rw [hi_eq]; cases ev <;> simp_all⟩
      · cases hi_eq

private theorem mem_availableStatesKeygen_of_appendsOnlyEnv {ks : KeygenSetup} {t t' : ExecTrace}
    (hle0 : setupTraceN ks ≤ t) (h : AppendsOnlyEnv t t') {st : TRState}
    (hst : st ∈ availableStatesKeygen ks t') : st ∈ availableStatesKeygen ks t := by
  unfold availableStatesKeygen storedStatesN DY.ExecTrace.getLocalStateAt at hst ⊢
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hls
  have hi_bounds : (setupTraceN ks).length ≤ i ∧ i < t'.length := by
    unfold newIndices at hi_mem; rw [List.mem_range'_1] at hi_mem
    have hle' := Trace.length_le _ _ (Trace.le_trans _ _ _ hle0 h.1)
    exact ⟨hi_mem.1, by omega⟩
  rw [at?_stE_eq_of_appendsOnlyEnv h i] at hi_eq
  have hi_lt : i < t.length := by
    cases hat : (t.at? i : Option TrStE) with
    | none => rw [hat] at hi_eq; cases hi_eq
    | some _ => exact lt_length_of_at?_some hat
  refine List.mem_map.mpr ⟨ls, List.mem_filterMap.mpr ⟨i, ?_, hi_eq⟩, rfl⟩
  unfold newIndices; rw [List.mem_range'_1]
  have hle_t := Trace.length_le _ _ hle0
  exact ⟨hi_bounds.1, by omega⟩

/-- Every `AppendsOnlyEnv` extension preserves the entire `StepInvAtKg` bundle unchanged. -/
theorem stepInvAtKg_of_appendsOnlyEnv {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss ss' : List Step}
    {t : CliTurnKg} {evs evs' : List CliEventKg} {accepted : List HwBytes}
    (h : AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks ss'))
    (hids : finalInitIdsKg evs' = finalInitIdsKg evs)
    (hi : StepInvAtKg interp ks S g ss t evs accepted) :
    StepInvAtKg interp ks S g ss' t evs' accepted := by
  let tr := runTraceN ks ss; let tr' := runTraceN ks ss'
  have hExp := AppendsOnlyEnv.toAppendsOnlyExposure h
  have hget_back : ∀ p idx st, ((getLocalState p idx : Traceful TRState).run tr').1 = some st →
      ((getLocalState p idx : Traceful TRState).run tr).1 = some st := fun p idx st hget => by
    rw [getLocalState_fst, ← at?_stE_eq_of_appendsOnlyEnv h, ← getLocalState_fst]; exact hget
  have hcurr_back : ∀ idx, isCurrentSnapshot tr' idx = true → isCurrentSnapshot tr idx = true :=
    fun idx hc => (isCurrentSnapshot_of_appendsOnlyExposure hExp idx).symm.trans hc
  have hle0 := runSteps_le ss (setupTraceN ks)
  refine
    { recInv := fun p b hb => ⟨(hi.recInv p b hb).1, ?_⟩
      recCanon := fun p b hb => ?_, pkTrack := ?_
      bobBaseKey := fun rr hrr idx st hget hcurr =>
        let ⟨ek, hek, heq⟩ := hi.bobBaseKey rr hrr idx st (hget_back _ _ _ hget) (hcurr_back _ hcurr)
        ⟨ek, mem_sessionBaseKeys_of_le h.1 hek, heq⟩
      nsBound := fun p idx st hget => hi.nsBound p idx st (hget_back _ _ _ hget)
      chist := ⟨fun st hst => hi.chist.1 st (mem_availableStatesKeygen_of_appendsOnlyEnv hle0 h hst),
        fun st hst => hi.chist.2.1 st (mem_availableStatesKeygen_of_appendsOnlyEnv hle0 h hst), ?_,
        fun st hst => hi.chist.2.2.2 st (mem_availableStatesKeygen_of_appendsOnlyEnv hle0 h hst)⟩
      roles := fun p st i hat => hi.roles p st i (by rwa [at?_stE_eq_of_appendsOnlyEnv h i] at hat) }
  · obtain ⟨rec, st, idx, hb', hget, hcurr, hsr, hkeys, hks, hnd⟩ := (hi.recInv p b hb).2
    refine ⟨rec, st, idx, hb', by rw [getLocalState_fst_of_appendsOnlyExposure hExp]; exact hget,
      by rw [isCurrentSnapshot_of_appendsOnlyExposure hExp]; exact hcurr, hsr, ?_, hks, hnd⟩
    intro c hc k hk
    obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hkeys c hc k hk
    have htr_ev : ∀ q : TREvent → Bool, (∀ ev, IsTrExposureEvKg ev → q ev = false) →
        anyEventOnTrace TREvent tr' q = anyEventOnTrace TREvent tr q :=
      fun q hq => anyEventOnTrace_eq_of_appendsOnly h.1 q fun i hi' hge ev hproj =>
        hq ev.ev ((h.2 i hi' hge).2.1 ev hproj)
    refine ⟨pk, rIdx, srcIdx, skIdx, seed,
      by rw [EventLoggedAt_eq_1] at hlog ⊢; exact at?_some_of_le h.1 hlog,
      by rw [skippedKeyUsedB, htr_ev _ (fun ev hev => by cases ev <;> first | rfl | exact False.elim hev)]; exact hsu,
      by rw [receiverKeyUsedB, htr_ev _ (fun ev hev => by cases ev <;> first | rfl | exact False.elim hev)]; exact hru,
      hgam, hsrk, hfind⟩
  · rw [hids]
    rcases hi.recCanon p b hb with ⟨h1, hppk⟩ | ⟨hpa, h2⟩ | h3
    · exact Or.inl ⟨h1, fun st idx hget hcurr => by
        rw [pendingPreKey_eq_of_appendsOnlyEnv h]; exact hppk st idx (hget_back _ _ _ hget) (hcurr_back _ hcurr)⟩
    · obtain ⟨sess, sc, rem, items, kpk, st, idx, ekIdx, ctIdx, ek, ct,
        h1, h2, h3, hget, hcurr, hinit, hpeer, hek, hct, hppk, rest⟩ := h2
      exact Or.inr (Or.inl ⟨hpa, sess, sc, rem, items, kpk, st, idx, ekIdx, ctIdx, ek, ct, h1, h2, h3,
        by rw [getLocalState_fst_of_appendsOnlyExposure hExp]; exact hget,
        by rw [isCurrentSnapshot_of_appendsOnlyExposure hExp]; exact hcurr, hinit, hpeer,
        getMessageSentAt_of_le h.1 hek, getMessageSentAt_of_le h.1 hct,
        by rw [pendingPreKey_eq_of_appendsOnlyEnv h]; exact hppk, rest⟩)
    · exact Or.inr (Or.inr h3)
  · exact
      { lr_baseKeys_iff := fun bk =>
          ⟨fun hbk => let ⟨ek, hek, hbe⟩ := (hi.pkTrack.lr_baseKeys_iff bk).mp hbk
             ⟨ek, by
               unfold bobDoneLrBaseKeysKg at hek ⊢
               obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hek; have hi' := List.mem_range.mp hi_mem
               refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_of_lt_of_le hi' (Trace.length_le _ _ h.1)), ?_⟩
               rwa [getEventAt_eq_1, at?_eq_of_le_lt h.1 hi', ← getEventAt_eq_1], hbe⟩,
           fun ⟨ek, hek, hbe⟩ => (hi.pkTrack.lr_baseKeys_iff bk).mpr ⟨ek, bobDoneLrBaseKeysKg_back h hek, hbe⟩⟩
        ot_kyber_fresh_of_unused := fun stB hB kidx hkidx hsome hmem =>
          hi.pkTrack.ot_kyber_fresh_of_unused stB hB kidx hkidx hsome (bobDonePqPksKg_back h hmem)
        bob_opk_unused_of_present := fun stB hB oidx hoidx hsome => by
          rw [opkUsedB_eq_of_appendsOnlyEnv h]; exact hi.pkTrack.bob_opk_unused_of_present stB hB oidx hoidx hsome
        alice_opk_unused := fun opk => by rw [opkUsedB_eq_of_appendsOnlyEnv h]; exact hi.pkTrack.alice_opk_unused opk }
  · intro s pk n seed rIdx src i p₀ st₀ c₀ hlog hat hrc c hcmem
    rw [at?_stE_eq_of_appendsOnlyEnv h src] at hat
    have hlog0 : tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i := by
      rw [EventLoggedAt_eq_1] at hlog ⊢; have hi' : i < tr'.length := lt_length_of_at?_some hlog
      by_cases hi₀ : i < tr.length
      · rwa [at?_eq_of_le_lt h.1 hi₀] at hlog
      · rw [show (tr'.at? i : Option TrEvE) = TraceEntryHas.proj (tr'.at i hi') by simp [DY.Trace.at?, hi']] at hlog
        cases (h.2 i hi' (Nat.le_of_not_lt hi₀)).2.1 _ hlog
    exact hi.chist.2.2.1 s pk n seed rIdx src i p₀ st₀ c₀ hlog0 hat hrc c hcmem

/-! ### Monadic `AppendsOnlyEnv` Algebra via `DyWP.CompStepWP` -/

private theorem aenv_net {t₀ tr : ExecTrace} (m : DY.Bytes) (h : AppendsOnlyEnv t₀ tr) :
    AppendsOnlyEnv t₀ (tr.append (NetE m)) :=
  h.trans (appendsOnlyEnv_of_entry tr (NetE m) ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩)

private theorem aenv_pqEv {t₀ tr : ExecTrace} {ev : PQXDHEvent} (h : AppendsOnlyEnv t₀ tr)
    (hok : match ev with | .BobDone .. | .OPKUsed .. | .AliceDone .. => False | _ => True) :
    AppendsOnlyEnv t₀ (tr.append (PQEvE ev)) :=
  h.trans (appendsOnlyEnv_of_entry tr (PQEvE ev) ⟨rfl, (fun _ h => by cases h),
    fun _ h => by
      rw [TraceEntryHas.inj_proj_eq] at h; cases h
      cases ev <;> first | exact False.elim hok | exact ⟨by rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩⟩,
    rfl⟩)

private theorem aenv_trExp {t₀ tr : ExecTrace} {ev : TREvent} (h : AppendsOnlyEnv t₀ tr)
    (hev : IsTrExposureEvKg ev) : AppendsOnlyEnv t₀ (tr.append (TREvE ev)) :=
  h.trans (appendsOnlyEnv_of_entry tr (TREvE ev)
    ⟨rfl, fun _ h => by rw [TraceEntryHas.inj_proj_eq] at h; cases h; exact hev, (fun _ h => by cases h), rfl⟩)

/-- Every invisible step list (`Step.network` only) satisfies `AppendsOnlyEnv`. -/
theorem appendsOnlyEnv_of_all_invisible : ∀ (pre : List Step) (tr : ExecTrace),
    (∀ s ∈ pre, s.cls = .invisible) → AppendsOnlyEnv tr (runSteps pre tr)
  | [], tr, _ => AppendsOnlyEnv.refl tr
  | s :: pre, tr, hinv => by
    have hs : s.cls = .invisible := hinv s (List.mem_cons_self ..)
    have hstep : AppendsOnlyEnv tr (s.next tr) := by
      cases s with
      | network msg =>
        unfold Step.next Step.toInput
        rw [stepIn_next DY.Network.reachability msg tr]
        exact preserves_sendMessage (fun _ m h => aenv_net m h) msg tr (.refl tr)
      | _ => cases hs
    exact hstep.trans (appendsOnlyEnv_of_all_invisible pre (s.next tr)
      fun x hx => hinv x (List.mem_cons_of_mem _ hx))

private theorem aenv_of_step {tr : ExecTrace} {s : Step} (c : ReachabilityConfig)
    [ReachabilityConfig.HasStep c reachability] (x : c.Input)
    (h : s.toInput = stepIn c x) (hp : Preserves (AppendsOnlyEnv tr) (c.step x).2) :
    AppendsOnlyEnv tr (s.next tr) := by
  unfold Step.next; rw [h, stepIn_next c x tr]; exact hp tr (.refl tr)

/-- Every step matching an `EnvEvent` via `EnvMatchesKeygen` satisfies `AppendsOnlyEnv`. -/
theorem appendsOnlyEnv_of_envMatchesKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {s : Step} {e : EnvEvent} {v : List VisEntry}
    (hem : EnvMatchesKeygen interp kemKeyGen ks S g tr s e v) : AppendsOnlyEnv tr (s.next tr) := by
  have hnet : ∀ t m, AppendsOnlyEnv tr t → AppendsOnlyEnv tr (t.append (NetE m)) := fun _ m => aenv_net m
  let hlogSend {ev : TREvent} (m : DY.Bytes) (hev : IsTrExposureEvKg ev := by trivial) :
      Preserves (AppendsOnlyEnv tr) (DY.ProtocolEvent.logEvent ev >>= fun _ => DY.Network.sendMessage m) :=
    Preserves.bind (preserves_logEvent_tr fun _ h => aenv_trExp h hev) fun _ => preserves_sendMessage hnet m
  open DY.Libsignal.TripleRatchet DY.Libsignal.PQXDH in
  cases e with
  | leak _ _ =>
    obtain ⟨_, hleak, _⟩ := hem
    cases s with
    | exposeKey me stH kc =>
      refine aenv_of_step exposeKey.reachability (me, stH, kc) rfl ?_
      dsimp only [exposeKey.reachability, ReachabilityConfig.make]; unfold exposeKey
      refine Preserves.bind (Preserves.getLocalState_tr me stH) fun st => ?_
      cases kc with
      | ckr pk => dsimp only; split; exact hlogSend _; exact Preserves.failure
      | rk | cks | dhs => exact hlogSend _
    | exposeSpqr me stH =>
      refine aenv_of_step exposeSpqr.reachability (me, stH) rfl ?_
      dsimp only [exposeSpqr.reachability, ReachabilityConfig.make]; unfold exposeSpqr
      exact Preserves.bind (Preserves.getLocalState_tr me stH) fun _ => hlogSend _
    | exposeSkipped skIdx =>
      refine aenv_of_step exposeSkipped.reachability skIdx rfl ?_
      dsimp only [exposeSkipped.reachability, ReachabilityConfig.make]; unfold exposeSkipped
      refine Preserves.bind (Preserves.getEntry skIdx) fun ⟨ev⟩ => ?_
      cases ev with
      | SkippedKeyStored _ _ _ _ _ _ => exact Preserves.bind (Preserves.guardTrace _) fun _ => hlogSend _
      | _ => exact Preserves.failure
    | compromiseIK q stH =>
      exact aenv_of_step compromiseIK.reachability (q, stH) rfl (preserves_compromiseIK hnet (fun _ _ _ h => aenv_pqEv h trivial) q stH)
    | compromiseSPK b stH =>
      exact aenv_of_step compromiseSPK.reachability (b, stH) rfl (preserves_compromiseSPK hnet (fun _ _ _ h => aenv_pqEv h trivial) b stH)
    | compromisePQSPK b stH =>
      exact aenv_of_step compromisePQSPK.reachability (b, stH) rfl (preserves_compromisePQSPK hnet (fun _ _ _ h => aenv_pqEv h trivial) b stH)
    | compromiseOPK b stH =>
      exact aenv_of_step compromiseOPK.reachability (b, stH) rfl (preserves_compromiseOPK hnet (fun _ _ _ h => aenv_pqEv h trivial) b stH)
    | _ => exact False.elim hleak
  | breakDH =>
    obtain ⟨rfl, _⟩ := hem; exact aenv_of_step breakDH.reachability () rfl (preserves_breakDH (fun _ h => aenv_pqEv h trivial))
  | breakKEM =>
    obtain ⟨rfl, _⟩ := hem; exact aenv_of_step breakKEM.reachability () rfl (preserves_breakKEM (fun _ h => aenv_pqEv h trivial))
  | invertDH _ _ =>
    obtain ⟨h, rfl, _⟩ := hem
    exact aenv_of_step invertDH.reachability h rfl (preserves_invertDH hnet h)
  | invertKEM _ _ =>
    obtain ⟨h, rfl, _⟩ := hem
    exact aenv_of_step invertKEM.reachability h rfl (preserves_invertKEM hnet h)
  | registerCorrupt _ _ => exact False.elim hem

private theorem matchesEventsKeygen_snoc_nonParty_split {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {e : CliEventKg}
    (hnon : ∀ ev, e = .run ev → RunRejectedKg ev)
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [e]))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [e])) :
    ∃ ss₁ vis₁, ExplainsKeygen interp kemKeyGen ks kb S g ss₁ vis₁ evs ∧
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss₁ evs ∧
      AppendsOnlyEnv (runTraceN ks ss₁) (runTraceN ks ss) := by
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs [e] hE.2.2.2.2
  obtain ⟨hE₁, hnrc₁⟩ := explainsKeygen_prefix_of_split hE hnrc hm₁
  refine ⟨ss₁, vis₁, hE₁, hnrc₁, ?_⟩
  cases hm₂ with
  | env hpre hem hrest =>
    obtain ⟨htail, _⟩ := matchesEventsAtKeygen_nil_inv hrest
    unfold runTraceN; rw [runSteps_append, runSteps_append, runSteps]
    exact ((appendsOnlyEnv_of_all_invisible _ _ hpre).trans
      (appendsOnlyEnv_of_envMatchesKeygen hem)).trans (appendsOnlyEnv_of_all_invisible _ _ htail)
  | clear hrest =>
    obtain ⟨hinv, _⟩ := matchesEventsAtKeygen_nil_inv hrest
    unfold runTraceN; rw [runSteps_append]; exact appendsOnlyEnv_of_all_invisible _ _ hinv
  | run0 hpre _ hrest =>
    obtain ⟨htail, _⟩ := matchesEventsAtKeygen_nil_inv hrest
    unfold runTraceN; rw [runSteps_append]
    exact appendsOnlyEnv_of_all_invisible _ _ fun x hx =>
      (List.mem_append.mp hx).elim (hpre x) (htail x)
  | run1 _ hrm _ =>
    obtain ⟨out, hex⟩ := hrm.2.2.2.2.2.1
    exact False.elim (hnon _ rfl out hex)

/-- Clean split of any explanation of `evs ++ [.run ev]` for an exit-0 run. -/
theorem matchesEventsKeygen_snoc_run1_split {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {ev : RunEvent}
    {out : HwBytes} (hex : ev.exit = some (0, out))
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.run ev]))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.run ev])) :
    ∃ ss₁ pre s tail vis₁ vis₂,
      ss = ss₁ ++ pre ++ s :: tail ∧ vis = vis₁ ++ vis₂ ∧
      ExplainsKeygen interp kemKeyGen ks kb S g ss₁ vis₁ evs ∧
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss₁ evs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧ (∀ x ∈ tail, x.cls = .invisible) ∧
      RunMatchesKeygen interp kemKeyGen ks S g (runTraceN ks (ss₁ ++ pre)) s ev vis₂
        (finalInitIdsKg evs) (activeBobBaseKeyKg ks evs) := by
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ :=
    matchesEventsAtKeygen_append_split evs [.run ev] hE.2.2.2.2
  obtain ⟨hE₁, hnrc₁⟩ := explainsKeygen_prefix_of_split hE hnrc hm₁
  cases hm₂ with
  | run0 _ hrej _ => exact False.elim (hrej out hex)
  | run1 hpre hrm hrest =>
    rename_i pre s ss_tail v vis_tail
    obtain ⟨htail, rfl⟩ := matchesEventsAtKeygen_nil_inv hrest
    exact ⟨ss₁, pre, s, ss_tail, vis₁, v, by simp [List.append_assoc], by simp, hE₁, hnrc₁, hpre, htail,
      by simpa only [runTraceN, runSteps_append, finalInitIdsKg, activeBobBaseKeyKg] using hrm⟩

private theorem appendsOnlyEnv_setupTraceN (ks : KeygenSetup) : AppendsOnlyEnv Trace.nil (setupTraceN ks) := by
  have hnet : ∀ t m, AppendsOnlyEnv Trace.nil t → AppendsOnlyEnv Trace.nil (t.append (NetE m)) := fun _ m => aenv_net m
  have hrnd : ∀ t n, AppendsOnlyEnv Trace.nil t → AppendsOnlyEnv Trace.nil (t.append (RndE n)) := fun _ n h =>
    h.trans (appendsOnlyEnv_of_entry _ (RndE n) ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩)
  have hst : ∀ t p st, AppendsOnlyEnv Trace.nil t → AppendsOnlyEnv Trace.nil (t.append (PQStE p st)) := fun _ p st h =>
    h.trans (appendsOnlyEnv_of_entry _ (PQStE p st) ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩)
  have hreg : ∀ p, Preserves (AppendsOnlyEnv Trace.nil) (DY.Libsignal.PQXDH.registerIdentity p) := fun p =>
    preserves_registerIdentity hnet hrnd (fun _ _ _ _ h => aenv_pqEv h trivial) (fun _ p _ => hst _ p _) p
  have hspk : ∀ p hId, Preserves (AppendsOnlyEnv Trace.nil) (DY.Libsignal.PQXDH.genSignedPrekey p hId) := fun p hId =>
    preserves_genSignedPrekey hnet hrnd (fun _ _ _ h => aenv_pqEv h trivial) (fun _ p _ => hst _ p _) p hId
  have hpq : ∀ p hId, Preserves (AppendsOnlyEnv Trace.nil) (DY.Libsignal.PQXDH.genPQPrekey p hId) := fun p hId =>
    preserves_genPQPrekey hnet hrnd (fun _ _ _ h => aenv_pqEv h trivial) (fun _ p _ => hst _ p _) p hId
  have hopk : ∀ p, Preserves (AppendsOnlyEnv Trace.nil) (DY.Libsignal.PQXDH.genOneTimePrekey p) := fun p =>
    preserves_genOneTimePrekey hnet hrnd (fun _ _ _ h => aenv_pqEv h trivial) (fun _ p _ => hst _ p _) p
  have hpairs : ∀ p hId n, Preserves (AppendsOnlyEnv Trace.nil) (genPrekeyPairs p hId n) := fun p hId n => by
    induction n with
    | zero => exact Preserves.pure ()
    | succ n ih => exact Preserves.bind ih fun _ => Preserves.bind (hopk p) fun _ => Preserves.bind (hpq p hId) fun _ => Preserves.pure ()
  exact (Preserves.bind (hreg _) fun _ => Preserves.bind (hreg _) fun _ => Preserves.bind (hspk _ _) fun _ =>
    Preserves.bind (hpq _ _) fun _ => Preserves.bind (hpairs _ _ _) fun _ => Preserves.bind (hspk _ _) fun _ =>
    Preserves.bind (hpq _ _) fun _ => hpairs _ _ _) Trace.nil (.refl Trace.nil)

/-! ## 5. Universal Break / Invert Step Extensions (`0 ≤ nA, nB ≤ 100`) -/

private theorem getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some (NetE b)) :
    tr.getMessageSentAt i = some b := by
  simp only [getMessageSentAt_eq_1, h]

private theorem pqEventB_mono {t T : ExecTrace} {p : PQXDHEvent → Bool} (hle : t ≤ T)
    (h : anyEventOnTrace PQXDHEvent t p = true) : anyEventOnTrace PQXDHEvent T p = true := by
  unfold anyEventOnTrace at h ⊢
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h; rw [getEventAt_eq_1] at hi
  cases hat : (t.at? i : Option PqEvE) with
  | none => rw [hat] at hi; cases hi
  | some _ =>
    rw [hat] at hi; have hatT := at?_some_of_le hle hat
    refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr (lt_length_of_at?_some hatT), ?_⟩
    rw [getEventAt_eq_1, hatT]; exact hi

private theorem next_network_kg (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (NetE msg) := by
  unfold Step.next Step.toInput
  rw [stepIn_next DY.Network.reachability msg tr]
  dsimp only [DY.Network.reachability]
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]

private theorem brokenEvent_of_matchesEventsKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (envEv : EnvEvent) (p : PQXDHEvent → Bool)
    (hstep : ∀ t s v, EnvMatchesKeygen interp kemKeyGen ks S g t s envEv v →
      anyEventOnTrace PQXDHEvent (s.next t) p = true)
    (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hmem : CliEventKg.env envEv ∈ evs) : anyEventOnTrace PQXDHEvent (runSteps ss tr) p = true := by
  induction hme with
  | nil _ => cases hmem
  | run1 _ _ _ ih =>
    exact (List.mem_cons.mp hmem).elim (fun h => nomatch h) fun h => by
      simpa only [runSteps_append, runSteps] using ih h
  | run0 _ _ _ ih =>
    exact (List.mem_cons.mp hmem).elim (fun h => nomatch h) fun h => by
      simpa only [runSteps_append] using ih h
  | @env _ _ tr₀ pre s ss' _ _ _ _ _ hem _ ih =>
    rcases List.mem_cons.mp hmem with h | h
    · injection h with hev; subst hev
      simpa only [runSteps_append, runSteps] using
        pqEventB_mono (runSteps_le ss' (s.next (runSteps pre tr₀))) (hstep _ _ _ hem)
    · simpa only [runSteps_append, runSteps] using ih h
  | clear _ ih => exact (List.mem_cons.mp hmem).elim (fun h => nomatch h) ih

private theorem brokenEvent_at_snoc (t : ExecTrace) (ev : PQXDHEvent) (p : PQXDHEvent → Bool)
    (hp : p ev = true) : anyEventOnTrace PQXDHEvent (t.append (EvE ev)) p = true := by
  unfold anyEventOnTrace
  have hat := at?_append_self t (EvE ev)
  exact List.any_eq_true.mpr ⟨t.length, List.mem_range.mpr (lt_length_of_at?_some hat),
    by rw [getEventAt_eq_1, hat]; exact hp⟩

private theorem lastSent_append_net (tr : ExecTrace) (msg : DY.Bytes) :
    lastSent tr (tr.append (NetE msg)) = some msg := by
  unfold lastSent
  have hlen : (tr.append (NetE msg)).length = tr.length + 1 := by simp [append_eq_1, length_eq_2]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h), hlen, Nat.add_sub_cancel]
  exact getMessageSentAt_of_at? (at?_append_self tr (NetE msg))

private theorem runs_receiveMessage {tr : ExecTrace} {i : Nat} {msg : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some (NetE msg)) :
    Runs (DY.Network.receiveMessage i) tr msg tr :=
  ⟨by simp [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, h],
   by simp [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, h]⟩

private theorem step_ok_next_of_runs {s : Step} {c : ReachabilityConfig} [ReachabilityConfig.HasStep c reachability]
    {x : c.Input} {tr tr' : ExecTrace} {v} (hto : s.toInput = stepIn c x) (hrun : Runs (c.step x).2 tr v tr') :
    s.ok tr = true ∧ s.next tr = tr' :=
  ⟨by unfold Step.ok; rw [hto, stepIn_ok, hrun.1]; rfl, by unfold Step.next; rw [hto, stepIn_next]; exact hrun.2⟩

private theorem step_invertKEM_ok_and_next {tr : ExecTrace} {pkIdx : Nat} {sk : DY.Bytes}
    (hbr : brokenKEMB tr = true) (hpk : (tr.at? pkIdx : Option DY.Network.ExecEntryT) = some (NetE (kemPk sk))) :
    (Step.invertKEM pkIdx).ok tr = true ∧ (Step.invertKEM pkIdx).next tr = tr.append (NetE sk) := by
  have hsk : DY.PQKem.invertKemPublicKey (kemPk sk) = some sk := by simp [DY.PQKem.invertKemPublicKey, kemPk, DY.BytesView.view_pack]
  exact step_ok_next_of_runs (c := DY.Libsignal.PQXDH.invertKEM.reachability) (x := pkIdx) rfl <|
    Runs.bind (⟨by simp [guardTrace, Traceful.run_mk, hbr], by simp [guardTrace, Traceful.run_mk, hbr]⟩ :
      Runs (guardTrace brokenKEMB) tr () tr)
      (Runs.bind (runs_receiveMessage hpk)
        (Runs.bind (⟨by simp [liftM, monadLift, MonadLift.monadLift, hsk, Traceful.run_mk],
                     by simp [liftM, monadLift, MonadLift.monadLift, hsk, Traceful.run_mk]⟩ :
          Runs (liftM (DY.PQKem.invertKemPublicKey (kemPk sk))) tr sk tr) (Runs.sendMessage tr sk)))

private theorem step_invertDH_ok_and_next {tr : ExecTrace} {pkIdx : Nat} {sk : DY.Bytes}
    (hbr : brokenDHB tr = true) (hpk : (tr.at? pkIdx : Option DY.Network.ExecEntryT) = some (NetE (dhPk sk))) :
    (Step.invertDH pkIdx).ok tr = true ∧ (Step.invertDH pkIdx).next tr = tr.append (NetE sk) := by
  have hsk : DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key (dhPk sk)) = some sk := by
    have hnorm : DY.X25519.normalizeX25519Key (dhPk sk) = dhPk sk := by
      unfold DY.X25519.normalizeX25519Key; dsimp only [dhPk, DY.DiffieHellman.CanDH.dhPk]
      rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]
    rw [hnorm]; simp only [DY.Libsignal.PQXDH.extractDhSecretKey, dhPk, DY.BytesView.view_pack]
  exact step_ok_next_of_runs (c := DY.Libsignal.PQXDH.invertDH.reachability) (x := pkIdx) (v := tr.length) rfl <| by
    dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, ReachabilityConfig.make]
    unfold DY.Libsignal.PQXDH.invertDH
    refine Runs.bind (⟨by simp [guardTrace, Traceful.run_mk, hbr], by simp [guardTrace, Traceful.run_mk, hbr]⟩ :
      Runs (guardTrace brokenDHB) tr () tr) (Runs.bind (runs_receiveMessage hpk) ?_)
    rw [hsk]; exact Runs.sendMessage tr sk

local macro "ks_fresh_tac" : tactic => `(tactic| (
  unfold KeygenSetup.fresh; dsimp only
  repeat first
    | rw [ite_eq_right_iff.mpr fun h => by omega]
    | rw [ite_eq_left_iff.mpr fun h => by omega]
  try (congr 1; omega)))

private theorem ks_fresh_kem_bob_ot (ks : KeygenSetup) {idx : Nat} (hidx : idx < ks.nB) :
    ks.fresh (26 + 10 * idx) 64 = keygenOtKyberSeed ks.coinsB idx := by ks_fresh_tac
private theorem ks_fresh_kem_alice_lr (ks : KeygenSetup) :
    ks.fresh (22 + 10 * ks.nB + 6) 64 = keygenLrKyberSeed ks.coinsA := by ks_fresh_tac
private theorem ks_fresh_kem_alice_ot (ks : KeygenSetup) {idx : Nat} :
    ks.fresh (22 + 10 * ks.nB + 12 + 10 * idx + 4) 64 = keygenOtKyberSeed ks.coinsA idx := by ks_fresh_tac
private theorem ks_fresh_spk_alice (ks : KeygenSetup) :
    ks.fresh (22 + 10 * ks.nB) 32 = keygenSpkSec ks.coinsA := by ks_fresh_tac
private theorem ks_fresh_opk_bob (ks : KeygenSetup) {idx : Nat} (hidx : idx < ks.nB) :
    ks.fresh (22 + 10 * idx) 32 = keygenOpkSec ks.coinsB idx := by ks_fresh_tac
private theorem ks_fresh_opk_alice (ks : KeygenSetup) {idx : Nat} :
    ks.fresh (22 + 10 * ks.nB + 12 + 10 * idx) 32 = keygenOpkSec ks.coinsA idx := by ks_fresh_tac

private theorem vis_ne_rng_send_leak (ts : List DY.Bytes) (l : VisByteLayout) (a : Option Nat) :
    ∀ ve ∈ [({ kind := .leak, terms := ts, layout := l, anchor := a } : VisEntry)],
      ve.kind ≠ .rng ∧ ve.kind ≠ .send := fun _ hx => by
  rcases List.mem_singleton.mp hx with rfl; exact ⟨by simp, by simp⟩

section PrivateExplains

variable {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
  {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {g : Ghost}
  {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}

private theorem finish_invertKEM_at {pk sk seed : HwBytes} {netIdx ts : Nat}
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hbr : brokenKEMB (runSteps ss (setupTraceN ks)) = true)
    (hrnd : (setupTraceN ks).at? ts = some (RndE 64))
    (hnet : (setupTraceN ks).at? netIdx = some (NetE (kemPk (randTerm ts 64))))
    (hfresh : ks.fresh ts 64 = seed) (hpk_def : pk = (kyber1024KeyPair seed).1)
    (hsk_def : sk = kyberKey (kyber1024KeyPair seed).2) :
    ∃ s v, s.cls ≠ .party ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g
        (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.invertKEM pk sk)]) := by
  have hpk := at?_some_of_le (runSteps_le ss (setupTraceN ks)) hnet
  obtain ⟨hok, hnext⟩ := step_invertKEM_ok_and_next hbr hpk
  have hγ : gamma interp (realOpaqueSem interp) g (randTerm ts 64) = seed := by
    rw [gamma_randTerm_pos _ _ _ ts 64 (by decide), ghost_sigma_of_setup_rnd h hrnd, hfresh]
  exact ⟨.invertKEM netIdx, ⟨.leak, [randTerm ts 64], .leakPq true, none⟩, StepClass.noConfusion,
    explainsKeygen_snoc_env h
      (stepIn_preCond_of DY.Libsignal.PQXDH.invertKEM.reachability netIdx _ trivial)
      trivial rfl (vis_ne_rng_send_leak _ _ _)
      ⟨netIdx, rfl, hok,
       by unfold runTraceN
          rw [getMessageSentAt_of_at? hpk, Option.map_some, gamma_kemPk_kg, hγ,
              realOpaqueSem_kemPk_eq, hpk_def],
       by unfold invertEntryKg runTraceN; rw [hnext, lastSent_append_net]; rfl,
       _, rfl, rfl, randTerm ts 64, rfl, by rw [hγ, hsk_def]⟩⟩

private theorem explainsKeygen_snoc_breakInvert {e : EnvEvent} (hwf : KeygenSetupWF ks) (hbi : e.IsBreakInvert)
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs)
    (hinv : InvertsGuardedKeygen interp kyber1024KeyPair ks (evs ++ [.env e])) :
    ∃ ss' vis',
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss' vis' (evs ++ [.env e]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss' (evs ++ [.env e]) := by
  let R := ∃ ss' vis',
    ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss' vis' (evs ++ [.env e]) ∧
    ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss' (evs ++ [.env e])
  have hwrap : ∀ {ext vis'}, (∀ x ∈ ext, x.cls ≠ .party) →
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ ext) vis' (evs ++ [.env e]) → R :=
    fun hnp hE' => ⟨ss ++ _, _, hE', not_readCollisionKeygen_snoc_nonRun (fun _ h => nomatch h) hnrc hnp⟩
  have hbreak : ∀ (s : Step) (c : ReachabilityConfig) [ReachabilityConfig.HasStep c reachability] (x : c.Input),
      s.cls ≠ .party → s.toInput = stepIn c x → c.PreCond x (runTraceN ks ss) → s.LocalOk (runTraceN ks ss) →
      s.stateLoad? = none → EnvMatchesKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g (runTraceN ks ss) s e [] → R :=
    fun s c _ x hnp hto hpr hlok hnl hem =>
      hwrap (ext := [s]) (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hnp) <| by
        simpa only [List.append_nil] using explainsKeygen_snoc_env (s := s) (ev := e) (v := []) h
          (by unfold Step.PreCond; rw [hto]; exact stepIn_preCond_of c x _ hpr) hlok hnl (fun _ hx => nomatch hx) hem
  have hbr_of : ∀ (envEv : EnvEvent) (ev : PQXDHEvent) (p : PQXDHEvent → Bool)
      (s : Step) (c : ReachabilityConfig) [ReachabilityConfig.HasStep c reachability] (x : c.Input),
      p ev = true → s.toInput = stepIn c x → (∀ t, ((c.step x).2.run t).2.val = t.append (EvE ev)) →
      (∀ t s' v', EnvMatchesKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g t s' envEv v' → s' = s) →
      CliEventKg.env envEv ∈ evs → anyEventOnTrace PQXDHEvent (runTraceN ks ss) p = true :=
    fun envEv ev p s c _ x hp hto hnext hs hmem =>
      brokenEvent_of_matchesEventsKeygen envEv p (fun t s' v' hm => by
        rw [hs t s' v' hm]; unfold Step.next; rw [hto, stepIn_next, hnext t]
        exact brokenEvent_at_snoc t ev p hp) h.2.2.2.2 hmem
  cases e with
  | breakDH => exact hbreak .breakDH DY.Libsignal.PQXDH.breakDH.reachability () (by decide) rfl trivial trivial rfl ⟨rfl, rfl⟩
  | breakKEM => exact hbreak .breakKEM DY.Libsignal.PQXDH.breakKEM.reachability () (by decide) rfl trivial trivial rfl ⟨rfl, rfl⟩
  | invertDH pk sk =>
    obtain ⟨hbrMem, _, hpk_def⟩ := hinv evs [] (.invertDH pk sk) rfl
    have hbr : brokenDHB (runTraceN ks ss) = true :=
      hbr_of .breakDH .BrokenDH _ .breakDH DY.Libsignal.PQXDH.breakDH.reachability () rfl rfl
        (fun t => (Runs.logEvent t .BrokenDH).2) (fun _ _ _ hm => hm.1) hbrMem
    let tr := runTraceN ks ss; let pkTerm : DY.Bytes := dhPk (litOf sk)
    let s_net : Step := .network pkTerm; let tr₁ : ExecTrace := s_net.next tr
    let s_inv : Step := .invertDH tr.length; let v_inv : VisEntry := ⟨.leak, [litOf sk], .leakRecord, none⟩
    have htr₁ : tr₁ = tr.append (NetE pkTerm) := next_network_kg pkTerm tr
    have hnet_pre : s_net.PreCond tr := stepIn_preCond_of DY.Network.reachability pkTerm tr
      (DY.DiffieHellman.attacker_knows_dhPk (litOf sk) tr (DY.Literal.attacker_knows_literalToBytes _ tr))
    have hat_pk : (tr₁.at? tr.length : Option DY.Network.ExecEntryT) = some (NetE pkTerm) := htr₁ ▸ at?_append_self tr (NetE pkTerm)
    obtain ⟨hok, hnext⟩ := step_invertDH_ok_and_next (pqEventB_mono (step_le_next s_net tr) hbr) hat_pk
    have hem : EnvMatchesKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g (runSteps [s_net] tr) s_inv (.invertDH pk sk) [v_inv] :=
      ⟨tr.length, rfl, hok,
       by rw [show runSteps [s_net] tr = tr₁ from rfl, getMessageSentAt_of_at? hat_pk, Option.map_some, gamma_dhPk_kg, gamma_litOf_kg, hpk_def],
       by unfold invertEntryKg; rw [show runSteps [s_net] tr = tr₁ from rfl, show s_inv.next tr₁ = tr₁.append (NetE (litOf sk)) from hnext, lastSent_append_net]; rfl,
       v_inv, rfl, rfl, litOf sk, rfl, Or.inl (gamma_litOf_kg interp (realOpaqueSem interp) g sk).symm⟩
    refine hwrap (ext := [s_net, s_inv]) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [s_net, Step.cls]
        · rw [List.mem_singleton.mp hx]; simp [s_inv, Step.cls])
      ⟨h.1, h.2.1, ghostWFKeygen_append_nonRng h.2.2.1 (vis_ne_rng_send_leak _ _ _),
       modelRunWFN_append_noLoad h.2.2.2.1
         ((stepsWF_append_iff [s_net] [s_inv] tr).mpr ⟨⟨hnet_pre, trivial, trivial⟩,
           stepIn_preCond_of DY.Libsignal.PQXDH.invertDH.reachability tr.length tr₁ trivial, trivial, trivial⟩)
         (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; rfl; rw [List.mem_singleton.mp hx]; rfl),
       by simpa only [List.append_nil, List.cons_append, List.nil_append] using matchesEventsAtKeygen_append h.2.2.2.2
            (MatchesEventsAtKeygen.env (pre := [s_net]) (fun x hx => by rw [List.mem_singleton.mp hx]; rfl) hem (.nil (ss := []) (fun _ hx => nomatch hx)))⟩
  | invertKEM pk sk =>
    obtain ⟨hbrMem, seed, hseedMem, hpk_def, hsk_def⟩ := hinv evs [] (.invertKEM pk sk) rfl
    have hbr : brokenKEMB (runTraceN ks ss) = true :=
      hbr_of .breakKEM .BrokenKEM _ .breakKEM DY.Libsignal.PQXDH.breakKEM.reachability () rfl rfl
        (fun t => (Runs.logEvent t .BrokenKEM).2) (fun _ _ _ hm => hm.1) hbrMem
    have hlay := setupTraceN_full_layout ks hwf
    have hstep : ∃ s v, s.cls ≠ .party ∧
        ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.invertKEM pk sk)]) := by
      unfold allKeygenKemSeeds partyKemSeeds at hseedMem
      rcases List.mem_append.mp hseedMem with hA | hB
      · rcases List.mem_cons.mp hA with rfl | hAot
        · exact finish_invertKEM_at h hbr hlay.rnd_lrA hlay.net_lrA (ks_fresh_kem_alice_lr ks) hpk_def hsk_def
        · obtain ⟨idx, hm, rfl⟩ := List.mem_map.mp hAot
          obtain ⟨_, _, _, hrnd, _, _, hnet⟩ := hlay.alice_pairs idx (List.mem_range.mp hm)
          exact finish_invertKEM_at h hbr hrnd hnet (ks_fresh_kem_alice_ot ks) hpk_def hsk_def
      · rcases List.mem_cons.mp hB with rfl | hBot
        · exact finish_invertKEM_at h hbr hlay.rnd_lrB hlay.net_lrB rfl hpk_def hsk_def
        · obtain ⟨idx, hm, rfl⟩ := List.mem_map.mp hBot; have hidx := List.mem_range.mp hm
          obtain ⟨_, _, _, hrnd, _, _, hnet, _⟩ := hlay.bob_pairs idx hidx
          exact finish_invertKEM_at h hbr hrnd hnet (ks_fresh_kem_bob_ot ks hidx) hpk_def hsk_def
    obtain ⟨s, v, hnp, hE'⟩ := hstep
    exact hwrap (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hnp) hE'
  | leak _ _ | registerCorrupt _ _ => exact hbi.elim

end PrivateExplains

/-! ## 6. Universal Pre-Key & Session-Record Leak Extensions (`LeaksFromKeygen`, `0 ≤ nA, nB ≤ 100`) -/

private theorem exposures_append_pqEv_net (tr : ExecTrace) (ev : PQXDHEvent) (sk : DY.Bytes) :
    let tr' := (tr.append (EvE ev)).append (NetE sk)
    exposures tr tr' = (match ev with
      | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. =>
        [⟨.leak, [sk], .leakPq false, some tr.length⟩]
      | .CompromisedPQSPK .. => [⟨.leak, [sk], .leakPq true, some tr.length⟩]
      | _ => []) := by
  intro tr'
  have hlen1 : (tr.append (EvE ev)).length = tr.length + 1 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have h0_pq : (tr'.at? tr.length : Option PqEvE) = some (EvE ev) :=
    at?_append_of_some (NetE sk) (at?_append_self tr (EvE ev))
  have h0_tr : (tr'.at? tr.length : Option TrEvE) = none := by
    rw [at?_append_of_lt _ (NetE sk) (by omega)]; exact at?_append_eq_of_proj tr (EvE ev) rfl none rfl
  have h1_net : (tr'.at? (tr.length + 1) : Option DY.Network.ExecEntryT) = some (NetE sk) :=
    at?_append_eq _ (NetE sk) hlen1.symm
  have h1_pq : (tr'.at? (tr.length + 1) : Option PqEvE) = none := at?_append_eq_of_proj _ (NetE sk) hlen1.symm none rfl
  have h1_tr : (tr'.at? (tr.length + 1) : Option TrEvE) = none := at?_append_eq_of_proj _ (NetE sk) hlen1.symm none rfl
  unfold exposures; rw [Symbolic.Swarm.CREF.TR.newIndices_append_pair]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt, DY.Trace.getEventAt_eq_1,
    h0_pq, h0_tr, h1_pq, h1_tr, getMessageSentAt_of_at? h1_net]
  cases ev <;> simp

private theorem samePath_dir_nat_session_bob {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (d : String) (n : Nat)
    (hd1 : '/' ∉ d.toList := by decide) (hd2 : d.isEmpty = false := by decide)
    (hd3 : (d != ".") = true := by decide) (hne : d ≠ "sessions" := by decide) :
    samePath (d ++ "/" ++ toString n) (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = false := by
  unfold samePath sessionPathOfPair
  rw [show peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = ks.aliceAddr by simp [peerOfPair, hwf.1.symm]]
  rw [show Arm64.normalizePath (d ++ "/" ++ toString n) = [d, toString n] by
        simpa using normalizePath_dir_nat_suf (d := d) (suf := "") n hd1 hd2 hd3 (by decide),
      normalizePath_sessionFile_of_valid hwf.2.1.1]
  exact beq_false_of_ne fun h => hne (List.cons.inj h).1

private theorem bob_slot_present_iff_nonempty {α : Type} {interp : ExternInterpretation}
    {ks : KeygenSetup} {accepted : List HwBytes} {bo : Bool} {stX : PqParty} {dX : DirectorySnapshot}
    {dir : String} {id : BitVec 32} {slots : List (BitVec 32 × Option α)} {k : Nat} {val : α}
    (hwf : KeygenSetupWF ks) (hX : PqBobInvFor interp realPEParams ks accepted bo stX dX)
    (hd1 : '/' ∉ dir.toList := by decide) (hd2 : dir.isEmpty = false := by decide)
    (hd3 : (dir != ".") = true := by decide) (hns : dir ≠ "sessions" := by decide)
    (hnp : dir ≠ "public" := by decide) (hnbk : dir ≠ "last-resort-kyber-pre-keys" := by decide)
    (hent : slots[k]? = some (id, some val) ∨ slots[k]? = some (id, none))
    (hmem_some : ∀ {v}, (id, some v) ∈ slots →
      ∃ bs, (dir ++ "/" ++ toString id.toNat, bs) ∈ encodeDirForAddrs realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) stX ∧ bs ≠ [])
    (hmem_none : (id, none) ∈ slots →
      (dir ++ "/" ++ toString id.toNat, []) ∈ encodeDirForAddrs realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) stX) :
    (∃ v, slots[k]? = some (id, some v)) ↔ ((dX (dir ++ "/" ++ toString id.toNat)).getD []).isEmpty = false := by
  have haux : ∀ dY, PartyInvFor interp realPEParams ks accepted ks.bob stX dY →
      ((∃ v, slots[k]? = some (id, some v)) ↔ ((dY (dir ++ "/" ++ toString id.toNat)).getD []).isEmpty = false) := fun dY hY => by
    have hpeer := validCliAddress_of_peerOfPair hwf ks.bob
    obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf hY
    let myA := addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob
    have hnd := encodeDirForAddrs_norm_nodup realPEParams myA hpeer stX hsig hot hkot hklr
    have hreg := regularFileList_encodeDirForAddrs realPEParams myA hpeer stX
    have hh : (Arm64.normalizePath (dir ++ "/" ++ toString id.toNat)).head? = some dir := by
      simpa using head_norm_dir_nat_suf dir "" id.toNat hd1 hd2 hd3 (by decide)
    have hdeq := hY.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hh hnp) (not_isBaseKeysPath_of_head_ne hh hnbk)
    rcases hent with hs | hn
    · obtain ⟨bs, hmem, hne⟩ := hmem_some (List.mem_of_getElem? hs)
      rw [hdeq, filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl]; exact ⟨fun _ => by simp [hne], fun _ => ⟨val, hs⟩⟩
    · rw [hdeq, filesOf_eq_some_of_mem_nodup hreg hnd (hmem_none (List.mem_of_getElem? hn)) rfl]
      exact ⟨(fun ⟨_, hv⟩ => by rw [hn] at hv; cases hv), (fun hne => by simp at hne)⟩
  unfold PqBobInvFor at hX; split at hX
  · obtain ⟨d₀, hX₀, hsame⟩ := hX; rw [hsame _ (samePath_dir_nat_session_bob hwf dir id.toNat hd1 hd2 hd3 hns)]; exact haux d₀ hX₀
  · exact haux dX hX

/-- Bob's OPK slot `k` is populated in `stX` iff its directory file in `dX` is non-empty. -/
theorem bob_opk_present_iff_nonempty {interp : ExternInterpretation} {ks : KeygenSetup}
    {accepted : List HwBytes} {bo : Bool} {stX : PqParty} {dX : DirectorySnapshot} {k : Nat}
    (hwf : KeygenSetupWF ks) (hkn : k < ks.nB) (hX : PqBobInvFor interp realPEParams ks accepted bo stX dX) :
    (∃ sk, stX.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some sk)) ↔
      ((dX (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).getD []).isEmpty = false := by
  have hent : stX.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB k))) ∨
      stX.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none) := by
    unfold PqBobInvFor at hX; split at hX
    · exact (coinsOfParty_bob hwf.1 ▸ hX.choose_spec.1.oneTime_entries) k hkn
    · exact (coinsOfParty_bob hwf.1 ▸ hX.oneTime_entries) k hkn
  exact bob_slot_present_iff_nonempty (dir := "one-time-pre-keys") hwf hX (hent := hent)
    (hmem_some := fun hm => ⟨_, by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨_, hm, rfl⟩)),
      fun h => Symbolic.Swarm.CREF.Cli.oneTimeRecordBytes_ne_nil _ _ _ h⟩)
    (hmem_none := fun hm => by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨_, hm, rfl⟩)))

/-- Bob's OT-Kyber slot `k` is populated in `stX` iff its directory file in `dX` is non-empty. -/
theorem bob_ot_kyber_present_iff_nonempty {interp : ExternInterpretation} {ks : KeygenSetup}
    {accepted : List HwBytes} {bo : Bool} {stX : PqParty} {dX : DirectorySnapshot} {k : Nat}
    (hwf : KeygenSetupWF ks) (hkn : k < ks.nB) (hX : PqBobInvFor interp realPEParams ks accepted bo stX dX) :
    (∃ ky, stX.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), some ky)) ↔
      ((dX (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).getD []).isEmpty = false := by
  have hent : stX.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), some (expectedKyberKey (keygenIkSec ks.coinsB)
        (keygenOtKyberSeed ks.coinsB k) (keygenOtKyberNonce ks.coinsB k))) ∨
      stX.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none) := by
    unfold PqBobInvFor at hX; split at hX
    · exact (coinsOfParty_bob hwf.1 ▸ hX.choose_spec.1.kyberOneTime_entries) k hkn
    · exact (coinsOfParty_bob hwf.1 ▸ hX.kyberOneTime_entries) k hkn
  exact bob_slot_present_iff_nonempty (dir := "one-time-kyber-pre-keys") hwf hX (hent := hent)
    (hmem_some := fun hm => ⟨_, by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨_, hm, rfl⟩),
      fun h => Symbolic.Proofs.Keygen.PqPartyInvN.kyberRecordBytes_ne_nil _ _ h⟩)
    (hmem_none := fun hm => by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨_, hm, rfl⟩))

section PrivateLeaks

variable {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
  {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {g : Ghost}
  {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}

private theorem finish_leak_step {p : Participant} {k : HwBytes} (s : Step) {u : DY.Bytes}
    (isPqOpt : Option Bool) (anc : Option Nat)
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hcls : s.cls = .env) (hleak : IsLeakKg s)
    (hpty : ∀ q, s.party? = some q → q = p) (hpre : s.PreCond (runTraceN ks ss))
    (hlok : s.LocalOk (runTraceN ks ss)) (hnoload : s.stateLoad? = none)
    (hsv : stepView s (runTraceN ks ss) false =
      [⟨.leak, [u], isPqOpt.elim .leakRecord .leakPq, anc⟩])
    (hmatch : match isPqOpt with
      | some true => k = kyberKey (kyber1024KeyPair (gamma interp (realOpaqueSem interp) g u)).2
      | _ => k = gamma interp (realOpaqueSem interp) g u ∨ k = clamp (gamma interp (realOpaqueSem interp) g u)) :
    ∃ s' v, s'.cls ≠ .party ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g
        (ss ++ [s']) (vis ++ [v]) (evs ++ [.env (.leak p k)]) := by
  refine ⟨s, ⟨.leak, [u], isPqOpt.elim .leakRecord .leakPq, anc⟩,
    by rw [hcls]; decide,
    explainsKeygen_snoc_env h hpre hlok hnoload (vis_ne_rng_send_leak _ _ _)
      ⟨hcls, hleak, hpty, hsv.symm, _, rfl, rfl, ?_⟩⟩
  cases isPqOpt with
  | none => exact ⟨u, rfl, hmatch⟩
  | some isPq => cases isPq <;> exact ⟨u, rfl, hmatch⟩

private theorem explainsKeygen_snoc_prekey_leak {t : CliTurnKg} {accepted : List HwBytes}
    {p : Participant} {k : HwBytes} (hwf : KeygenSetupWF ks)
    (hdir : PqDirInvFor interp realPEParams ks t accepted)
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hpk_track : PreKeyTrackKg interp ks (realOpaqueSem interp) g (runTraceN ks ss) t accepted)
    (hpre : (p = ks.alice ∧ PartyPreKeyInDir kyber1024KeyPair ks.coinsA ks.nA (t.dirs ks.alice) k) ∨
      (p = ks.bob ∧ PartyPreKeyInDir kyber1024KeyPair ks.coinsB ks.nB (t.dirs ks.bob) k)) :
    ∃ s v, s.cls ≠ .party ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g
        (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.leak p k)]) := by
  have hle := runSteps_le ss (setupTraceN ks)
  have hlay := setupTraceN_full_layout ks hwf
  have hγ : ∀ {ts sz : Nat} {val : HwBytes}, sz ≠ 0 → (setupTraceN ks).at? ts = some (RndE sz) →
      ks.fresh ts sz = val → gamma interp (realOpaqueSem interp) g (randTerm ts sz) = val :=
    fun hsz hrnd hfr => by rw [gamma_randTerm_pos _ _ _ _ _ hsz, ghost_sigma_of_setup_rnd h hrnd, hfr]
  let hstep {s : Step} (c : ReachabilityConfig) [ReachabilityConfig.HasStep c reachability]
      (x : c.Input) (ev : PQXDHEvent) (ts sz : Nat) (isPq : Bool) {ret : (c.step x).1}
      (hrun : Runs (c.step x).2 (runTraceN ks ss) ret (((runTraceN ks ss).append (EvE ev)).append (NetE (randTerm ts sz))))
      (hk : if isPq then k = kyberKey (kyber1024KeyPair (gamma interp (realOpaqueSem interp) g (randTerm ts sz))).2
            else k = gamma interp (realOpaqueSem interp) g (randTerm ts sz))
      (hcls : s.cls = .env := by rfl) (hlk : IsLeakKg s := by trivial)
      (hpty : ∀ q, s.party? = some q → q = p := by intro _ hq; exact (Option.some.inj hq).symm)
      (hlok : s.LocalOk (runTraceN ks ss) := by trivial) (hnl : s.stateLoad? = none := by rfl)
      (hto : s.toInput = stepIn c x := by rfl) (hpr : c.PreCond x (runTraceN ks ss) := by trivial)
      (hsv : stepView s (runTraceN ks ss) false = exposures (runTraceN ks ss) (s.next (runTraceN ks ss)) := by simp [stepView])
      (hev : match ev with
        | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. => isPq = false
        | .CompromisedPQSPK .. => isPq = true | _ => False := by rfl) :=
    finish_leak_step s (u := randTerm ts sz) (some isPq) (some (runTraceN ks ss).length) h hcls hlk hpty
      (by unfold Step.PreCond; rw [hto]; exact stepIn_preCond_of c x _ hpr) hlok hnl
      (by rw [hsv, (step_ok_next_of_runs (c := c) hto hrun).2, exposures_append_pqEv_net]; cases ev <;> simp_all)
      (by cases isPq with | false => exact Or.inl (by simpa using hk) | true => simpa using hk)
  have hruns3 : ∀ {idx ts sz kind} (mkEv : DY.Bytes → PQXDHEvent),
      (setupTraceN ks).at? idx = some (StE p { kind := kind, sk := randTerm ts sz }) →
      Runs (do let sk ← DY.Libsignal.PQXDH.getKey p idx kind; DY.ProtocolEvent.logEvent (mkEv sk); DY.Network.sendMessage sk)
        (runTraceN ks ss) (((runTraceN ks ss).append (EvE (mkEv (randTerm ts sz)))).length)
        (((runTraceN ks ss).append (EvE (mkEv (randTerm ts sz)))).append (NetE (randTerm ts sz))) := fun mkEv hst =>
    Runs.bind (Runs.getKey (at?_some_of_le hle hst)) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))
  let hdo_pq {idx ts seed} (hst : (setupTraceN ks).at? idx = some (StE p { kind := .pqPrekey, sk := randTerm ts 64 }))
      (hrnd : (setupTraceN ks).at? ts = some (RndE 64)) (hfr : ks.fresh ts 64 = seed)
      (hk : k = kyberKey (kyber1024KeyPair seed).2) :=
    hstep (s := .compromisePQSPK p idx) DY.Libsignal.PQXDH.compromisePQSPK.reachability (p, idx)
      (.CompromisedPQSPK p (kemPk (randTerm ts 64))) ts 64 true
      (hruns3 (fun sk => .CompromisedPQSPK p (kemPk sk)) hst) (by simp [hγ (by decide) hrnd hfr, hk])
  let hdo_opk {idx ts} (hst : (setupTraceN ks).at? idx = some (StE p { kind := .oneTimePrekey, sk := randTerm ts 32 }))
      (hu : opkUsedB (runTraceN ks ss) p (dhPk (randTerm ts 32)) = false)
      (hrnd : (setupTraceN ks).at? ts = some (RndE 32)) (hfr : ks.fresh ts 32 = k) :=
    hstep (s := .compromiseOPK p idx) DY.Libsignal.PQXDH.compromiseOPK.reachability (p, idx)
      (.CompromisedOPK p (dhPk (randTerm ts 32))) ts 32 false
      (Runs.bind (Runs.getKey (at?_some_of_le hle hst))
        (Runs.bind (⟨by simp [guardTrace, Traceful.run_mk, hu], by simp [guardTrace, Traceful.run_mk, hu]⟩ :
          Runs (guardTrace (fun tr => !opkUsedB tr p (dhPk (randTerm ts 32)))) (runTraceN ks ss) () (runTraceN ks ss))
          (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))))
      (hγ (by decide) hrnd hfr).symm
  rcases hpre with ⟨rfl, hpreA⟩ | ⟨rfl, hpreB⟩
  · rcases hpreA with rfl | rfl | rfl | ⟨idx, hidx, _, rfl⟩ | ⟨idx, hidx, _, rfl⟩
    · exact hstep (s := .compromiseIK ks.alice 4) DY.Libsignal.PQXDH.compromiseIK.reachability (ks.alice, 4)
        (.CompromisedIK ks.alice (dhPk (randTerm 0 32))) 0 32 false
        (hruns3 (fun sk => .CompromisedIK ks.alice (dhPk sk)) hlay.st_ikA) (hγ (by decide) hlay.rnd_ikA rfl).symm
    · exact hstep (s := .compromiseSPK ks.alice (22 + 10 * ks.nB + 3)) DY.Libsignal.PQXDH.compromiseSPK.reachability
        (ks.alice, 22 + 10 * ks.nB + 3) (.CompromisedSPK ks.alice (dhPk (randTerm (22 + 10 * ks.nB) 32))) (22 + 10 * ks.nB) 32 false
        (hruns3 (fun sk => .CompromisedSPK ks.alice (dhPk sk)) hlay.st_spkA) (hγ (by decide) hlay.rnd_spkA (ks_fresh_spk_alice ks)).symm
    · exact hdo_pq hlay.st_lrA hlay.rnd_lrA (ks_fresh_kem_alice_lr ks) rfl
    · obtain ⟨hrnd, hst, _⟩ := hlay.alice_pairs idx hidx
      exact hdo_opk hst (hpk_track.alice_opk_unused _) hrnd (ks_fresh_opk_alice ks)
    · obtain ⟨_, _, _, hrnd, _, hst, _⟩ := hlay.alice_pairs idx hidx
      exact hdo_pq hst hrnd (ks_fresh_kem_alice_ot ks) rfl
  · rcases hpreB with rfl | rfl | rfl | ⟨idx, hidx, hne, rfl⟩ | ⟨idx, hidx, _, rfl⟩
    · exact hstep (s := .compromiseIK ks.bob 9) DY.Libsignal.PQXDH.compromiseIK.reachability (ks.bob, 9)
        (.CompromisedIK ks.bob (dhPk (randTerm 5 32))) 5 32 false
        (hruns3 (fun sk => .CompromisedIK ks.bob (dhPk sk)) hlay.st_ikB) (hγ (by decide) hlay.rnd_ikB rfl).symm
    · exact hstep (s := .compromiseSPK ks.bob 13) DY.Libsignal.PQXDH.compromiseSPK.reachability (ks.bob, 13)
        (.CompromisedSPK ks.bob (dhPk (randTerm 10 32))) 10 32 false
        (hruns3 (fun sk => .CompromisedSPK ks.bob (dhPk sk)) hlay.st_spkB) (hγ (by decide) hlay.rnd_spkB rfl).symm
    · exact hdo_pq hlay.st_lrB hlay.rnd_lrB (by ks_fresh_tac) rfl
    · obtain ⟨stB, hB⟩ := hdir.2.1; obtain ⟨hrnd, hst, _⟩ := hlay.bob_pairs idx hidx
      exact hdo_opk hst (hpk_track.bob_opk_unused_of_present stB hB idx hidx
        ((bob_opk_present_iff_nonempty hwf hidx hB).mpr hne)) hrnd (ks_fresh_opk_bob ks hidx)
    · obtain ⟨_, _, _, hrnd, _, hst, _⟩ := hlay.bob_pairs idx hidx
      exact hdo_pq hst hrnd (ks_fresh_kem_bob_ot ks hidx) rfl

private theorem find?_eq_some_of_mem_nodup_kg {α β : Type} (f : α → β) :
    ∀ {l : List α} {a : α} (p : α → Bool),
      (l.map f).Nodup → a ∈ l → p a = true → (∀ x, p x = true → f x = f a) → l.find? p = some a
  | [], _, _, _, hmem, _, _ => nomatch hmem
  | x :: xs, a, p, hnd, hmem, hpa, hpf => by
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [List.find?, hpa]
    · cases hpx : p x with
      | true => exact False.elim (hnd'.1 (hpf x hpx ▸ List.mem_map_of_mem hmem'))
      | false => simp only [List.find?, hpx]; exact find?_eq_some_of_mem_nodup_kg f p hnd'.2 hmem' hpa hpf

private theorem explainsKeygen_snoc_record_leak {t : CliTurnKg} {p : Participant} {rec_env : RecordRec} {k : HwBytes}
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hrecInv : TrRecordStateInvKg interp ks (realOpaqueSem interp) g (runTraceN ks ss) t)
    (hp : t.records ks p = some (recordBytes rec_env)) (hk_rec : KeyInRecord rec_env k) :
    ∃ s v, s.cls ≠ .party ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g
        (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.leak p k)]) := by
  let tr := runTraceN ks ss; let γ := gamma interp (realOpaqueSem interp) g
  obtain ⟨_, rec, st, stateIdx, hrec_eq, hget, hcurr, hsr, hkeys, _, hnd⟩ := hrecInv p (recordBytes rec_env) hp
  have hkey : KeyInRecord rec k := hrec_eq.elim (fun heq => keyInRecord_of_recordBytes_eq heq hk_rec)
    (fun ⟨_, heq, hrec⟩ => by rw [hrec]; simpa [KeyInRecord] using keyInRecord_of_recordBytes_eq heq hk_rec)
  have hrk_eq : rec.current.rootKey = γ st.rk := by
    simpa [eraseSkipped, eraseUnmodelled, sessionOf] using congrArg SessionRec.rootKey hsr.2
  have hsc_eq : rec.current.senderChain = (sessionOf interp γ st).senderChain := by
    simpa [eraseSkipped, eraseUnmodelled] using congrArg SessionRec.senderChain hsr.2
  have hrc_eq : rec.current.receiverChains.map (fun c => { c with messageKeys := [] }) =
      (sessionOf interp γ st).receiverChains := by
    simpa [eraseSkipped, eraseUnmodelled] using congrArg SessionRec.receiverChains hsr.2
  have hpq_eq : rec.current.pqRatchetState = γ st.spqr := by
    simpa [eraseSkipped, eraseUnmodelled, sessionOf] using congrArg SessionRec.pqRatchetState hsr.2
  have hfin_mv : ∀ {s : Step} {mv : DY.Libsignal.Composed.Refinement.Move} {u : DY.Bytes} {anc : Option Nat},
      s.cls = .env → IsLeakKg s → (∀ q, s.party? = some q → q = p) → s.PreCond tr → s.LocalOk tr → s.stateLoad? = none →
      stepView s tr false = DY.Libsignal.Composed.Refinement.Move.vis mv tr →
      DY.Libsignal.Composed.Refinement.Move.vis mv tr = [⟨.leak, [u], .leakRecord, anc⟩] →
      (k = γ u ∨ k = clamp (γ u)) →
      ∃ s' v, s'.cls ≠ .party ∧ ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g
        (ss ++ [s']) (vis ++ [v]) (evs ++ [.env (.leak p k)]) :=
    fun {s} {_} {_} {anc} hcls hlk hpty hpr hlok hnl hsv hvis hm =>
      finish_leak_step s none anc h hcls hlk hpty hpr hlok hnl (hsv.trans hvis) hm
  have hfin_ek : ∀ kc u,
      DY.Libsignal.Composed.Refinement.Move.vis (.exposeKey p stateIdx kc) tr = [⟨.leak, [u], .leakRecord, some tr.length⟩] →
      (k = γ u ∨ k = clamp (γ u)) → _ := fun kc u hvis hm =>
    hfin_mv (s := .exposeKey p stateIdx kc) rfl trivial (fun _ hq => (Option.some.inj hq).symm)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeKey.reachability (p, stateIdx, kc) _ trivial) hcurr rfl
      (by simp only [stepView, DY.Libsignal.Composed.Refinement.Move.vis, List.filter_nil, ite_self, List.nil_append, exposeKey_next_eq]; rfl)
      hvis hm
  rcases hkey with rfl | ⟨sc, hsc, rfl | ⟨ck, hck, rfl⟩⟩ |
      ⟨rc, hrc, ⟨hne, _⟩ | ⟨ck, hck, rfl⟩ | ⟨mk, hmk, rfl⟩⟩ | rfl
  · exact hfin_ek .rk _ (visOf_exposeKey_rk hget) (Or.inl hrk_eq)
  · rw [hsc_eq] at hsc; injection hsc with hsc'; subst hsc'; exact hfin_ek .dhs _ (visOf_exposeKey_dhs hget) (Or.inr rfl)
  · rw [hsc_eq] at hsc; injection hsc with hsc'; subst hsc'; injection hck with hck'; subst hck'
    exact hfin_ek .cks _ (visOf_exposeKey_cks hget) (Or.inl rfl)
  · obtain ⟨_, _, hc₀⟩ := List.mem_map.mp (hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩ : _ ∈ (sessionOf interp γ st).receiverChains)
    exact absurd (congrArg ChainRec.senderRatchetKeyPrivate hc₀).symm hne
  · obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := List.mem_map.mp (hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩ : _ ∈ (sessionOf interp γ st).receiverChains)
    have hck_eq : rc.chainKey = some (c₀.index.toBitVec, γ c₀.chainKey) := (congrArg ChainRec.chainKey hc₀_eq).symm
    rw [hck_eq] at hck; injection hck with hck'; subst hck'
    have hnd_recv : (st.recv.map fun c => serializedKey (γ c.ratchetKey)).Nodup := by
      have h1 := congrArg (List.map ChainRec.senderRatchetKey) hrc_eq.symm
      rw [List.map_map] at h1; dsimp only [sessionOf] at h1; rw [List.map_map] at h1; exact h1 ▸ hnd.1
    exact hfin_ek (.ckr c₀.ratchetKey) _
      (visOf_exposeKey_ckr hget (by
        unfold DY.Libsignal.TripleRatchet.findRecvChain
        exact find?_eq_some_of_mem_nodup_kg (fun c => serializedKey (γ c.ratchetKey))
          (·.ratchetKey == c₀.ratchetKey) hnd_recv hc₀_mem (beq_self_eq_true _) (fun _ hy => by rw [beq_iff_eq.mp hy])))
      (Or.inl rfl)
  · obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, _, hru, hgam, _, hfind_pk⟩ := hkeys rc hrc mk hmk
    rw [EventLoggedAt_eq_1] at hlog
    have hat_st : (tr.at? stateIdx : Option TrStE) = some ⟨⟨p, st⟩⟩ := by
      have hg : ((getLocalState p stateIdx).run tr).1 = some st := hget
      rw [getLocalState_fst] at hg
      rcases hat : (tr.at? stateIdx : Option TrStE) with _ | ⟨⟨q, st'⟩⟩
      · simp [hat] at hg
      · simp only [hat] at hg; split at hg <;> simp_all
    have hlok_sk : (Step.exposeSkipped skIdx).LocalOk tr := by
      show isSkippedChainCurrent tr skIdx = true
      unfold isSkippedChainCurrent; rw [getEventAt_eq_1, hlog]; dsimp only
      refine List.any_eq_true.mpr ⟨stateIdx, List.mem_range.mpr (lt_length_of_at?_some hat_st), ?_⟩
      rw [hcurr, hat_st]; simp [show (st.sessionInfo p).me = p from rfl, hfind_pk]
    exact hfin_mv (s := .exposeSkipped skIdx) rfl trivial (fun _ hq => by cases hq)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx _ trivial) hlok_sk rfl
      (by simp only [stepView, DY.Libsignal.Composed.Refinement.Move.vis, List.filter_nil, ite_self, List.nil_append, exposeSkipped_next_eq]; rfl)
      (visOf_exposeSkipped hlog hru) (Or.inl hgam.symm)
  · exact hfin_mv (s := .exposeSpqr p stateIdx) rfl trivial (fun _ hq => (Option.some.inj hq).symm)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeSpqr.reachability (p, stateIdx) _ trivial) hcurr rfl
      (by simp only [stepView, DY.Libsignal.Composed.Refinement.Move.vis, List.filter_nil, ite_self, List.nil_append, exposeSpqr_next_eq]; rfl)
      (visOf_exposeSpqr hget) (Or.inl hpq_eq)

end PrivateLeaks

/-! ## 7. Universal `StepInvKg` Transitions (`init`, `clear`, `breakInvert`, `leaks`, `reject`, `abort`) -/

private theorem realOpaqueSem_ready (interp : ExternInterpretation) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (g : Ghost) (hσ : ∀ p ∈ setupRandomsAtN ks, g.σ p.1 p.2 = ks.fresh p.1 p.2) :
    GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks (realOpaqueSem interp) g := by
  refine ⟨hσ, fun seed _ => ⟨by dsimp only [realOpaqueSem, realKemPk], fun ct hct => ?_⟩⟩
  have hdec := hmatch.2.2.2.2.2.2
    (toByteVec 3168 (kyber1024KeyPair seed).2) (toByteVec 1568 ct)
  rw [toByteVec_toList_of_len (by dsimp only [kyber1024KeyPair]; exact List.Vector.toList_length _),
    toByteVec_toList_of_len hct] at hdec
  dsimp only [realOpaqueSem, realKemDecap]; simp only [hct, ↓reduceIte]
  dsimp only [realCliHooksKg] at hdec; rw [hdec]; rfl

/-- Bootstrapping via `KeygenBoot` establishes the initial `StepInvKg` at `evs = []`. -/
theorem stepInvKg_init {Rel : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel Rel) (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks) :
    StepInvKg interp ks kb (CliTurnKg.init kb.initDirs) [] [] :=
  let ⟨hdir, hrec0⟩ := pqDirInvFor_of_boot hmod interp hcontracts hmatch ks hwf kb
  { dirInv := hdir, oooAll := fun p _ hr => by rw [hrec0 p] at hr; cases hr
    bobKyberNone := fun _ hr => by rw [hrec0 ks.bob] at hr; cases hr
    bobActiveBk := ⟨fun _ => rfl, fun _ hr => by rw [hrec0 ks.bob] at hr; cases hr⟩
    sendsFit := fun _ h => by cases h
    sentMatch := rfl
    witness := ⟨initGhostKg ks, [], [],
      ⟨keygenBoot_publicMatches hmod interp hcontracts hmatch ks hwf kb,
       realOpaqueSem_ready interp hmatch ks (initGhostKg ks) (fun _ _ => rfl),
       ⟨(fun _ hv => nomatch hv), (fun _ => Or.inl rfl), (fun _ hv => nomatch hv)⟩,
       ⟨setupRandomsN_length ks hwf, setupTraceN_reachable ks hwf, trivial, fun _ _ _ _ _ _ _ _ hi => by simp at hi⟩,
       .nil (fun _ hx => by cases hx)⟩,
      fun ⟨evs₁, _, _, _, _, _, _, _, heq, _⟩ => by cases evs₁ <;> cases heq⟩
    clean := fun _ ss _ hE _ => by
      have happ : AppendsOnlyEnv Trace.nil (runTraceN ks ss) :=
        (appendsOnlyEnv_setupTraceN ks).trans
          (appendsOnlyEnv_of_all_invisible ss _ (matchesEventsAtKeygen_nil_inv hE.2.2.2.2).1)
      have hnil_at : ∀ i, ((Trace.nil : ExecTrace).at? i : Option TrStE) = none := fun i => by
        simp [DY.Trace.at?, length_eq_1]
      have hnil_opk : ∀ p opk, opkUsedB Trace.nil p opk = false := fun p opk => by
        simp [opkUsedB, anyEventOnTrace, length_eq_1]
      have havail : ∀ st ∈ availableStatesKeygen ks (runTraceN ks ss), False := fun st hst => by
        unfold availableStatesKeygen storedStatesN DY.ExecTrace.getLocalStateAt at hst
        obtain ⟨ls, hls, _⟩ := List.mem_map.mp hst; obtain ⟨i, _, hi_eq⟩ := List.mem_filterMap.mp hls
        rw [at?_stE_eq_of_appendsOnlyEnv happ i, hnil_at] at hi_eq; cases hi_eq
      exact
        { recInv := fun p _ hb => by rw [hrec0 p] at hb; cases hb
          recCanon := fun p _ hb => by rw [hrec0 p] at hb; cases hb
          pkTrack :=
            { lr_baseKeys_iff := fun _ => ⟨(fun h => nomatch h), fun ⟨ek, hek, _⟩ => by
                have := bobDoneLrBaseKeysKg_back happ hek; simp [bobDoneLrBaseKeysKg, length_eq_1] at this⟩
              ot_kyber_fresh_of_unused := fun _ _ _ _ _ hmem => by
                have := bobDonePqPksKg_back happ hmem; simp [bobDonePqPksKg, length_eq_1] at this
              bob_opk_unused_of_present := fun _ _ _ _ _ => by rw [opkUsedB_eq_of_appendsOnlyEnv happ, hnil_opk]
              alice_opk_unused := fun _ => by rw [opkUsedB_eq_of_appendsOnlyEnv happ, hnil_opk] }
          bobBaseKey := fun _ hrr => by rw [hrec0 ks.bob] at hrr; cases hrr
          nsBound := fun _ idx _ hget => by
            rw [getLocalState_fst, at?_stE_eq_of_appendsOnlyEnv happ idx, hnil_at] at hget; cases hget
          chist := ⟨fun st hst => False.elim (havail st hst), fun st hst => False.elim (havail st hst),
            (fun _ _ _ _ _ src _ _ _ _ _ hat => by
              rw [at?_stE_eq_of_appendsOnlyEnv happ src, hnil_at] at hat; cases hat),
            fun st hst => False.elim (havail st hst)⟩
          roles := fun _ _ i hat => by rw [at?_stE_eq_of_appendsOnlyEnv happ i, hnil_at] at hat; cases hat } }

/-- Session deletion (`CliTurnKg.clearSession`) preserves `StepInvKg` while emitting `.clear p`. -/
theorem stepInvKg_clear {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    (hwf : KeygenSetupWF ks) (p : Participant)
    (hinv : StepInvKg interp ks kb t evs accepted) :
    StepInvKg interp ks kb (t.clearSession ks p) (evs ++ [.clear p]) accepted := by
  let t' := t.clearSession ks p
  have hrec_sub : ∀ q b, t'.records ks q = some b → t.records ks q = some b := fun q b hb => by
    unfold t' at hb; unfold CliTurnKg.records at hb ⊢; dsimp only [CliTurnKg.clearSession] at hb
    by_cases hqp : q = p; · subst hqp; simp [samePath] at hb
    · simpa [hqp] using hb
  have hbob_list_eq : ∀ {α : Type} (l0 l1 : List (BitVec 32 × Option α)) (f : Nat → BitVec 32) (g : Nat → α),
      l0.length = ks.nB → l1.length = ks.nB →
      (∀ k < ks.nB, l0[k]? = some (f k, some (g k)) ∨ l0[k]? = some (f k, none)) →
      (∀ k < ks.nB, l1[k]? = some (f k, some (g k)) ∨ l1[k]? = some (f k, none)) →
      (∀ k < ks.nB, (∃ v, l0[k]? = some (f k, some v)) ↔ (∃ v, l1[k]? = some (f k, some v))) → l0 = l1 :=
    fun l0 l1 f g hl0 hl1 he0 he1 hiff => List.ext_getElem (by omega) fun k hk0 hk1 => by
      have hkn : k < ks.nB := by omega
      rcases he0 k hkn with h0 | h0 <;> rcases he1 k hkn with h1 | h1
      · rw [List.getElem?_eq_getElem hk0] at h0; rw [List.getElem?_eq_getElem hk1] at h1
        exact (Option.some.inj h0).trans (Option.some.inj h1).symm
      · obtain ⟨_, hv⟩ := (hiff k hkn).mp ⟨_, h0⟩; rw [h1] at hv; cases hv
      · obtain ⟨_, hv⟩ := (hiff k hkn).mpr ⟨_, h1⟩; rw [h0] at hv; cases hv
      · rw [List.getElem?_eq_getElem hk0] at h0; rw [List.getElem?_eq_getElem hk1] at h1
        exact (Option.some.inj h0).trans (Option.some.inj h1).symm
  have hbob_inv_pres : ∀ stB, PqBobInvFor interp realPEParams ks accepted t'.bobOff stB (t'.dirs ks.bob) →
      ∃ stB', PqBobInvFor interp realPEParams ks accepted t.bobOff stB' (t.dirs ks.bob) ∧
        stB'.oneTime = stB.oneTime ∧ stB'.kyberOneTime = stB.kyberOneTime := fun stB hB' => by
    obtain ⟨stB₀, hB₀⟩ := hinv.dirInv.2.1; have hcb := coinsOfParty_bob hwf.1
    have hproj : ∀ {bo st d}, PqBobInvFor interp realPEParams ks accepted bo st d →
        ∃ d₁, PartyInvFor interp realPEParams ks accepted ks.bob st d₁ := fun hX => by
      unfold PqBobInvFor at hX; split at hX <;> [exact ⟨_, hX.choose_spec.1⟩; exact ⟨_, hX⟩]
    obtain ⟨_, hP₀⟩ := hproj hB₀; obtain ⟨_, hP'⟩ := hproj hB'
    have hdir_same : ∀ (dir : String) (n : Nat),
        '/' ∉ dir.toList → dir.isEmpty = false → (dir != ".") = true → dir ≠ "sessions" →
        t'.dirs ks.bob (dir ++ "/" ++ toString n) = t.dirs ks.bob (dir ++ "/" ++ toString n) := fun dir n h1 h2 h3 h4 => by
      unfold t' CliTurnKg.clearSession
      by_cases hbp : ks.bob = p
      · subst hbp; simp only [↓reduceIte, samePath_dir_nat_session_bob hwf dir n h1 h2 h3 h4, Bool.false_eq_true]
      · simp [hbp]
    refine ⟨stB₀, hB₀,
      hbob_list_eq _ _ _ _ (by simpa [hcb] using hP₀.oneTime_len) (by simpa [hcb] using hP'.oneTime_len)
        (by simpa [hcb] using hP₀.oneTime_entries) (by simpa [hcb] using hP'.oneTime_entries) fun k hkn =>
        (bob_opk_present_iff_nonempty hwf hkn hB₀).trans (by
          rw [show oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)) = "one-time-pre-keys" ++ "/" ++ toString (BitVec.ofNat 32 (k + 1)).toNat from rfl,
            ← hdir_same "one-time-pre-keys" _ (by decide) (by decide) (by decide) (by decide)]
          exact (bob_opk_present_iff_nonempty hwf hkn hB').symm),
      hbob_list_eq _ _ _ _ (by simpa [hcb] using hP₀.kyberOneTime_len) (by simpa [hcb] using hP'.kyberOneTime_len)
        (by simpa [hcb] using hP₀.kyberOneTime_entries) (by simpa [hcb] using hP'.kyberOneTime_entries) fun k hkn =>
        (bob_ot_kyber_present_iff_nonempty hwf hkn hB₀).trans (by
          rw [show oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)) = "one-time-kyber-pre-keys" ++ "/" ++ toString (BitVec.ofNat 32 (k + 2)).toNat from rfl,
            ← hdir_same "one-time-kyber-pre-keys" _ (by decide) (by decide) (by decide) (by decide)]
          exact (bob_ot_kyber_present_iff_nonempty hwf hkn hB').symm)⟩
  exact
    { dirInv := pqDirInvFor_clear hwf p hinv.dirInv
      oooAll := fun q rec hr => hinv.oooAll q rec (hrec_sub q rec hr)
      bobKyberNone := fun rr hr => hinv.bobKyberNone rr (hrec_sub ks.bob (recordBytes rr) hr)
      bobActiveBk := by
        unfold activeBobBaseKeyKg; rw [List.foldl_append]; dsimp only [List.foldl, nextBobBaseKeyKg]
        by_cases hpb : p = ks.bob
        · subst hpb; simp only [↓reduceIte]
          have hnone : t'.records ks ks.bob = none := by unfold t' CliTurnKg.records CliTurnKg.clearSession; simp [samePath]
          exact ⟨fun _ => trivial, fun _ hr => by rw [hnone] at hr; cases hr⟩
        · have hreq : (t.clearSession ks p).records ks ks.bob = t.records ks ks.bob := by
            unfold CliTurnKg.records CliTurnKg.clearSession; simp [Ne.symm hpb]
          simp only [hpb, ↓reduceIte, hreq]; exact hinv.bobActiveBk
      sendsFit := sendsFitKg_snoc_nonRun (fun _ h => nomatch h) hinv.sendsFit
      sentMatch := by dsimp only [CliTurnKg.clearSession]; rw [sentBodiesKg_append]; simpa [sentBodiesKg] using hinv.sentMatch
      witness := let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness
        ⟨g, ss, vis, ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, by
            simpa only [List.append_nil] using matchesEventsAtKeygen_append hE.2.2.2.2 (.clear (.nil (ss := []) (fun _ hx => nomatch hx)))⟩,
         by simpa only [List.append_nil] using not_readCollisionKeygen_snoc_nonRun (ext := []) (e := .clear p)
              (fun _ h => nomatch h) hnrc (fun _ h => nomatch h)⟩
      clean := fun g ss vis hE hnrc => by
        obtain ⟨ss₁, vis₁, hE₁, hnrc₁, happ⟩ := matchesEventsKeygen_snoc_nonParty_split (e := .clear p) (fun _ h => nomatch h) hE hnrc
        have hi := stepInvAtKg_of_appendsOnlyEnv happ
          (by unfold finalInitIdsKg; rw [finalInitIdsKgFrom_append evs [.clear p]]; rfl)
          (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
        exact
          { recInv := fun q b hb => hi.recInv q b (hrec_sub q b hb)
            recCanon := fun q b hb => hi.recCanon q b (hrec_sub q b hb)
            pkTrack := ⟨hi.pkTrack.lr_baseKeys_iff,
              fun stB hB' kidx hkidx hsome => let ⟨stB', hB₀, _, hkot_eq⟩ := hbob_inv_pres stB hB'; hi.pkTrack.ot_kyber_fresh_of_unused stB' hB₀ kidx hkidx (hkot_eq ▸ hsome),
              fun stB hB' oidx hoidx hsome => let ⟨stB', hB₀, hot_eq, _⟩ := hbob_inv_pres stB hB'; hi.pkTrack.bob_opk_unused_of_present stB' hB₀ oidx hoidx (hot_eq ▸ hsome),
              hi.pkTrack.alice_opk_unused⟩
            bobBaseKey := fun rr hrr => hi.bobBaseKey rr (hrec_sub ks.bob (recordBytes rr) hrr)
            nsBound := hi.nsBound, chist := hi.chist, roles := hi.roles } }

private theorem stepInvKg_snoc_env_same {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} {e : EnvEvent}
    (hinv : StepInvKg interp ks kb t evs accepted)
    (hwit : ∃ g ss vis,
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis (evs ++ [.env e]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss (evs ++ [.env e])) :
    StepInvKg interp ks kb t (evs ++ [.env e]) accepted where
  dirInv := hinv.dirInv
  oooAll := hinv.oooAll
  bobKyberNone := hinv.bobKyberNone
  bobActiveBk := by unfold activeBobBaseKeyKg; rw [List.foldl_append]; exact hinv.bobActiveBk
  sendsFit := sendsFitKg_snoc_nonRun (fun _ h => nomatch h) hinv.sendsFit
  sentMatch := by rw [sentBodiesKg_append]; simpa [sentBodiesKg] using hinv.sentMatch
  witness := hwit
  clean := fun g ss vis hE hnrc =>
    let ⟨ss₁, vis₁, hE₁, hnrc₁, happ⟩ :=
      matchesEventsKeygen_snoc_nonParty_split (e := .env e) (fun _ h => nomatch h) hE hnrc
    stepInvAtKg_of_appendsOnlyEnv happ
      (by unfold finalInitIdsKg; rw [finalInitIdsKgFrom_append]; rfl) (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)

/-- Any guarded `breakDH` / `breakKEM` / `invertDH` / `invertKEM` event preserves `StepInvKg`. -/
theorem stepInvKg_breakInvert {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} {e : EnvEvent}
    (hwf : KeygenSetupWF ks) (hbi : e.IsBreakInvert)
    (hinvG : InvertsGuardedKeygen interp kyber1024KeyPair ks (evs ++ [.env e]))
    (hinv : StepInvKg interp ks kb t evs accepted) :
    StepInvKg interp ks kb t (evs ++ [.env e]) accepted :=
  stepInvKg_snoc_env_same hinv <|
    let ⟨g, _, _, hE, hnrc⟩ := hinv.witness
    let ⟨ss', vis', hE', hnrc'⟩ := explainsKeygen_snoc_breakInvert hwf hbi hE hnrc hinvG
    ⟨g, ss', vis', hE', hnrc'⟩

/-- Any list of `LeaksFromKeygen` directory leaks preserves `StepInvKg`. -/
theorem stepInvKg_leaks {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {accepted : List HwBytes} (hwf : KeygenSetupWF ks) :
    ∀ {leaks evs : List CliEventKg}, LeaksFromKeygen kyber1024KeyPair ks t leaks →
      StepInvKg interp ks kb t evs accepted → StepInvKg interp ks kb t (evs ++ leaks) accepted
  | [], _, _, hinv => by simpa using hinv
  | e :: leaks, evs, hleaks, hinv => by
    obtain ⟨p, k, hkey, rfl⟩ := hleaks e (List.mem_cons_self ..)
    have hstep : StepInvKg interp ks kb t (evs ++ [.env (.leak p k)]) accepted :=
      stepInvKg_snoc_env_same hinv <| by
        obtain ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness
        have hi := hinv.clean g ss vis hE hnrc
        have hstep1 : ∃ s v, s.cls ≠ .party ∧
            ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g
              (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.leak p k)]) := by
          rcases hkey with hpreA | hpreB | ⟨rec_env, hp, hk_rec⟩
          · exact explainsKeygen_snoc_prekey_leak hwf hinv.dirInv hE hi.pkTrack (Or.inl hpreA)
          · exact explainsKeygen_snoc_prekey_leak hwf hinv.dirInv hE hi.pkTrack (Or.inr hpreB)
          · exact explainsKeygen_snoc_record_leak hE hi.recInv hp hk_rec
        obtain ⟨s, v, hnp, hE'⟩ := hstep1
        exact ⟨g, ss ++ [s], vis ++ [v], hE',
          not_readCollisionKeygen_snoc_nonRun (fun _ h => nomatch h) hnrc
            fun _ hx => by rw [List.mem_singleton.mp hx]; exact hnp⟩
    have hrec := stepInvKg_leaks hwf (evs := evs ++ [.env (.leak p k)])
      (fun e' he' => hleaks e' (List.mem_cons_of_mem _ he')) hstep
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrec

/-- Any rejected (non-zero exit code) call preserving the caller's directory up to `DirReadEquiv`
and `public/*` agreement preserves `StepInvKg`. -/
theorem stepInvKg_rejected_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hwf : KeygenSetupWF ks) (hcode : code ≠ 0) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hbo : BobCallAllowedKg ks t c)
    (hdeq : DirReadEquiv (scrubDir files) (t.dirs c.party))
    (hpub : ∀ path, isPublicPath path = true → scrubDir files path = t.dirs c.party path)
    (hinv : StepInvKg interp ks kb t evs accepted) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted := by
  let t' := t.after ks c code out files
  have hrej : RunRejectedKg (runEventOfKg c (some (code, out))) :=
    fun _ h => hcode (Prod.mk.inj (Option.some.inj h)).1
  have hsent_eq : t'.sent = t.sent := by unfold t' CliTurnKg.after; cases code with | zero => exact absurd rfl hcode | succ _ => simp
  have hbo_eq : t'.bobOff = t.bobOff := by simp [t', CliTurnKg.after, hcode]
  have hrec_eq : ∀ q, t'.records ks q = t.records ks q := fun q => by
    unfold t' CliTurnKg.records CliTurnKg.after
    by_cases hqc : q = c.party
    · subst hqc; simp only [↓reduceIte]
      have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)).head? = some "sessions" := by
        unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid (validCliAddress_of_peerOfPair hwf c.party)]; rfl
      rw [hdeq.1 _ (isPublicPath_false_of_head_ne hsh (by decide)) (not_isBaseKeysPath_of_head_ne hsh (by decide))]
    · simp [hqc]
  have hbob_dir_equiv : ∀ stB, PqBobInvFor interp realPEParams ks accepted t'.bobOff stB (t'.dirs ks.bob) →
      PqBobInvFor interp realPEParams ks accepted t.bobOff stB (t.dirs ks.bob) := fun stB hB' => by
    rw [hbo_eq] at hB'
    by_cases hcb : c.party = ks.bob
    · have hboF : t.bobOff = false := by cases h : t.bobOff with | false => rfl | true => exact absurd hcb (hbo h)
      rw [hboF] at hB' ⊢; unfold PqBobInvFor at hB' ⊢
      simp only [t', Bool.false_eq_true, ↓reduceIte, CliTurnKg.after, hcb] at hB' ⊢
      exact partyInvFor_of_dir_equiv hB' (dirReadEquiv_symm (hcb ▸ hdeq)) fun path hp => ((hcb ▸ hpub) path hp).symm
    · simpa [t', CliTurnKg.after, Ne.symm hcb] using hB'
  exact
    { dirInv := pqDirInvFor_after_reject hwf hcode hparty hinv.dirInv hbo hdeq hpub
      oooAll := fun q rec hr => hinv.oooAll q rec (by rwa [hrec_eq] at hr)
      bobKyberNone := fun rr hr => hinv.bobKyberNone rr (by rwa [hrec_eq] at hr)
      bobActiveBk := by
        rw [hrec_eq ks.bob, activeBobBaseKeyKg_snoc_run, nextBobBaseKeyKg_of_rejected ks _ hrej]
        exact hinv.bobActiveBk
      sendsFit := sendsFitKg_snoc_run hinv.sendsFit fun _ out _ hex => False.elim (hrej out hex)
      sentMatch := by
        rw [hsent_eq, sentBodiesKg_append]
        have h0 : sentBodiesKg [.run (runEventOfKg c (some (code, out)))] = [] := by
          cases code with
          | zero => exact absurd rfl hcode
          | succ _ => simp [sentBodiesKg, runEventOfKg]
        rw [h0, List.append_nil]; exact hinv.sentMatch
      witness :=
        let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness
        ⟨g, ss, vis, explainsKeygen_snoc_rejected_run hE hrej, not_readCollisionKeygen_snoc_rejected hrej hnrc⟩
      clean := fun g ss vis hE hnrc =>
        let ⟨ss₁, vis₁, hE₁, hnrc₁, happ⟩ :=
          matchesEventsKeygen_snoc_nonParty_split (fun _ h => by cases h; exact hrej) hE hnrc
        let hi := stepInvAtKg_of_appendsOnlyEnv happ
          (by rw [finalInitIdsKg_snoc_run, nextBundleIdsOfEventKg_of_rejected _ hrej])
          (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
        { recInv := fun q b hb => hi.recInv q b (by rwa [hrec_eq] at hb)
          recCanon := fun q b hb => hi.recCanon q b (by rwa [hrec_eq] at hb)
          pkTrack := ⟨hi.pkTrack.lr_baseKeys_iff,
            fun stB hB' => hi.pkTrack.ot_kyber_fresh_of_unused stB (hbob_dir_equiv stB hB'),
            fun stB hB' => hi.pkTrack.bob_opk_unused_of_present stB (hbob_dir_equiv stB hB'),
            hi.pkTrack.alice_opk_unused⟩
          bobBaseKey := fun rr hrr => hi.bobBaseKey rr (by rwa [hrec_eq] at hrr)
          nsBound := by rw [hsent_eq]; exact hi.nsBound
          chist := hi.chist, roles := hi.roles } }

/-- Every `InputsForKg` for a valid call (`dir = bundleDir` on `.init`) satisfies `InputsFsValid`. -/
theorem inputsFsValid_of_inputsForKg {c : CliCallKg} {d : DirectorySnapshot} {i : Inputs}
    (hin : InputsForKg c d i)
    (hdir_init : ∀ peer dir, c.cmd = .init peer dir → dir = CryptoVerification.SignalSession.bundleDir) :
    InputsFsValid i :=
  ⟨by rw [hin.2.1]; cases hcmd : c.cmd with
      | init peer dir => rw [hdir_init peer dir hcmd]; dsimp only; decide
      | _ => dsimp only; decide,
   by rw [List.any_eq_false]; rintro ⟨p, bs⟩ hf
      obtain ⟨_, _, hsl, hdd, hlen⟩ := hin.2.2.2.2 (p, bs) hf; simp [hsl, hdd, hlen]⟩

/-- Aborted call (`exit = none`, `.stop` branch of `CliTracesKeygen`) extends the clean witness. -/
theorem stepInvKg_aborted_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg}
    (hinv : StepInvKg interp ks kb t evs accepted) :
    ∃ g ss vis,
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis
        (evs ++ [.run (runEventOfKg c none)]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss
        (evs ++ [.run (runEventOfKg c none)]) :=
  let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness
  let hrej : RunRejectedKg (runEventOfKg c none) := fun _ h => nomatch h
  ⟨g, ss, vis, explainsKeygen_snoc_rejected_run hE hrej, not_readCollisionKeygen_snoc_rejected hrej hnrc⟩

end Symbolic.Proofs.Keygen.SlotEnv
