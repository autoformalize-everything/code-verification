/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Binary
import Symbolic.Proofs.DyWP.StepWP
import Symbolic.Proofs.Keygen.Preservation
import Symbolic.Proofs.Keygen.SlotInit
import Symbolic.Proofs.Keygen.SlotRecvNo
import Symbolic.Proofs.Keygen.SlotRecvProm
import Symbolic.Proofs.Keygen.SlotSend
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.PksmParseEquiv
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness
public import LibsignalBinary.UntrustedSpecs.Cli.SpecDefs
import LibsignalBinary.UntrustedSpecs.Cli.Spec
import LibsignalBinary.UntrustedSpecs.SignalSession.FilesExtParity
import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure

/-!
# Parametric Directory-Opaque `keygen` Refinement & Security Assembly (`S07`)

Assembles the parametric (ELF-bytes-generic, zero `CliElf.lean` import) proofs of:
1. `real_prims_admissible_kg_proof : RealPrimsAdmissibleKg`;
2. `comp_refines_cli_keygen_of_extendedCorrect`: lifts `CliExtendedBinaryCorrect bytes`
   directly over the 5 post-boot slots (`SlotInit`, `SlotSend`, `SlotRecvProm` whisper &
   promote, `SlotRecvNo`) to `CompRefinesCliKeygenBinary bytes`;
3. `signal_session_secure_keygen_of_refines`: transfers `AllModelSecurityQueriesHold`
   across `CompRefinesCliKeygenBinary bytes` to `SignalSessionSecure bytes`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.RefinementKeygen

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoGames.LibsignalSession (GhostState IdentityKey SessionState SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.MLKEM (kyber1024KeyPair)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams RecordExtras encodeRecordUnderExtras initiateState initiateTapeLen
  pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen DirReadEquiv Inputs Outcome
  OutcomeDirReadEquiv PqParty PqSessionMatches bundleDir cliRun coinsFile filesOf fsView
  isPublicPath keygenTapeLen maxPlaintextBytes pqInitModel pkToE? pqKeygenInputsFor
  preKeysNamedBy publicBundleOf realPEParams sessionFile stdinCapBytes stdioPaths
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PreKeyFields parsePreKey vec32)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch ValidCliAddress addrOfPair peerOfPair preKeyOfBody?
  sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Cli.ParD3 (
  parsePreKeyWire_wirePrekey_cons pqFieldsMatch_iff_pqSessionMatches preKeyOfBody?_some_inv
  wireWhisper_eq_wireWhisperTag
)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliCallKg CliElfProgressKeygen CliEventKg CliTracesKeygen CliTurnKg
  CollisionAfterExplainedPrefixKeygen CompRefinesCliKeygenBinary ExplainsKeygen
  ExternContractsHoldKeygen InputsForKg InvertsGuardedKeygen KeygenBoot KeygenInputsFor
  KeygenSetup KeygenSetupWF NextEventCollidesKeygen PreKeyNoMatchKg RealPrimsAdmissibleKg
  RealPrimsMatchKg StdinBoundedKg ValidCallKeygen elfRelKg keygenCoinsLen realOpaqueSem
  runEventOfKg
)
open DY.Libsignal.Composed.Security (AllModelSecurityQueriesHold SignalSessionSecure)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.UntrustedSpecs.Cli (
  CliExtendedBinaryCorrect CliExtendedElfCorrect IsFsTwin OutcomeMatchesModelExceptPathFor
  ReachablePqxdhSessionFor SessMatchesPm addrOfParty bundleFilesFlat_publicBundle
  cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw cliRun_eq_of_inputsEquivRaw encodeDirFor
  pqInitInputsFor pqInitModelFor pqInputsFor pqKeygenExpectedOutcomeFor pqRecvInputsFor
  pqRecvMatchingPmModelFor pqRecvPrekeyModelFor pqRecvWhisperModelFor pqSendInputsFor
  pqSendModelFor pqSessionOf pqxdhExpectedOutcomeFor pqxdhSessionDecryptModelFor
  pqxdhSessionParamsFor publicBundleOf_withinCap_and_parse
)
open LibsignalBinary.UntrustedSpecs.SignalSession (FilesVisibleRaw InputsEquivRaw LoadableFile pksmParse)
open Symbolic.Proofs.DyWP.FsBootEnv (
  isFsTwin_pqInputsFor_noExtra isFsTwin_pqInputsFor_of_inputsForKg not_eligible_of_not_pqFieldsMatch
  not_preKeyNoMatchKg_of_records_none partyInvFor_update_session peerId_eq_of_trusts
  regularFileList_bundleFromPublic regularFileList_of_bundleFilesFlat same_paths_of_session_update
  scrubDir_after_nomatch_ok scrubDir_after_ok scrubDir_after_ok_noExtra
)
open Symbolic.Proofs.DyWP.StepWP (
  caller_ctx_of_pqDirInvFor markKyberUsed_removeOpk_partyInvFor partyInvFor_alice_accepted_mono
  pqDirInvFor_after_reject_odeq pqDirInvFor_update_party reachablePqxdhSessionFor_of_recv
  reachablePqxdhSessionFor_of_send
)
open Symbolic.Proofs.Keygen.BootBridge (KeygenRunMatchesModel keygenBoot_bundleFromPublic_eq)
open Symbolic.Proofs.Keygen.PqPartyInvN (coinsOfParty encodeDirForAddrs)
open Symbolic.Proofs.Keygen.Preservation (comp_refinement_preservation_cli_keygen)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor PostBootCliCorrectFor PqBobInvFor PqDirInvFor StepInvKg
  dir_sessionPathOfPair_of_partyInvFor invertsGuardedKeygen_prefix pqDirInvFor_clear
  pqDirInvFor_of_boot pqRecvMatchingFieldsModelFor records_of_partyInvFor stepInvKg_aborted_run
  stepInvKg_breakInvert stepInvKg_clear stepInvKg_init stepInvKg_leaks
)
open Symbolic.Proofs.Keygen.SlotRecvProm (
  not_preKeyNoMatchKg_of_pqFieldsMatch partyInvFor_of_promote_accept
  pqDirInvFor_of_promote_accept recv_prekey_prom_step_explained recv_whisper_step_explained
)
open Symbolic.Proofs.Refinement.Composed.Cli (pksmParse_parsePreKey_cases)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers (
  defaultExtras exited_of_outcomeOrExcusedAbort_self pqFieldsMatch_iff_sessMatchesPm
  preKeyOfBody?_eq_pksmParse_bind_pkToE? progress_of_outcomeOrExcusedAbort_self
)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness (real_prims_admissible_witness)
open Symbolic.Swarm.CREF.Cli (RegularFileList keyToBytes32_bytesToKey32)

/-! ## 1. Boot Model Bridge & `PostBootCliCorrectFor` -/

private theorem head?_ne_of_not_cons {α : Type} {xs : List α} {a : α}
    (h : ¬ ∃ tl, xs = a :: tl) : xs.head? ≠ some a := by
  cases xs with
  | nil => simp
  | cons _ tl => intro hh; exact h ⟨tl, Option.some.inj hh ▸ rfl⟩

private theorem keygen_inputsEquivRaw_of_keygenInputsFor
    (addr : Address) {n : Nat} (hn : n ≤ 100)
    (coins : HwBytes) (hlen : coins.length = keygenTapeLen n)
    {i : Inputs} (hin : KeygenInputsFor addr n coins i) :
    let inp := pqKeygenInputsFor addr n ⟨coins, hlen⟩
    InputsEquivRaw i inp ∧ FilesVisibleRaw i.files ∧ FilesVisibleRaw inp.files ∧
    (∀ f ∈ i.files, LoadableFile f) ∧ (∀ f ∈ inp.files, LoadableFile f) := by
  dsimp only
  refine ⟨⟨hin.1, hin.2.1, hin.2.2.1, fun p => ?_⟩,
    fun f hf => ⟨(hin.2.2.2.2 f hf).1, (hin.2.2.2.2 f hf).2.1⟩,
    fun f hf => by
      simp only [pqKeygenInputsFor, List.mem_singleton] at hf
      subst hf; dsimp only; exact ⟨by decide, by decide⟩,
    fun f hf => ⟨⟨(hin.2.2.2.2 f hf).2.2.1, (hin.2.2.2.2 f hf).2.2.2.1⟩, (hin.2.2.2.2 f hf).2.2.2.2⟩,
    fun f hf => by
      simp only [pqKeygenInputsFor, List.mem_singleton] at hf; subst hf
      refine ⟨⟨by show Arm64.hasLeadingSlash coinsFile = false; decide,
               by show Arm64.hasDotDot coinsFile = false; decide⟩, ?_⟩
      show coins.length ≤ Arm64.MAX_LFS_FILESIZE
      unfold Arm64.MAX_LFS_FILESIZE; rw [hlen]; unfold keygenTapeLen; omega⟩
  by_cases hstd : p ∈ stdioPaths
  · simp [filesOf, fsView, List.mem_map_of_mem hstd]
  · exact hin.2.2.2.1 p hstd

private theorem keygenRunMatchesModel_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) : KeygenRunMatchesModel (elfRelKg elf) := by
  intro P addr n coins i rawDir haddr hn hlen hin hrel
  obtain ⟨heq, h1, h2, h3, h4⟩ := keygen_inputsEquivRaw_of_keygenInputsFor addr hn coins hlen hin
  have hrun_inp := (cliRun_eq_of_inputsEquivRaw elf heq h1 h2 h3 h4).symm.trans hrel
  rcases hext.keygenFor P addr n haddr hn ⟨coins, hlen⟩ with ⟨o, ho_run, ho_eq⟩ | ⟨hnone, _⟩
  · have hEq := (Option.some.inj (hrun_inp.symm.trans ho_run)).trans ho_eq
    unfold pqKeygenExpectedOutcomeFor at hEq; dsimp only at hEq ⊢; injection hEq
  · cases hrun_inp.symm.trans hnone

private theorem cliElfProgressKeygen_boot {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) :
    ∀ (me : Address) (n : Nat) (coins : HwBytes) (i : Inputs),
      ValidCliAddress me → n ≤ 100 → coins.length = keygenCoinsLen n → KeygenInputsFor me n coins i →
      (∃ d, cliRun elf i = some (.exited 0 [] d)) ∨ CliReachesSampleNttStuckKeygen elf i := by
  intro me n coins i haddr hn hlen hin
  obtain ⟨heq, h1, h2, h3, h4⟩ := keygen_inputsEquivRaw_of_keygenInputsFor me hn coins hlen hin
  rcases hext.keygenFor .A me n haddr hn ⟨coins, hlen⟩ with ⟨o, ho_run, ho_eq⟩ | ⟨_, hstuck⟩
  · left
    rw [cliRun_eq_of_inputsEquivRaw elf heq h1 h2 h3 h4, ho_run, ho_eq]
    unfold pqKeygenExpectedOutcomeFor; exact ⟨_, rfl⟩
  · exact Or.inr ((cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw elf heq h1 h2 h3 h4).mpr hstuck)

private theorem pqRecvMatchingFieldsModelFor_eq_pqRecvMatchingPmModelFor
    (W : PEParams) (aA aB : Address) (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
    {body : HwBytes} {q : PreKeyFields} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hq : parsePreKey body = some q) (hpm : pksmParse body = some pm) :
    pqRecvMatchingFieldsModelFor W aA aB st x g q rc = pqRecvMatchingPmModelFor W aA aB st x g pm rc := by
  rcases pksmParse_parsePreKey_cases body with ⟨hnone, _⟩ | ⟨pm', q', hpm', hq', ha⟩
  · rw [hpm] at hnone; cases hnone
  · cases hpm.symm.trans hpm'; cases hq.symm.trans hq'
    have hik : (⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ : IdentityKey) = pm.identityKey := by
      rcases pm with ⟨_, _, _, _, _, _, ⟨⟨⟨l, hl⟩⟩⟩, _, _⟩
      have h := ha.identityKey_take33_eq
      cases hqik : q.identityKey with
      | nil => rw [hqik] at h; cases h
      | cons _ rest =>
        rw [hqik] at h
        have hrest : rest.take 32 = l := (List.cons.inj h).2
        have hlen : 32 ≤ rest.length := by
          have h1 := congrArg List.length hrest; rw [List.length_take, hl] at h1; omega
        apply congrArg (fun v => (⟨⟨v⟩⟩ : IdentityKey))
        exact Subtype.ext (by rw [List.drop_succ_cons, List.drop_zero]; simp [vec32, List.take_append_of_le_length hlen, hrest])
    unfold pqRecvMatchingFieldsModelFor pqRecvMatchingPmModelFor; rw [hik, ha.inner_eq]; rfl

private theorem postBootCliCorrectFor_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) : PostBootCliCorrectFor (elfRelKg elf) := by
  have ex := @exited_of_outcomeOrExcusedAbort_self
  have hpm_of_q : ∀ {body q}, parsePreKey body = some q → ∃ pm, pksmParse body = some pm :=
    fun hq => (pksmParse_parsePreKey_cases _).elim (fun h => by rw [hq] at h; cases h.2) fun ⟨pm, _, hpm, _, _⟩ => ⟨pm, hpm⟩
  have hpm_of_pre : ∀ {body m}, preKeyOfBody? body = some m →
      ∃ pm, pksmParse body = some pm ∧ pkToE? pm = some m := fun {body _} hpre => by
    have hb := preKeyOfBody?_eq_pksmParse_bind_pkToE? body; rw [hpre] at hb
    rcases hpm : pksmParse body with _ | pm <;> rw [hpm] at hb
    · cases hb
    · exact ⟨pm, rfl, hb.symm⟩
  refine
    { init := fun _ _ hpair X st b t i _ _ _ hwf hsess hval hargv hstdin hfs hrel =>
        let ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
        ex hrel (hext.extendedFor.initFilesFor X hpair st _ b t i hwf hsess (bundleFilesFlat_publicBundle b)
          hcap hparse ⟨hval, hargv, hstdin, hfs⟩)
      send := fun _ _ hpair st m coins i _ _ _ hwf hm hval hargv hstdin hfs hrel =>
        ex hrel (hext.extendedFor.sendFor hpair st hwf m coins i hm ⟨hval, hargv, hstdin, hfs⟩)
      recvWhisper := fun _ _ hpair st body rc i _ _ _ hwf hbody hval hargv hstdin hfs hrel =>
        ex hrel (hext.extendedFor.recvWhisperFor hpair st hwf body rc i hbody ⟨hval, hargv, hstdin, hfs⟩)
      recvOther := fun _ _ hpair st c rc i _ _ _ hwf hc hnw hnp hval hargv hstdin hfs hrel =>
        ex hrel (hext.extendedFor.recvOtherFor hpair st hwf c rc i hc hnw hnp ⟨hval, hargv, hstdin, hfs⟩)
      recvOverStdinCap := fun _ _ hpair st body rc i _ _ _ hwf hlen hover hval hargv hstdin hfs hrel =>
        ex hrel (hext.extendedFor.recvOverStdinCapFor hpair st hwf body rc i (by omega) hover ⟨hval, hargv, hstdin, hfs⟩)
      recvPrekeyReject := fun _ _ hpair st body rc i _ _ _ hwf hbody hle hpnone hval hargv hstdin hfs hrel => by
        have hpm_none : pksmParse body = none :=
          (pksmParse_parsePreKey_cases body).elim And.left fun ⟨_, _, _, hq, _⟩ => by rw [hpnone] at hq; cases hq
        have hres := ex hrel (hext.extendedFor.pksmParseNoneFor hpair st hwf body rc i hbody hpm_none ⟨hval, hargv, hstdin, hfs⟩)
        rwa [ite_eq_right (by omega)] at hres
      recvPrekeyUntyped := fun _ _ hpair st body q rc i _ _ _ hwf hbody hle hq hpre hnomatch hval hargv hstdin hfs hrel => by
        obtain ⟨pm, hpm⟩ := hpm_of_q hq
        have hpk_none : pkToE? pm = none := by
          have h := preKeyOfBody?_eq_pksmParse_bind_pkToE? body; rw [hpre, hpm] at h; exact h.symm
        have hres := ex hrel (hext.extendedFor.untypedRejectFor hpair st hwf body pm rc i hbody hpm hpk_none
          (fun x g hs hsm => hnomatch x g hs ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mpr hsm))
          ⟨hval, hargv, hstdin, hfs⟩)
        rwa [ite_eq_right (by omega)] at hres
      recvPrekeyMatching := fun _ _ hpair st x g body q rc i _ _ _ hwf hsess hbody hle hq hmatch hval hargv hstdin hfs hrel => by
        obtain ⟨pm, hpm⟩ := hpm_of_q hq
        have hres := ex hrel (hext.extendedFor.matchingPathBFor hpair st x g body pm rc i hwf hsess hbody hpm
          ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mp hmatch) ⟨hval, hargv, hstdin, hfs⟩)
        rw [pqRecvMatchingFieldsModelFor_eq_pqRecvMatchingPmModelFor _ _ _ _ _ _ _ hq hpm]
        rwa [ite_eq_right (by omega)] at hres
      recvPrekeyParsed := fun _ _ hpair X st body m rc i _ _ _ hwf hbody hle hpre hmlt hmatch hval hargv hstdin hfs hrel => by
        obtain ⟨pm, hpm, hpk⟩ := hpm_of_pre hpre
        have hres := ex hrel (hext.extendedFor.validMatchFor X hpair st hwf body pm m rc i hbody hpm hpk hmlt hmatch ⟨hval, hargv, hstdin, hfs⟩)
        rwa [ite_eq_right (by omega)] at hres
      recvPrekeyParsedNoMatch := fun _ _ hpair X st x g body m rc i _ _ _ hwf hsess hbody hle hpre hmlt hnomatch hval hargv hstdin hfs hrel => by
        obtain ⟨pm, hpm, hpk⟩ := hpm_of_pre hpre
        obtain ⟨o₁, hcond, hodeq⟩ := ex hrel (hext.extendedFor.validOverFor X hpair st hwf x g hsess body pm m rc i hbody hpm hpk hmlt hnomatch ⟨hval, hargv, hstdin, hfs⟩)
        rw [ite_eq_right (by omega)] at hcond; exact ⟨o₁, hcond.1, hcond.2, hodeq⟩ }

/-! ## 2. Progress & Reachable `PqDirInvFor` Invariant via `DyWP.{FsBootEnv,StepWP}` -/

private theorem pqDirInvFor_session_update_rk {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {t : CliTurnKg} {accepted : List HwBytes}
    (hdir : PqDirInvFor interp realPEParams ks t accepted)
    {c : CliCallKg} {i : Inputs} {code : Nat} {out out' : HwBytes} {files : DirectorySnapshot}
    {st : PqParty} {k : IdentityKey} {x : RecordExtras} {g' : GhostState HwBytes}
    {cmd : CryptoVerification.SignalSession.Cmd}
    {refExtra : List (String × HwBytes)} {refCoins refStdin : HwBytes}
    {k_lr : CryptoVerification.SignalSession.PqKyberKey}
    {seen_lr : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hbo : t.bobOff = true → c.party ≠ ks.bob) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hP : PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party))
    (hmy_eq : addrOfParty ks.aliceAddr ks.bobAddr st.party = addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
    (hpr_eq : addrOfParty ks.aliceAddr ks.bobAddr st.party.other = peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
    (hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k_lr, seen_lr)])
    (ht : st.trusts k = true)
    (hreach : (∃ g₀, ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr st.me x g₀ ∧
        g₀.party = g'.party ∧ g₀.session = g'.session) ∧ g'.party = st.party)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hreg_ref : RegularFileList refExtra)
    (hhead_ref : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hreg_bun : RegularFileList c.bundle)
    (hhead_bun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd refExtra refCoins refStdin).files)
      (filesOf i.files)
      (.exited 0 out' (filesOf ((pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd refExtra refCoins refStdin).files ++
        encodeDirFor realPEParams ks.aliceAddr ks.bobAddr { st with peerId := some k, session := some (x, g') })))
      (.exited code out files))
    (hnot_nm : ¬ PreKeyNoMatchKg ks t c) :
    ∃ accepted', PqDirInvFor interp realPEParams ks (t.after ks c code out files) accepted' := by
  have hpid_eq : st.peerId = some k := by rw [peerId_eq_of_trusts hP.peerId_eq ht]; exact hP.peerId_eq
  have hst'_eq : ({ st with peerId := some k, session := some (x, g') } : PqParty) = { st with session := some (x, g') } := by
    cases st; dsimp only at hpid_eq ⊢; rw [hpid_eq]
  rw [hst'_eq] at hodeq
  obtain ⟨_, _, hdeq_ok, hpub_ok⟩ := scrubDir_after_ok (st' := { st with session := some (x, g') })
    realPEParams ks.aliceAddr ks.bobAddr hpeer_valid rfl hklr
    (same_paths_of_session_update realPEParams ks.aliceAddr ks.bobAddr st _ rfl rfl (Or.inr rfl) rfl rfl rfl rfl)
    hin hreg_ref hhead_ref hreg_bun hhead_bun hodeq
  have hP' := partyInvFor_update_session hP ht hreach (by rw [hst'_eq]; simpa only [hmy_eq, hpr_eq] using hdeq_ok) hpub_ok
  exact ⟨accepted, pqDirInvFor_update_party hwf hdir hbo hparty (by unfold CliTurnKg.after; simp [hnot_nm]) hP' (fun _ => rfl)⟩

private theorem pqRecvPrekey_step_extract {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {t : CliTurnKg} {accepted : List HwBytes} {st : PqParty}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob st (t.dirs ks.bob))
    {m : CryptoVerification.E2E.PreKeyMessageFields} {rc : BitVec 256} {st' : PqParty} {pt : HwBytes}
    (hmod : pqRecvPrekeyModelFor defaultExtras realPEParams ks.aliceAddr ks.bobAddr
      { st with session := none } m rc = some (some (st', pt))) :
    st'.party = st.party ∧ (∃ k' seen', st'.kyberLastResort = [(1#32, k', seen')]) ∧
    (∀ f ∈ encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st,
      ∃ g ∈ encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st',
        Arm64.normalizePath f.1 = Arm64.normalizePath g.1) ∧
    ∃ accepted', ∀ d' : DirectorySnapshot,
      DirReadEquiv d' (filesOf (encodeDirForAddrs realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st')) →
      (∀ path, isPublicPath path = true → d' path = t.dirs ks.bob path) →
      PartyInvFor interp realPEParams ks accepted' ks.bob st' d' := by
  obtain ⟨_, k_resp, x', g', st1, _, ht, hpk_n, hrp, hg'_party, hmk0, rfl⟩ :=
    Symbolic.Proofs.Keygen.SlotRecvNo.pqRecvPrekeyModelFor_none_ok_inv hmod
  have hspk1 : m.spkId = 1#32 := by
    unfold preKeysNamedBy at hpk_n; have hsigB := hB.signed_eq
    simp only [coinsOfParty, hwf.1.symm, ↓reduceIte] at hsigB
    dsimp only at hpk_n; rw [hsigB] at hpk_n; simp only [List.lookup] at hpk_n
    cases hbeq : (m.spkId == 1#32) <;> [rw [hbeq] at hpk_n; exact beq_iff_eq.mp hbeq]; cases hpk_n
  have hprops := markKyberUsed_removeOpk_partyInvFor hwf hB hspk1 ht hmk0
    (.recvPrekey _ _ _ _ _ _ _ _ _ hrp) hg'_party
  exact ⟨hprops.1, ⟨_, hprops.2.1⟩, hprops.2.2.2.1, _, hprops.2.2.2.2.2.2⟩

private theorem progress_and_step_of_pqDirInvFor {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) (kb : KeygenBoot (elfRelKg elf) ks)
    {t : CliTurnKg} {accepted : List HwBytes} (hdir : PqDirInvFor interp realPEParams ks t accepted)
    {c : CliCallKg} {i : Inputs} (hval : ValidCallKeygen ks kb.rawDirB t c)
    (hin : InputsForKg c (t.dirs c.party) i) :
    (cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i) ∧
    ∀ code out files, elfRelKg elf i (some (.exited code out files)) →
      ∃ accepted', PqDirInvFor interp realPEParams ks (t.after ks c code out files) accepted' := by
  let W := realPEParams; let aA := ks.aliceAddr; let aB := ks.bobAddr
  have hpr := @progress_of_outcomeOrExcusedAbort_self
  have hex := @exited_of_outcomeOrExcusedAbort_self
  obtain ⟨hcoins_len, hsb, hbnd, hbo, hguard⟩ := hval
  have hreg_nil : RegularFileList [] := fun _ h => by cases h
  have hhead_nil : ∀ f ∈ ([] : List (String × HwBytes)),
      (Arm64.normalizePath f.1).head? = some bundleDir := fun _ h => by cases h
  cases hcmd : c.cmd with
  | keygen _ _ => rw [hcmd] at hguard; exact hguard.elim
  | init peer dir =>
    rw [hcmd] at hcoins_len hguard
    obtain ⟨hca, hpeer_eq, hdir_eq, hstdin_eq, hrec_none, kpkChoice, opkChoice, hchoice, hbun_eq⟩ := hguard
    obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ :=
      caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo (Or.inl hca)
    have hsess_none : st.session = none := by
      have hr := records_of_partyInvFor hwf hP; rw [hca, hrec_none] at hr
      cases hs : st.session with | none => rfl | some _ => rw [hs] at hr; cases hr
    obtain ⟨b, hb_eq⟩ := keygenBoot_bundleFromPublic_eq (keygenRunMatchesModel_of_extendedCorrect hext)
      ks hwf kb kpkChoice opkChoice hchoice
    have hflat := bundleFilesFlat_publicBundle b
    obtain ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
    obtain ⟨hreg_pb, hpref_pb, hbk_pb⟩ := regularFileList_of_bundleFilesFlat hflat
    have hhead_pb : ∀ f ∈ (publicBundleOf b).files bundleDir, (Arm64.normalizePath f.1).head? = some bundleDir :=
      fun f hf => by obtain ⟨⟨_, hnp⟩, _⟩ := hflat f hf; rw [hnp]; rfl
    obtain ⟨hreg_cbun, hhd_cbun, _⟩ := regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice
    have hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir := fun f hf => by
      obtain ⟨_, hnp⟩ := hhd_cbun f (hbun_eq ▸ hf); rw [hnp]; rfl
    let tape : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins_len⟩
    have htwin := isFsTwin_pqInputsFor_of_inputsForKg (cmd := .init (addrOfParty aA aB st.party.other) bundleDir)
      W aA aB hpeer_valid hklr hdeq_d hin (by rw [hcmd, hpeer_eq, hdir_eq, hpr_eq, hca])
      (fun _ _ hc => by rw [hcmd] at hc; injection hc with _ hd; exact hd.symm.trans hdir_eq)
      hstdin_eq rfl hreg_pb hpref_pb (hbun_eq ▸ hreg_cbun) (hbun_eq ▸ hb_eq) hbk_pb
    have hres := hext.extendedFor.initFilesFor defaultExtras hwf.2.1 st _ b tape i
      hwf_st hsess_none hflat hcap hparse htwin
    refine ⟨hpr hres, fun code out files hrel => ?_⟩
    have hodeq := hex hrel hres
    rcases hmod : pqInitModelFor defaultExtras W st b tape with _ | _ | ⟨st', out'⟩
    · rw [hmod] at hodeq; exact False.elim hodeq
    · rw [hmod] at hodeq
      exact pqDirInvFor_after_reject_odeq hwf hdir hbo (Or.inl hca) hpeer_valid hklr hdeq_d hin
        hreg_pb hhead_pb (hbun_eq ▸ hreg_cbun) hhead_cbun (by omega) hodeq
    · rw [hmod] at hodeq; unfold pqInitModelFor pqInitModel at hmod
      cases ht : st.trusts ⟨⟨b.idPub⟩⟩; · simp [ht] at hmod
      simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
      rcases hinit : initiateState defaultExtras W st.party st.me b tape with _ | ⟨x, g_s⟩
      · rw [hinit] at hmod; cases hmod
      · rw [hinit] at hmod; rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
        dsimp only [pqxdhExpectedOutcomeFor, pqInitInputsFor] at hodeq
        have hg_party : g_s.party = st.party := by
          unfold initiateState at hinit
          split at hinit; · cases hinit
          dsimp only at hinit; split at hinit; · cases hinit
          simp only [Option.some.injEq, Prod.mk.injEq] at hinit; rw [← hinit.2]
        exact pqDirInvFor_session_update_rk hwf hdir hbo (Or.inl hca) hP hmy_eq hpr_eq hpeer_valid hklr
          ht ⟨⟨g_s, .initiate _ _ _ _ _ _ _ hinit, rfl, rfl⟩, hg_party⟩
          hin hreg_pb hhead_pb (hbun_eq ▸ hreg_cbun) hhead_cbun hodeq
          (fun h => by obtain ⟨_, ⟨_, hr⟩, _⟩ := h; rw [hcmd] at hr; cases hr)
  | send peer =>
    have hsb' : c.stdin.length < 2 ^ 32 := by unfold StdinBoundedKg at hsb; rw [hcmd] at hsb; exact hsb
    rw [hcmd] at hcoins_len hguard; obtain ⟨hparty, hpeer_eq, hbun_eq, _, _⟩ := hguard
    obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ :=
      caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo hparty
    let coinsVec : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins_len⟩
    have htwin := isFsTwin_pqInputsFor_noExtra W aA aB hpeer_valid hklr hdeq_d hin
      (cmd := .send (addrOfParty aA aB st.party.other)) (by rw [hcmd, hpeer_eq, hpr_eq])
      (fun _ _ hc => by cases hc) hbun_eq rfl rfl
    have hres := hext.extendedFor.sendFor hwf.2.1 st hwf_st c.stdin coinsVec i hsb' htwin
    refine ⟨hpr hres, fun code out files hrel => ?_⟩
    have hodeq := hex hrel hres
    have hrej := fun {c₁ : Nat} (hc₁ : c₁ ≠ 0)
        (h : OutcomeDirReadEquiv (filesOf (pqSendInputsFor W aA aB st c.stdin coinsVec).files) (filesOf i.files)
          (.exited c₁ [] (filesOf (pqSendInputsFor W aA aB st c.stdin coinsVec).files)) (.exited code out files)) =>
      pqDirInvFor_after_reject_odeq hwf hdir hbo hparty hpeer_valid hklr hdeq_d hin
        hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hc₁ h
    by_cases hcap : c.stdin.length > stdinCapBytes
    · simp only [hcap, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
    by_cases hmax : c.stdin.length > maxPlaintextBytes
    · simp only [hcap, hmax, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
    simp only [hcap, hmax, ↓reduceIte] at hodeq
    rcases hmod : pqSendModelFor W aA aB st c.stdin coinsVec.toList with _ | _ | ⟨st', wire⟩ <;> rw [hmod] at hodeq
    · exact False.elim hodeq
    · exact hrej (by omega) hodeq
    · unfold pqSendModelFor at hmod
      rcases hsess : st.session with _ | ⟨x, g_s⟩; · simp [hsess] at hmod
      rw [hsess] at hmod; dsimp only at hmod
      rcases hsp : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
          ((pqxdhSessionParamsFor W aA aB).sendAddrs g_s.party) c.stdin coinsVec.toList g_s.session with ⟨e | inner, s'⟩
      · cases e <;> simp [hsp] at hmod
      rw [hsp] at hmod; dsimp only at hmod
      rcases hrem : g_s.session.remoteIdentity with _ | remote; · simp [hrem] at hmod
      rw [hrem] at hmod; dsimp only at hmod
      cases ht : st.trusts remote; · simp [ht] at hmod
      simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
      rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
      exact pqDirInvFor_session_update_rk (g' := { g_s with session := s' }) hwf hdir hbo hparty hP hmy_eq hpr_eq
        hpeer_valid hklr ht (reachablePqxdhSessionFor_of_send (g_s := g_s) hwf_st hsess hsp)
        hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
        (fun h => by obtain ⟨_, ⟨_, hr⟩, _⟩ := h; rw [hcmd] at hr; cases hr)
  | recv peer =>
    have hcoins32 : c.coins.length = 32 := by rw [hcmd] at hcoins_len; exact hcoins_len
    rw [hcmd] at hguard; obtain ⟨hparty, hpeer_eq, hbun_eq, hrecv_guard⟩ := hguard
    obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ :=
      caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo hparty
    let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
    have htwin_of : ∀ s : HwBytes, c.stdin = s → IsFsTwin (pqRecvInputsFor W aA aB st s rc) i :=
      fun s hs => isFsTwin_pqInputsFor_noExtra W aA aB hpeer_valid hklr hdeq_d hin
        (by rw [hcmd, hpeer_eq, hpr_eq]) (fun _ _ hc => by cases hc) hbun_eq hs
        (keyToBytes32_bytesToKey32 hcoins32).symm
    let rf (s : HwBytes) := filesOf (pqRecvInputsFor W aA aB st s rc).files
    have hrej := fun {s : HwBytes} {code : Nat} {out : HwBytes} {files : DirectorySnapshot} {c₁ : Nat} (hc₁ : c₁ ≠ 0)
        (h : OutcomeDirReadEquiv (rf s) (filesOf i.files) (.exited c₁ [] (rf s)) (.exited code out files)) =>
      pqDirInvFor_after_reject_odeq hwf hdir hbo hparty hpeer_valid hklr hdeq_d hin
        hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hc₁ h
    have hstep_cap : ∀ {s : HwBytes} {o_exp : Outcome},
        CryptoVerification.SignalSession.OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
          (OutcomeDirReadEquiv (rf s) (filesOf i.files)
            (if s.length > stdinCapBytes then .exited 2 [] (rf s) else o_exp)) →
        (∀ code out files, ¬ s.length > stdinCapBytes →
          OutcomeDirReadEquiv (rf s) (filesOf i.files) o_exp (.exited code out files) →
          ∃ accepted', PqDirInvFor interp W ks (t.after ks c code out files) accepted') →
        (cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i) ∧
        ∀ code out files, elfRelKg elf i (some (.exited code out files)) →
          ∃ accepted', PqDirInvFor interp W ks (t.after ks c code out files) accepted' :=
      fun {s _} hres hcont => ⟨hpr hres, fun code out files hrel => by
        have hodeq := hex hrel hres
        by_cases hover : s.length > stdinCapBytes
        · simp only [hover, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
        · simp only [hover, ↓reduceIte] at hodeq; exact hcont code out files hover hodeq⟩
    have hrej2 : ∀ {s : HwBytes} {P : Prop} [Decidable P],
        CryptoVerification.SignalSession.OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
          (fun o => OutcomeDirReadEquiv (rf s) (filesOf i.files)
            (if P then .exited 2 [] (rf s) else .exited 1 [] (rf s)) o) →
        (cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i) ∧
        ∀ code out files, elfRelKg elf i (some (.exited code out files)) →
          ∃ accepted', PqDirInvFor interp W ks (t.after ks c code out files) accepted' :=
      fun hres => ⟨hpr hres, fun _ _ _ hrel => by
        have hodeq := hex hrel hres; split_ifs at hodeq <;> exact hrej (by omega) hodeq⟩
    unfold StdinBoundedKg at hsb; rw [hcmd] at hsb
    by_cases hw : ∃ body, c.stdin = wireWhisperTag :: body
    · obtain ⟨body, hstdin⟩ := hw
      refine hstep_cap (hext.extendedFor.recvWhisperFor hwf.2.1 st hwf_st body rc i (hsb.1 body hstdin)
        (htwin_of (wireWhisper :: body) (by rwa [wireWhisper_eq_wireWhisperTag]))) fun code out files _ hodeq => ?_
      rcases hmod : pqRecvWhisperModelFor W aA aB st body rc with _ | _ | ⟨st', pt⟩ <;> rw [hmod] at hodeq
      · exact False.elim hodeq
      · exact hrej (by omega) hodeq
      · unfold pqRecvWhisperModelFor at hmod
        rcases hsess : st.session with _ | ⟨x, g_s⟩; · simp [hsess] at hmod
        rw [hsess] at hmod; dsimp only at hmod
        rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | msg; · simp [htry] at hmod
        rw [htry] at hmod; dsimp only at hmod; unfold pqxdhSessionDecryptModelFor at hmod
        rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
            ((pqxdhSessionParamsFor W aA aB).expectedAddrs g_s.party) msg .whisper rc g_s.session with ⟨e | pt', s'⟩
        · cases e <;> simp [hdec] at hmod
        rw [hdec] at hmod; dsimp only at hmod
        rcases hrem : s'.remoteIdentity with _ | k; · simp [hrem] at hmod
        rw [hrem] at hmod; dsimp only at hmod
        cases ht : st.trusts k; · simp [ht] at hmod
        simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
        rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
        exact pqDirInvFor_session_update_rk (g' := { g_s with session := s' }) hwf hdir hbo hparty hP hmy_eq hpr_eq
          hpeer_valid hklr ht (reachablePqxdhSessionFor_of_recv (g_s := g_s) hwf_st hsess htry hdec)
          hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
          (fun h => h.2.2.1 (by rw [hstdin]; rfl))
    · have hnw_tag := head?_ne_of_not_cons hw
      have hlen_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw_tag
      have hcb : c.party = ks.bob :=
        hrecv_guard.elim (fun ⟨_, body', hwh, _⟩ => absurd ⟨body', hwh⟩ hw) (fun ⟨hb, _⟩ => hb)
      have hboF : t.bobOff = false := by
        cases h : t.bobOff with | false => rfl | true => exact absurd hcb (hbo h)
      have hB : PartyInvFor interp W ks accepted ks.bob st (t.dirs ks.bob) := hcb ▸ hP
      by_cases hpk : ∃ body, c.stdin = wirePrekey :: body
      · obtain ⟨body, hstdin⟩ := hpk
        have hbody_lt : body.length < 2 ^ 32 := by rw [hstdin, List.length_cons] at hlen_lt; omega
        have htwin := htwin_of _ hstdin
        rcases pksmParse_parsePreKey_cases body with ⟨hpnone, _⟩ | ⟨pm, q, hpm, hq, _⟩
        · exact hrej2 (hext.extendedFor.pksmParseNoneFor hwf.2.1 st hwf_st body rc i hbody_lt hpnone htwin)
        · by_cases hsm_ex : ∃ x g, st.session = some (x, g) ∧ SessMatchesPm (pqSessionOf x g) pm
          · obtain ⟨x, g_s, hsess, hsm⟩ := hsm_ex
            refine hstep_cap (hext.extendedFor.matchingPathBFor hwf.2.1 st x g_s body pm rc i hwf_st hsess
              hbody_lt hpm hsm htwin) fun code out files _ hodeq => ?_
            rw [← pqRecvMatchingFieldsModelFor_eq_pqRecvMatchingPmModelFor _ _ _ _ _ _ _ hq hpm] at hodeq
            unfold pqRecvMatchingFieldsModelFor at hodeq
            by_cases htrust : st.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true
            · simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hodeq
              by_cases hrem : g_s.session.remoteIdentity = some ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
              · simp only [hrem, ne_eq, not_true_eq_false, ↓reduceIte] at hodeq
                rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
                    ((pqxdhSessionParamsFor W aA aB).expectedAddrs g_s.party) q.inner .preKey rc g_s.session with ⟨res, s'⟩
                rw [hdec] at hodeq
                cases res with
                | error e => cases e with | panic => exact False.elim hodeq | _ => exact hrej (by omega) hodeq
                | ok pt =>
                  obtain ⟨hcode0, hout_pt, hB'⟩ := partyInvFor_of_promote_accept
                    hwf hB hsess (hcb ▸ hbnd) hbun_eq hcoins32 (hcb ▸ hin) hq htrust hdec hodeq
                  subst hcode0; subst hout_pt
                  have hrecB : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by
                    simpa [hsess] using records_of_partyInvFor hwf hB
                  have hdir_sess := dir_sessionPathOfPair_of_partyInvFor hwf hB; rw [hsess] at hdir_sess
                  have hnot_nm := (not_preKeyNoMatchKg_of_pqFieldsMatch hstdin hq hrecB rfl
                    ((hcb ▸ hbnd) _ _ hdir_sess) ((pqFieldsMatch_iff_sessMatchesPm x g_s hq hpm).mpr hsm)).2
                  exact ⟨accepted, (pqDirInvFor_of_promote_accept hwf hdir hcb hboF hnot_nm hB').1⟩
              · simp only [hrem, ne_eq, not_false_eq_true, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
            · simp only [Bool.eq_false_iff.mpr htrust, Bool.not_false, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
          · have hnsm : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm :=
              fun x g hs hsm => hsm_ex ⟨x, g, hs, hsm⟩
            cases hm_pk : pkToE? pm with
            | none =>
              exact hrej2 (hext.extendedFor.untypedRejectFor hwf.2.1 st hwf_st body pm rc i hbody_lt hpm hm_pk hnsm htwin)
            | some m =>
              have hpre : preKeyOfBody? body = some m := by
                rw [preKeyOfBody?_eq_pksmParse_bind_pkToE?, hpm]; exact hm_pk
              obtain ⟨q₁, hq₁, _, hminner, _⟩ := preKeyOfBody?_some_inv hpre
              cases Option.some.inj (hq.symm.trans hq₁)
              have hmlt : m.inner.length + 2048 < 2 ^ 32 :=
                hminner ▸ hsb.2.2.1 q (hstdin ▸ (by rw [parsePreKeyWire_wirePrekey_cons]; exact hq))
              cases hsess : st.session with
              | none =>
                refine hstep_cap (hext.extendedFor.validMatchFor defaultExtras hwf.2.1 st hwf_st body pm m rc i
                  hbody_lt hpm hm_pk hmlt (fun _ _ hs => by rw [hsess] at hs; cases hs) htwin) fun code out files _ hodeq => ?_
                have hst_none_eq : ({ st with session := none } : PqParty) = st := by
                  cases st; dsimp only at hsess ⊢; rw [hsess]
                rcases hmod : pqRecvPrekeyModelFor defaultExtras W aA aB st m rc with _ | _ | ⟨st', pt⟩ <;> rw [hmod] at hodeq
                · exact False.elim hodeq
                · exact hrej (by omega) hodeq
                · obtain ⟨hp', ⟨_, _, hklr'⟩, hpaths', accepted', hmkB⟩ := pqRecvPrekey_step_extract hwf hB (by rwa [hst_none_eq])
                  obtain ⟨_, _, hdeq_ok, hpub_ok⟩ := scrubDir_after_ok_noExtra W aA aB hpeer_valid hp' hklr' hpaths' hin hbun_eq hodeq
                  have hB' := hmkB _ (by simpa only [W, aA, aB, hp', hmy_eq, hpr_eq, hcb] using hdeq_ok) (hcb ▸ hpub_ok)
                  have hrec_none : t.records ks ks.bob = none := by have hr := records_of_partyInvFor hwf hB; rwa [hsess] at hr
                  exact ⟨accepted', pqDirInvFor_update_party hwf hdir hbo hparty
                    (by unfold CliTurnKg.after; simp [not_preKeyNoMatchKg_of_records_none hrec_none])
                    (hcb.symm ▸ hB') (fun hca => absurd (hca.symm.trans hcb) hwf.1)⟩
              | some xg =>
                rcases xg with ⟨x, g_s⟩
                have hnomatch : ¬ PqSessionMatches x g_s m := fun hsm =>
                  hnsm x g_s hsess ((pqFieldsMatch_iff_sessMatchesPm x g_s hq hpm).mp
                    ((pqFieldsMatch_iff_pqSessionMatches x g_s hq hpre).mpr hsm))
                have hres := hext.extendedFor.validOverFor defaultExtras hwf.2.1 st hwf_st x g_s hsess
                  body pm m rc i hbody_lt hpm hm_pk hmlt hnomatch htwin
                refine ⟨hpr hres, fun code out files hrel => ?_⟩
                obtain ⟨o₁, hcond, hodeq⟩ := hex hrel hres
                by_cases hover : (wirePrekey :: body).length > stdinCapBytes
                · simp only [hover, ↓reduceIte] at hcond; rw [hcond] at hodeq; exact hrej (by omega) hodeq
                · simp only [hover, ↓reduceIte] at hcond; obtain ⟨hmo₁, _⟩ := hcond
                  unfold OutcomeMatchesModelExceptPathFor at hmo₁
                  rcases hmod : pqRecvPrekeyModelFor defaultExtras W aA aB { st with session := none } m rc
                      with _ | _ | ⟨st', pt⟩ <;> rw [hmod] at hmo₁
                  · rw [hmo₁] at hodeq; exact False.elim hodeq
                  · rw [hmo₁] at hodeq; exact hrej (by omega) hodeq
                  · obtain ⟨hp', ⟨_, _, hklr'⟩, hpaths', accepted', hmkB⟩ := pqRecvPrekey_step_extract hwf hB hmod
                    obtain ⟨hcode0, _, d₀, hsame_d₀, hdeq_d₀, hpub_d₀⟩ := scrubDir_after_nomatch_ok W aA aB
                      hpeer_valid hp' hklr' hpaths' hin hbun_eq hmo₁ hodeq
                    have hB_d₀ := hmkB d₀ (by simpa only [W, aA, aB, hp', hmy_eq, hpr_eq, hcb] using hdeq_d₀) (hcb ▸ hpub_d₀)
                    have hrecB : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by
                      simpa [hsess] using records_of_partyInvFor hwf hB
                    have hnm_kg : PreKeyNoMatchKg ks t c :=
                      ⟨hcb, ⟨peer, hcmd⟩, hnw_tag, _, hrecB, hstdin ▸ not_eligible_of_not_pqFieldsMatch hwf_st hsess hq hpre hnomatch⟩
                    have hbo_t : (t.after ks c code out files).bobOff = true := by unfold CliTurnKg.after; simp [hcode0, hnm_kg]
                    have hsp_eq : sessionFile (addrOfParty aA aB st.party.other) = sessionPathOfPair ks.alice aA aB ks.bob := by
                      unfold sessionPathOfPair; rw [hpr_eq, hcb]
                    refine ⟨accepted', ?_, ⟨st', ?_⟩, fun q hqa hqb => by simpa [CliTurnKg.after, hcb, hqb] using hdir.2.2 q hqa hqb⟩
                    · obtain ⟨stA, hA⟩ := hdir.1
                      exact ⟨stA, by simpa [CliTurnKg.after, hcb, hwf.1] using partyInvFor_alice_accepted_mono hwf hA⟩
                    · unfold PqBobInvFor; rw [hbo_t]; simp only [↓reduceIte, CliTurnKg.after, hcb]
                      exact ⟨d₀, hB_d₀, fun q hq => hsame_d₀ q (by rwa [hsp_eq])⟩
      · exact hrej2 (hext.extendedFor.recvOtherFor hwf.2.1 st hwf_st c.stdin rc i hlen_lt
          (by rwa [wireWhisper_eq_wireWhisperTag]) (head?_ne_of_not_cons hpk) (htwin_of c.stdin rfl))

private theorem cliElfProgressKeygen_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) : CliElfProgressKeygen elf := by
  refine ⟨cliElfProgressKeygen_boot hext, fun interp hextC hmatch ks hwf kb t hreach c i hval hin => ?_⟩
  have hdir_ex : ∃ accepted, PqDirInvFor interp realPEParams ks t accepted := by
    clear c i hval hin
    induction hreach with
    | init =>
      exact ⟨[], (pqDirInvFor_of_boot (keygenRunMatchesModel_of_extendedCorrect hext)
        interp hextC hmatch ks hwf kb).1⟩
    | clear p _ ih => obtain ⟨accepted, hdir⟩ := ih; exact ⟨accepted, pqDirInvFor_clear hwf p hdir⟩
    | step _ hval hin hrel ih =>
      obtain ⟨accepted, hdir⟩ := ih
      exact (progress_and_step_of_pqDirInvFor hext hwf kb hdir hval hin).2 _ _ _ hrel
  exact (progress_and_step_of_pqDirInvFor hext hwf kb hdir_ex.choose_spec hval hin).1

/-! ## 3. Whole-Trace Five-Slot Refinement Driver & Top-Level Assembly (`S07`) -/

private theorem cliTracesKeygen_refines_step {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hmod : KeygenRunMatchesModel Rel) (hextC : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks) (hpost : PostBootCliCorrectFor Rel)
    {t : CliTurnKg} {evs_suf : List CliEventKg}
    (htr : CliTracesKeygen Rel kyber1024KeyPair ks kb.rawDirB t evs_suf) :
    ∀ (evs_pre : List CliEventKg) (accepted : List HwBytes),
      StepInvKg interp ks kb t evs_pre accepted →
      InvertsGuardedKeygen interp kyber1024KeyPair ks (evs_pre ++ evs_suf) →
      (∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) g ss vis (evs_pre ++ evs_suf)) ∨
      CollisionAfterExplainedPrefixKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) (evs_pre ++ evs_suf) := by
  induction htr with
  | done _ =>
    intro evs_pre _ hinv _
    rw [List.append_nil]; obtain ⟨g, ss, vis, hE, _⟩ := hinv.witness
    exact Or.inl ⟨g, ss, vis, hE⟩
  | @clear t evs_rest p _ ih =>
    intro evs_pre accepted hinv hinvG
    have hassoc : evs_pre ++ .clear p :: evs_rest = (evs_pre ++ [.clear p]) ++ evs_rest := by simp [List.append_assoc]
    rw [hassoc] at hinvG ⊢
    exact ih (evs_pre ++ [.clear p]) accepted (stepInvKg_clear hwf p hinv) hinvG
  | @breakInvert t e evs_rest hbi _ ih =>
    intro evs_pre accepted hinv hinvG
    have hassoc : evs_pre ++ .env e :: evs_rest = (evs_pre ++ [.env e]) ++ evs_rest := by simp [List.append_assoc]
    rw [hassoc] at hinvG ⊢
    exact ih (evs_pre ++ [.env e]) accepted (stepInvKg_breakInvert hwf hbi (invertsGuardedKeygen_prefix hinvG) hinv) hinvG
  | @step t leaks c i code out files evs_rest hleaks hvc hin hrun _ ih =>
    intro evs_pre accepted hinv hinvG
    have hassoc : evs_pre ++ (leaks ++ .run (runEventOfKg c (some (code, out))) :: evs_rest) =
        ((evs_pre ++ leaks) ++ [.run (runEventOfKg c (some (code, out)))]) ++ evs_rest := by simp [List.append_assoc]
    rw [hassoc] at hinvG ⊢
    have hinvL := stepInvKg_leaks hwf hleaks hinv
    have hstep :
        (∃ accepted', StepInvKg interp ks kb (t.after ks c code out files)
          ((evs_pre ++ leaks) ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
        ∃ g ss vis,
          ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis (evs_pre ++ leaks) ∧
          NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp)
            g ss vis (evs_pre ++ leaks) (runEventOfKg c (some (code, out))) := by
      cases hcmd : c.cmd with
      | keygen _ _ => have h := hvc.2.2.2.2; rw [hcmd] at h; exact False.elim h
      | init peer dir =>
        exact Or.inl ⟨accepted, Symbolic.Proofs.Keygen.SlotInit.stepInvKg_alice_init hwf hextC hmatch hmod hpost hinvL hvc hcmd hin hrun⟩
      | send peer =>
        exact Or.inl ⟨accepted, Symbolic.Proofs.Keygen.SlotSend.send_step_explained hextC hmatch hwf hpost hinvL hvc hcmd hin hrun⟩
      | recv peer =>
        by_cases hw : ∃ body, c.stdin = wireWhisperTag :: body
        · obtain ⟨body, hstdin⟩ := hw
          exact (recv_whisper_step_explained hextC hmatch hwf hpost hinvL hvc hcmd hstdin hin hrun).imp
            (fun hok => ⟨accepted, hok⟩) id
        · have hnw := head?_ne_of_not_cons hw
          have hbob : c.party = ks.bob := by
            have h := hvc.2.2.2.2; rw [hcmd] at h
            exact h.2.2.2.elim (fun ⟨_, body', hst, _⟩ => absurd ⟨body', hst⟩ hw) (fun ⟨hb, _⟩ => hb)
          by_cases hprom : ∃ (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
              (body' : HwBytes) (q : PreKeyFields),
              PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) ∧
              stB.session = some (x, g_s) ∧ c.stdin = wirePrekeyTag :: body' ∧
              parsePreKey body' = some q ∧ PqFieldsMatch x g_s q
          · obtain ⟨stB, x, g_s, body', q, hB, hsess, hst_pk, hq, hpm⟩ := hprom
            exact (recv_prekey_prom_step_explained hextC hmatch hpost hwf hinvL hvc hbob hcmd hst_pk hin hrun hB hsess hq hpm).imp
              (fun hok => ⟨accepted, hok⟩) id
          · exact Symbolic.Proofs.Keygen.SlotRecvNo.recv_prekey_no_step_explained hextC hmatch hpost hwf hinvL hvc hbob hcmd hnw
              (fun stB x g_s body' q hB hsess hst_pk hq hpm => hprom ⟨stB, x, g_s, body', q, hB, hsess, hst_pk, hq, hpm⟩) hin hrun
    rcases hstep with ⟨accepted', hinv'⟩ | ⟨g, ss, vis, hE, hN⟩
    · exact ih ((evs_pre ++ leaks) ++ [.run (runEventOfKg c (some (code, out)))]) accepted' hinv' hinvG
    · exact Or.inr ⟨evs_pre ++ leaks, runEventOfKg c (some (code, out)), evs_rest, g, ss, vis, by simp [List.append_assoc], hE, hN⟩
  | @stop t leaks c _ _ hleaks _ _ _ _ =>
    intro evs_pre accepted hinv _
    obtain ⟨g, ss, vis, hE, _⟩ := stepInvKg_aborted_run (c := c) (stepInvKg_leaks hwf hleaks hinv)
    exact Or.inl ⟨g, ss, vis, by simpa [List.append_assoc] using hE⟩

/-- Admissibility of the real ELF primitives under `ExternContractsHoldKeygen` and
`RealPrimsMatchKg`. -/
theorem real_prims_admissible_kg_proof : RealPrimsAdmissibleKg := by
  obtain ⟨interp, hExt, hMatch⟩ := real_prims_admissible_witness
  exact ⟨interp, hExt, hMatch⟩

/-- Parametric Wave-3 directory-opaque trace refinement and progress: lifts
`CliExtendedBinaryCorrect bytes` (with `keygen` and `DirReadEquiv` from `C19`) to
`CompRefinesCliKeygenBinary bytes` with closed `realOpaqueSem`. -/
theorem comp_refines_cli_keygen_of_extendedCorrect {bytes : List (BitVec 8)}
    (hext : CliExtendedBinaryCorrect bytes) :
    CompRefinesCliKeygenBinary bytes := by
  obtain ⟨elf, hparse, hextElf⟩ := hext
  have hmod := keygenRunMatchesModel_of_extendedCorrect hextElf
  have hpost := postBootCliCorrectFor_of_extendedCorrect hextElf
  refine ⟨real_prims_admissible_kg_proof, elf, hparse, cliElfProgressKeygen_of_extendedCorrect hextElf, ?_⟩
  intro interp hextC hmatch ks hwf kb; dsimp only; intro evs htr hinv
  have h0 := stepInvKg_init hmod interp hextC hmatch ks hwf kb
  simpa using cliTracesKeygen_refines_step hmod hextC hmatch hwf hpost htr [] [] h0 (by simpa using hinv)

/-- Parametric refinement-preservation transfer for directory-opaque `keygen` runs: derives
`SignalSessionSecure bytes` from `AllModelSecurityQueriesHold` and
`CompRefinesCliKeygenBinary bytes`. -/
theorem signal_session_secure_keygen_of_refines {bytes : List (BitVec 8)}
    (hmodel : AllModelSecurityQueriesHold)
    (href : CompRefinesCliKeygenBinary bytes) :
    SignalSessionSecure bytes := by
  obtain ⟨hadm, elf, hparse, hprog, hrefFor⟩ := href
  exact ⟨hadm, elf, hparse, hprog, comp_refinement_preservation_cli_keygen _ hmodel hrefFor⟩

end Symbolic.Proofs.Keygen.RefinementKeygen
