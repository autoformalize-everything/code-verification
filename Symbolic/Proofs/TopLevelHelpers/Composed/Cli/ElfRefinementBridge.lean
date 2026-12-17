/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Cli.SpecDefs
public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.ElfRealGuardBridge
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ModelV2SlotsBase
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.PksmParseEquiv
import Symbolic.Proofs.Swarm.CREF.Cli.DirCodecBridge
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers

/-!
# Layout-Generic Symbolic CLI Refinement Bridge

Lifts `CliExtendedBinaryCorrect bytes` (`LibsignalBinary.UntrustedSpecs.Cli`) across the symbolic
protocol model-to-ELF simulation (`Symbolic.Proofs.Swarm.CREF.Cli.*`) to conclude
`CliElfProgressGuarded` and `CompRefinesCliForAt` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfRefinementBridge

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (PEParams initiateTapeLen wirePrekey wireWhisper)
open CryptoVerification.SignalSession
  (CliHooks CliReachesSampleNttStuck Inputs Outcome OutcomeOrExcusedAbort bundleDir cliRun encodeDir
   filesOf partyAddress pkToE? pksmParse pqRecvInputs pqSendInputs realPEParams)
open DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF)
open DY.Libsignal.Composed.Refinement.Cli
  (CliElfProgressGuarded CliReachable CliTurn CompRefinesCliForAt ExternContractsHoldCli FilesVisible
   HooksMatchPlaced InputsEquiv InputsFor ModelAgree PqModelPostB2 StdinBounded coinsLen
   comp_refines_cli_model_b2_real elfRelGuarded initDirs parseBundleFiles peerOf pqInitInputsF
   pqTurnSim1A_step_b2 preKeyOfBody? realCliHooks runFnToRelation traces_transfer_sim)
open DY.Libsignal.Composed.Refinement.Cli.ParD3 (
  PqTurnSim1A bundleTyped_of_parseBundleFiles caller_st_of_validCall
  parsePreKeyWire_wirePrekey_cons pqFieldsMatch_iff_pqSessionMatches pqTurnSim1A_clearSession
  pqTurnSim1A_init preKeyOfBody?_some_inv regularFileList_of_bundleFilesFlat
  wireWhisper_eq_wireWhisperTag
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.UntrustedSpecs.Cli (
  BundleReadWithinCap CliExtendedBinaryCorrect CliExtendedElfCorrect SessMatchesPm
  pqInitInputsFRaw pqSessionOf
)
open Symbolic.Proofs.Refinement.Composed.Cli (pksmParse_parsePreKey_cases)
open Symbolic.Proofs.Refinement.Composed.Cli.ElfRealGuardBridge (
  pqModelPostB2_of_dirs_and_model_guard traceInv_of_real_postB2
)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers (
  defaultExtras exited_of_outcomeOrExcusedAbort exited_of_outcomeOrExcusedAbort_self
  filesVisibleRaw_of_filesVisible filesVisibleRaw_pqInitInputs filesVisibleRaw_pqRecvInputs
  filesVisibleRaw_pqSendInputs loadableFiles_of_filesVisible parseBundleFiles_eq_parseBundleDir
  pqFieldsMatch_iff_sessMatchesPm pqRecvMatchingFieldsModel_eq_pqRecvMatchingPmModel
  preKeyOfBody?_eq_pksmParse_bind_pkToE? progress_of_outcomeOrExcusedAbort
  progress_of_outcomeOrExcusedAbort_self
)
open Symbolic.Swarm.CREF.Cli (
  bundleTyped_iff_exists_bundleE initDirs_interpOfParams inputsEquiv_pqInputs
  inputsEquiv_pqRecvInputs inputsEquiv_pqSendInputs interpOfParams keyToBytes32_bytesToKey32
  modelAgree_interpOfParams peerOf_eq_addrE_other records_of_pqPartyInv
)

private theorem pqModelPostB2_of_extendedCorrect {elf : ElfImage}
    (hext : CliExtendedElfCorrect elf) (interp : ExternInterpretation)
    {i : Inputs} {o : Outcome} (hvis : FilesVisible i.files) (hr : cliRun elf i = some o) :
    PqModelPostB2 interp realPEParams i o := by
  have hvisR := filesVisibleRaw_of_filesVisible hvis
  have hload := loadableFiles_of_filesVisible hvis
  have exRecv : ∀ {st s rc Pred},
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf)
        (pqRecvInputs realPEParams st s rc) Pred →
      InputsEquiv i (pqRecvInputs realPEParams st s rc) → Pred o :=
    fun hup heq => exited_of_outcomeOrExcusedAbort hr hup heq hvis
      (filesVisibleRaw_pqRecvInputs realPEParams _ _ _)
  have exRecvCap : ∀ {st s rc} {P1 P2 : Outcome → Prop} {n m : Nat},
      n ≤ m →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf)
        (pqRecvInputs realPEParams st s rc) (fun o => if n > m then P1 o else P2 o) →
      InputsEquiv i (pqRecvInputs realPEParams st s rc) → P2 o :=
    fun hle hup heq => by
      have hout := exRecv hup heq
      simpa only [Nat.not_lt.mpr hle, ↓reduceIte] using hout
  have exRecvCapEq : ∀ {st s rc} {o1 o2 : Outcome} {n m : Nat},
      n ≤ m →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf)
        (pqRecvInputs realPEParams st s rc) (fun x => x = if n > m then o1 else o2) →
      InputsEquiv i (pqRecvInputs realPEParams st s rc) → o = o2 :=
    fun hle hup heq => by
      have hout := exRecv hup heq
      simpa only [Nat.not_lt.mpr hle, ↓reduceIte] using hout
  have pmOfParse : ∀ {body q},
      DY.Libsignal.Composed.Refinement.parsePreKey body = some q →
      ∃ pm, pksmParse body = some pm := by
    intro body q hq
    rcases pksmParse_parsePreKey_cases body with ⟨_, hn⟩ | ⟨pm, _, hpm, _, _⟩
    · cases hq.symm.trans hn
    · exact ⟨pm, hpm⟩
  have pmOfPre : ∀ {body m}, preKeyOfBody? body = some m →
      ∃ pm, pksmParse body = some pm ∧ pkToE? pm = some m := by
    intro body m hm
    have hb := (preKeyOfBody?_eq_pksmParse_bind_pkToE? body).symm.trans hm
    cases hpm : pksmParse body with
    | none => rw [hpm] at hb; cases hb
    | some pm => rw [hpm] at hb; exact ⟨pm, rfl, hb⟩
  exact
    { init := fun X st b t hwf hsess heq => by
        have hout := exited_of_outcomeOrExcusedAbort hr
          (((hext.pqxdh_correct X).1 st hwf).1 b t hsess) heq hvis
          (filesVisibleRaw_pqInitInputs realPEParams st b t)
        exact hout
      send := fun st m coins hwf hlen heq => by
        have hout := exited_of_outcomeOrExcusedAbort hr
          (((hext.pqxdh_correct defaultExtras).1 st hwf).2.1 m coins hlen) heq hvis
          (filesVisibleRaw_pqSendInputs realPEParams st m coins)
        exact hout
      recvWhisper := fun st body rc hwf hlen heq =>
        exRecv (((hext.pqxdh_correct defaultExtras).1 st hwf).2.2.1 body rc hlen) heq
      recvPrekey := fun X st m rc hwf hlen hmatch heq =>
        exRecv (((hext.pqxdh_correct X).1 st hwf).2.2.2.1 m rc hlen hmatch) heq
      recvPrekeyNoMatch := fun X st x g m rc hwf hsess hlen hnm heq =>
        exRecv ((hext.pqxdh_correct X).2.1 st hwf x g hsess m rc hlen hnm) heq
      recvOther := fun st c rc hwf hlen hw hp heq =>
        exRecv (((hext.pqxdh_correct defaultExtras).1 st hwf).2.2.2.2.1 c rc hlen hw hp) heq
      recvPrekeyNoMatchSession := fun X st x g m rc hwf hsess hlen hcap hnm heq =>
        (exRecvCap hcap (hext.canonicalNoMatch X st hwf x g hsess m rc hlen hnm) heq).2
      recvOverStdinCap := fun st body rc hwf hlen hover heq =>
        exRecv (hext.recvOverStdinCap st hwf body rc hlen hover) heq
      recvPrekeyReject := fun st body rc hwf hlen hcap hnone heq => by
        have hpn : pksmParse body = none := by
          rcases pksmParse_parsePreKey_cases body with ⟨hp, _⟩ | ⟨_, _, _, hq, _⟩
          · exact hp
          · cases hnone.symm.trans hq
        exact exRecvCapEq hcap (hext.pksmParseNone st hwf body rc hlen hpn) heq
      recvPrekeyUntyped := fun st body _ rc hwf hlen hcap hq hnone hnm heq => by
        obtain ⟨pm, hpm⟩ := pmOfParse hq
        have hu : pkToE? pm = none := by
          simpa [hpm] using (preKeyOfBody?_eq_pksmParse_bind_pkToE? body).symm.trans hnone
        have hnsm : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm :=
          fun x g hs hsm => hnm x g hs ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mpr hsm)
        exact exRecvCapEq hcap (hext.untypedReject st hwf body pm rc hlen hpm hu hnsm) heq
      recvPrekeyMatching := fun st x g body _ rc hwf hsess hlen hcap hq hfm heq => by
        obtain ⟨pm, hpm⟩ := pmOfParse hq
        rw [pqRecvMatchingFieldsModel_eq_pqRecvMatchingPmModel realPEParams st x g rc hq hpm]
        exact exRecvCapEq hcap
          (hext.matchingPathB st x g body pm rc hwf hsess hlen hpm
            ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mp hfm)) heq
      recvPrekeyParsed := fun X st body m rc hwf hlen hcap hm hinner hmatch heq => by
        obtain ⟨pm, hpm, hb⟩ := pmOfPre hm
        exact exRecvCapEq hcap
          (hext.validMatch X st hwf body pm m rc hlen hpm hb hinner hmatch) heq
      recvPrekeyParsedNoMatch := fun X st x g body m rc hwf hsess hlen hcap hm hinner hnm heq => by
        obtain ⟨pm, hpm, hb⟩ := pmOfPre hm
        exact exRecvCap hcap
          (hext.validOver X st hwf x g hsess body pm m rc hlen hpm hb hinner hnm) heq
      initFiles := fun X st files b t hwf hsess hb hcap hparse heq => by
        have hEq := exited_of_outcomeOrExcusedAbort_self hr
          (hext.initFiles X st files b t i heq hvisR hload hwf hsess hb hcap
            ((parseBundleFiles_eq_parseBundleDir (filesOf files)).symm.trans hparse))
        have hEq' : o = CryptoVerification.SignalSession.pqxdhExpectedOutcome realPEParams
            (pqInitInputsF realPEParams st files t)
            (CryptoVerification.SignalSession.pqInitModel X realPEParams st b t) := hEq
        rw [← hEq']; cases o with
        | aborted => trivial
        | exited _ _ _ => exact ⟨rfl, rfl, fun _ => rfl⟩
      initOverFileCap := fun st files t hwf hsess hb hover heq => by
        have hout := exited_of_outcomeOrExcusedAbort_self hr
          (hext.initOverFileCap st files t i heq hvisR hload hwf hsess hb hover)
        exact hout
      initReject := fun st files t hwf hsess hb hparse heq => by
        have hout := exited_of_outcomeOrExcusedAbort_self hr
          (hext.initReject st files t i heq hvisR hload hwf hsess hb
            ((parseBundleFiles_eq_parseBundleDir (filesOf files)).symm.trans hparse))
        exact hout }

private theorem reachable_pqTurnSim1A {elf : ElfImage} (hextElf : CliExtendedElfCorrect elf)
    {interp : ExternInterpretation} (hext : ExternContractsHoldCli interp)
    {W : CliHooks} (hAgreePlaced : HooksMatchPlaced interp W)
    {r : ProtocolSetup} (hr : ProtocolSetupWF r) {t : CliTurn}
    (ht : CliReachable (elfRelGuarded elf interp W) interp r
      (CliTurn.init (initDirs interp r)) t) :
    ∃ t_clean accepted,
      PqTurnSim1A (interpOfParams interp ⟨W.C, W.Q⟩) ⟨W.C, W.Q⟩ r t t_clean accepted := by
  let P : PEParams := ⟨W.C, W.Q⟩
  have hMA : ModelAgree interp P := hAgreePlaced.1
  induction ht with
  | init =>
    rw [congrFun (initDirs_interpOfParams interp P).symm r]
    exact ⟨_, [], pqTurnSim1A_init hr ((modelAgree_interpOfParams interp P).mpr hMA)⟩
  | clear p _ ih =>
    obtain ⟨_, _, hsim⟩ := ih; exact ⟨_, _, pqTurnSim1A_clearSession p hr hsim⟩
  | @step t c i code out files _ hval hin hRel ih =>
    obtain ⟨_, _, hsim⟩ := ih
    exact pqTurnSim1A_step_b2 hext hMA hr hsim hval hin
      (pqModelPostB2_of_dirs_and_model_guard hRel.2.1 hRel.2.2
        (pqModelPostB2_of_extendedCorrect hextElf interp hin.2.2.2.2 hRel.1))

private theorem head?_ne_of_not_cons {α : Type} {xs : List α} {a : α}
    (h : ¬ ∃ tl, xs = a :: tl) : xs.head? ≠ some a := by
  cases xs with
  | nil => simp
  | cons _ tl => intro hh; exact h ⟨tl, Option.some.inj hh ▸ rfl⟩

private theorem cliElfProgress_of_extendedCorrect {elf : ElfImage}
    (hextElf : CliExtendedElfCorrect elf) : CliElfProgressGuarded elf := by
  intro interp hext W hAgreePlaced r hr t hreach c i hval hin hreal
  let P : PEParams := ⟨W.C, W.Q⟩
  have hP₀ : ({ C := realCliHooks.C, Q := realCliHooks.Q } : PEParams) = realPEParams := rfl
  obtain ⟨_, _, hsim⟩ := reachable_pqTurnSim1A hextElf hext hAgreePlaced hr hreach
  obtain ⟨_, st, hinv, hwf⟩ := caller_st_of_validCall hr hsim hval
  obtain ⟨hcoins, hsb, _, _, hguard⟩ := hval
  have hvis : FilesVisible i.files := hin.2.2.2.2
  have hi_enc : InputsFor c (filesOf (encodeDir P st)) i := by rwa [hinv.dir_eq] at hin
  have hpeer' : peerOf r c.party = partyAddress st.party.other := by
    rw [peerOf_eq_addrE_other, ← hinv.party_eq]
  cases hm : c.cmd with
  | keygen _ _ => rw [hm] at hguard; exact hguard.elim
  | init peer dir =>
    rw [hm] at hcoins hguard
    obtain ⟨halice, rfl, rfl, hstdin, hrec_none, hflat, _⟩ := hguard
    have hsess_none : st.session = none := by
      have hrec_eq : t.records r r.alice = _ := halice ▸ records_of_pqPartyInv hinv
      rw [hrec_none] at hrec_eq; cases hs : st.session <;> simp [hs] at hrec_eq ⊢
    let tape : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins⟩
    have heq_f : InputsEquiv i (pqInitInputsF P st c.bundle tape) := by
      have heq0 := inputsEquiv_pqInputs hi_enc (regularFileList_of_bundleFilesFlat hflat) rfl
      have hpeerA : peerOf r r.alice = partyAddress st.party.other := halice ▸ hpeer'
      unfold pqInitInputsF; rwa [hm, hpeerA, hstdin] at heq0
    obtain ⟨henc, hwf₀⟩ := hreal.1 st (.init _ bundleDir) _ _ _ hwf ⟨rfl, hflat⟩ heq_f
    have hinp_f : pqInitInputsF P st c.bundle tape =
        pqInitInputsFRaw realPEParams st c.bundle tape := by
      unfold pqInitInputsF pqInitInputsFRaw CryptoVerification.SignalSession.pqInputs
      rw [henc, hP₀]
    have heq_f₀ := hinp_f ▸ heq_f
    have hvisR := filesVisibleRaw_of_filesVisible hvis
    have hload := loadableFiles_of_filesVisible hvis
    cases hp : parseBundleFiles (filesOf c.bundle) with
    | none =>
      exact progress_of_outcomeOrExcusedAbort_self (hextElf.initReject st c.bundle tape i
        heq_f₀ hvisR hload hwf₀ hsess_none hflat
        ((parseBundleFiles_eq_parseBundleDir (filesOf c.bundle)).symm.trans hp))
    | some pb =>
      obtain ⟨b, rfl⟩ := (bundleTyped_iff_exists_bundleE pb).mp (bundleTyped_of_parseBundleFiles hp)
      have hp_dir := (parseBundleFiles_eq_parseBundleDir (filesOf c.bundle)).symm.trans hp
      by_cases hcap : BundleReadWithinCap (filesOf c.bundle) bundleDir
      · exact progress_of_outcomeOrExcusedAbort_self (hextElf.initFiles defaultExtras st c.bundle
          b tape i heq_f₀ hvisR hload hwf₀ hsess_none hflat hcap hp_dir)
      · exact progress_of_outcomeOrExcusedAbort_self (hextElf.initOverFileCap st c.bundle tape i
          heq_f₀ hvisR hload hwf₀ hsess_none hflat hcap)
  | send peer =>
    have hsb' : c.stdin.length < 2 ^ 32 := by simpa [StdinBounded, hm] using hsb
    rw [hm] at hcoins hguard
    obtain ⟨_, rfl, hbun, _, _⟩ := hguard
    let coins : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins⟩
    have heq := inputsEquiv_pqSendInputs (coins := coins) hi_enc (hpeer' ▸ hm) hbun rfl
    obtain ⟨henc, hwf₀⟩ := hreal.1 st _ _ _ _ hwf rfl heq
    have hinp_s : pqSendInputs P st c.stdin coins = pqSendInputs realPEParams st c.stdin coins := by
      unfold pqSendInputs CryptoVerification.SignalSession.pqInputs; rw [henc, hP₀]
    exact progress_of_outcomeOrExcusedAbort
      (((hextElf.pqxdh_correct defaultExtras).1 st hwf₀).2.1 c.stdin coins hsb')
      (hinp_s ▸ heq) hvis (filesVisibleRaw_pqSendInputs realPEParams st c.stdin coins)
  | recv peer =>
    have hcoins' : c.coins.length = 32 := by simpa [coinsLen, hm] using hcoins
    have hguard' := hguard; rw [hm] at hguard'
    obtain ⟨_, rfl, hbun, _⟩ := hguard'
    let rc := CryptoGames.HKDF.bytesToKey32 c.coins
    have heq_recv := inputsEquiv_pqRecvInputs hi_enc (hpeer' ▸ hm) hbun
      (keyToBytes32_bytesToKey32 hcoins').symm
    obtain ⟨henc, hwf₀⟩ := hreal.1 st _ _ _ _ hwf rfl heq_recv
    have hinp_r : pqRecvInputs P st c.stdin rc = pqRecvInputs realPEParams st c.stdin rc := by
      unfold pqRecvInputs CryptoVerification.SignalSession.pqInputs; rw [henc, hP₀]
    have heq_recv₀ := hinp_r ▸ heq_recv
    unfold StdinBounded at hsb; rw [hm] at hsb
    by_cases hw : ∃ body, c.stdin = wireWhisperTag :: body
    · obtain ⟨body, hstdin⟩ := hw
      have hstdin_w : c.stdin = wireWhisper :: body := by rwa [wireWhisper_eq_wireWhisperTag]
      exact progress_of_outcomeOrExcusedAbort
        (((hextElf.pqxdh_correct defaultExtras).1 st hwf₀).2.2.1 body rc (hsb.1 body hstdin))
        (hstdin_w ▸ heq_recv₀) hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st (wireWhisper :: body) rc)
    · have hnw_tag := head?_ne_of_not_cons hw
      have hlen_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw_tag
      by_cases hpk : ∃ body, c.stdin = wirePrekey :: body
      · obtain ⟨body, hstdin⟩ := hpk
        have hbody_lt : body.length < 2 ^ 32 := by
          rw [hstdin, List.length_cons] at hlen_lt; omega
        have progB : ∀ {Pred},
            OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf)
              (pqRecvInputs realPEParams st (wirePrekey :: body) rc) Pred →
            cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i :=
          fun hup => progress_of_outcomeOrExcusedAbort hup (hstdin ▸ heq_recv₀) hvis
            (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: body) rc)
        rcases pksmParse_parsePreKey_cases body with ⟨hpnone, _⟩ | ⟨pm, q, hpm, hq, _⟩
        · exact progB (hextElf.pksmParseNone st hwf₀ body rc hbody_lt hpnone)
        · by_cases hsm_ex : ∃ x g, st.session = some (x, g) ∧ SessMatchesPm (pqSessionOf x g) pm
          · obtain ⟨x, g, hsess, hsm⟩ := hsm_ex
            exact progB (hextElf.matchingPathB st x g body pm rc hwf₀ hsess hbody_lt hpm hsm)
          · have hnsm : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm :=
              fun x g hs hsm => hsm_ex ⟨x, g, hs, hsm⟩
            cases hm_pk : pkToE? pm with
            | none =>
              exact progB (hextElf.untypedReject st hwf₀ body pm rc hbody_lt hpm hm_pk hnsm)
            | some m =>
              have hpre : preKeyOfBody? body = some m := by
                rw [preKeyOfBody?_eq_pksmParse_bind_pkToE?, hpm]; exact hm_pk
              obtain ⟨q₁, hq₁, _, hminner, _⟩ := preKeyOfBody?_some_inv hpre
              cases Option.some.inj (hq.symm.trans hq₁)
              have hmlt : m.inner.length + 2048 < 2 ^ 32 :=
                hminner ▸ hsb.2.2.1 q (hstdin ▸ by rwa [parsePreKeyWire_wirePrekey_cons])
              cases hsess : st.session with
              | none =>
                exact progB (hextElf.validMatch defaultExtras st hwf₀ body pm m rc hbody_lt hpm
                  hm_pk hmlt (fun _ _ hs => by rw [hsess] at hs; cases hs))
              | some xg =>
                rcases xg with ⟨x, g⟩
                exact progB (hextElf.validOver defaultExtras st hwf₀ x g hsess body pm m rc
                  hbody_lt hpm hm_pk hmlt fun hsm => hnsm x g hsess
                    ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mp
                      ((pqFieldsMatch_iff_pqSessionMatches x g hq hpre).mpr hsm)))
      · exact progress_of_outcomeOrExcusedAbort
          (((hextElf.pqxdh_correct defaultExtras).1 st hwf₀).2.2.2.2.1 c.stdin rc hlen_lt
            (by rwa [wireWhisper_eq_wireWhisperTag]) (head?_ne_of_not_cons hpk))
          heq_recv₀ hvis (filesVisibleRaw_pqRecvInputs realPEParams st c.stdin rc)

/-- Real-primitive symbolic model-to-ELF bridge: lifts `CliExtendedBinaryCorrect bytes` to
`CliElfProgressGuarded elf` and `CompRefinesCliForAt` at `elfRelGuarded elf · realCliHooks` with
real SPQR V1 semantics (`withRealSpqr`). -/
theorem compRefinesCliReal_exists_of_extendedCorrect {bytes : List (BitVec 8)}
    (hext : CliExtendedBinaryCorrect bytes) :
    ∃ elf : ElfImage, ElfImage.parse bytes = .ok elf ∧
      CliElfProgressGuarded elf ∧
      CompRefinesCliForAt (fun interp => elfRelGuarded elf interp realCliHooks) := by
  rcases hext with ⟨elf, hparse, hextElf⟩
  refine ⟨elf, hparse, cliElfProgress_of_extendedCorrect hextElf, fun interp hextC hmatch r hr => ?_⟩
  obtain ⟨T, hS⟩ := comp_refines_cli_model_b2_real interp hextC hmatch r hr
  obtain ⟨I, hI0, hI⟩ := traceInv_of_real_postB2 (Rel₀ := runFnToRelation (cliRun elf))
    (P := ⟨realCliHooks.C, realCliHooks.Q⟩) (P₀ := realPEParams) hextC hmatch hr
    (fun hvis hRel => pqModelPostB2_of_extendedCorrect hextElf interp hvis hRel)
  exact ⟨T, fun evs htr hinv => hS evs (traces_transfer_sim hI.toTraceSim ⟨rfl, hI0⟩ htr) hinv⟩

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfRefinementBridge
