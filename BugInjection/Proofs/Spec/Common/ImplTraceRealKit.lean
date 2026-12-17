/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.Common443.CompRPlantWire
public import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Shared Real-Primitive Direct-ELF 3-Call Prefix & Session Helpers

Provides reusable building blocks for 3-call and 4-call real-primitive direct-ELF `ImplHalf`
builders sharing the `ssCall0`/`ssCall1`/`ssCall2` prefix:
- `pqRatchetMatches` and `pqFromHonest_of_pqRatchetMatches` / `pqFromHonest_ssC1Out_of_pqRatchetMatches`;
- `bobSessPath`, `nat_repr_one`, `sessionFile_{alice,bob}Uuid_eq`, `sessionPathOf_{alice,bob}_eq`,
  `filesOf_{alice,bob}SessPath_eq`, `hbBobBaseFiles_no_session`;
- `cliTurn_mk_eq`, `after_bob_mkTurn_real`, `after_bob_exit1_mkTurn_real`, `inputsEquiv_of_eq`;
- `sentWireFast_head_ne_whisper`, `sentWireFast_pqFromHonest`, `ssCall2_sentWireFast_evRecv`;
- `ss_cliTraces_real_prefix3`, `ss_impl_half_real_pinned_prefix3`, `ss_impl_half_real_prefix3`,
  and `ss_impl_half_real_pinned_three_calls_head_ne`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit

open Arm64 (normalizePath)
open Arm64.Process (ElfImage)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
  (CliElfAddrs Inputs Outcome cliRunElf filesOf sessionFile stdioPaths)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (PqFromHonest ProtocolSetup parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot ExternContractsHoldCli FilesBounded
   HonestBundleDir InputsEquiv InputsFor InvertsGuarded PreKeyNoMatch RealPrimsMatch StdinBounded
   ValidCall aliceUuid bobPreKeyFiles bobUuid bundleBlob commonFiles elfRel initDirs peerNameOf
   peerOf realCliHooks runEventOf runInput scrub sessionPathOf)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (CliSetupMatchesReal PQXDHSpqrSetup cliCompShapeReal)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned RealPubKeysMatchTable ValidRealCall0Files after_alice_mkTurn_real
   bobFiles_real_eq cliSetupMatchesRealPinned_of_plausible cliSetupMatchesReal_of_plausible
   commonFiles_alice_real_eq compRecordsReal compRecordsReal_wf_of_plausible
   honestPublicBundle_real_eq initTurn_real_eq_ssMkTurn realAliceBaseFiles_eq_ssAliceBaseFiles
   realBobBaseFiles_eq_ssBobBaseFiles realBundle_eq_ssBundle ssInp0_eq_mkInp ssInp1_eq_mkInp
   ssInp2_eq_mkInp validRealCall0Files_alice_records_ne_none validRealCall0Files_cliFilePath
   validRealCall0Files_scrub_bounded validRealCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out aliceSessPath bobSessPath cB_eq_ssC1Coins checkRecvStdinBounded
   cliCoins0_eq_ssC0Coins invertsGuarded_of_noInverts mkTurn ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins
   scrubList scrub_filesOf_eq_filesOf_scrubList sentWirePlant_eq_ssC1Out sentWireSS_eq_ssC1Out
   ssAliceBaseFiles ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC1Out ssC1Pt ssC2Coins ssC2Out
   ssCall0 ssCall1 ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 stdinBounded_recv_of_check)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath cliEvalAt
   cliFilesOf_eq_evalAt commonFiles_alice_bounded commonFiles_alice_cliFilePath
   commonFiles_bob_bounded commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths
   honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest
   initDirs_alice_no_session inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir)

/-! ## 1. `PqFromHonest`, Session Path, and Turn Helpers -/

/-- Decidable check that `c2Msg` parses as a PreKey wire message whose inner `SignalMessage`
has the same `pqRatchet` field as the honest Call 1 `sentWireFast`. -/
@[expose] def pqRatchetMatches (c2Msg : HwBytes) : Bool :=
  match sentBody Common443.CompSmallSubgroupTrace.sentWireFast, parsePreKeyWire c2Msg with
  | some b0, some q =>
    match SignalMessage.tryFrom protoSignalCodec b0,
          SignalMessage.tryFrom protoSignalCodec q.message with
    | .ok m0, .ok m1 => decide (m0.pqRatchet = m1.pqRatchet)
    | _, _ => false
  | _, _ => false

theorem pqFromHonest_of_pqRatchetMatches {c2Msg : HwBytes}
    (hok : pqRatchetMatches c2Msg = true) :
    ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody Common443.CompSmallSubgroupTrace.sentWireBytes).toList q.message := by
  intro q hq
  unfold pqRatchetMatches at hok
  rw [hq] at hok
  cases hsb : sentBody Common443.CompSmallSubgroupTrace.sentWireFast with
  | none => rw [hsb] at hok; nomatch hok
  | some b0 =>
    rw [hsb] at hok; dsimp only at hok
    cases hm0 : SignalMessage.tryFrom protoSignalCodec b0 with
    | error _ => rw [hm0] at hok; nomatch hok
    | ok m0 =>
      rw [hm0] at hok
      cases hm1 : SignalMessage.tryFrom protoSignalCodec q.message with
      | error _ => rw [hm1] at hok; nomatch hok
      | ok m1 =>
        rw [hm1] at hok
        have hpq : m0.pqRatchet = m1.pqRatchet := of_decide_eq_true hok
        intro m hm
        rw [hm1] at hm; injection hm with hm_eq; subst hm_eq
        refine ⟨b0, ?_, m0, hm0, hpq⟩
        rw [Common443.CompSmallSubgroupTrace.sentWireBytes_eq]
        change b0 ∈ (sentBody Common443.CompSmallSubgroupTrace.sentWireFast).toList
        rw [hsb]; exact List.mem_singleton_self b0

theorem pqFromHonest_ssC1Out_of_pqRatchetMatches {c2Msg : HwBytes}
    (hok : pqRatchetMatches c2Msg = true) :
    ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody ssC1Out).toList q.message := by
  intro q hq
  have h := pqFromHonest_of_pqRatchetMatches hok q hq
  rwa [sentWireSS_eq_ssC1Out] at h

theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

theorem sessionFile_aliceUuid_eq : sessionFile ⟨aliceUuid, 1⟩ = bobSessPath := by
  simp [sessionFile, CryptoVerification.SignalSession.Address.text, aliceUuid, bobSessPath,
    nat_repr_one]

theorem sessionFile_bobUuid_eq : sessionFile ⟨bobUuid, 1⟩ = aliceSessPath := by
  simp [sessionFile, CryptoVerification.SignalSession.Address.text, bobUuid, aliceSessPath,
    nat_repr_one]

theorem sessionPathOf_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "bob" = bobSessPath := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]

theorem sessionPathOf_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "alice" = aliceSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile_bobUuid_eq]

theorem filesOf_bobSessPath_eq {fs : List (String × HwBytes)}
    (hfp : ∀ x ∈ fs, CliFilePath x.1) :
    filesOf fs bobSessPath = cliEvalAt (normalizePath bobSessPath) none fs := by
  have hns : normalizePath bobSessPath ∉ List.map normalizePath stdioPaths := by decide +kernel
  have hne : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  rw [cliFilesOf_eq_evalAt hfp]; simp [hns, hne]

theorem filesOf_aliceSessPath_eq {fs : List (String × HwBytes)}
    (hfp : ∀ x ∈ fs, CliFilePath x.1) :
    filesOf fs aliceSessPath = cliEvalAt (normalizePath aliceSessPath) none fs := by
  have hns : normalizePath aliceSessPath ∉ List.map normalizePath stdioPaths := by decide +kernel
  have hne : (normalizePath aliceSessPath).isEmpty = false := by decide +kernel
  rw [cliFilesOf_eq_evalAt hfp]; simp [hns, hne]

theorem hbBobBaseFiles_no_session {r : ProtocolSetup} (ha : r.alice = "alice")
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (ssBobBaseFiles
        Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup))
      sent bobOff).records r "bob" = none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hfp : ∀ x ∈ ssBobBaseFiles
      Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup,
      CliFilePath x.1 := by
    have hall : ((ssBobBaseFiles
        Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup).all
        fun f => decide (CliFilePath f.1)) = true := by decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
  have hev : cliEvalAt (normalizePath bobSessPath) none
      (ssBobBaseFiles Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup) =
      none := by decide +kernel
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, sessionPathOf_bob_eq ha, filesOf_bobSessPath_eq hfp, hev]

theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

open Classical in
theorem after_bob_mkTurn_real {r : ProtocolSetup}
    {aDir bDir outDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall} {out : HwBytes}
    (hp : c.party = "bob")
    (hno : ¬ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) :
    (mkTurn aDir bDir sent false).after r c 0 out outDir =
      mkTurn aDir (scrub outDir)
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) :=
    fun ⟨_, h⟩ => hno h
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  have hba : ("bob" : String) ≠ "alice" := by decide
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqb : q = "bob"
  · subst hqb; simp [hba]
  · by_cases hqa : q = "alice" <;> simp [hqb, hqa]

open Classical in
theorem after_bob_exit1_mkTurn_real {r : ProtocolSetup}
    {aDir bDir outDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall} {out : HwBytes}
    (hp : c.party = "bob") :
    (mkTurn aDir bDir sent false).after r c 1 out outDir =
      mkTurn aDir (scrub outDir) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hnm : ¬ (1 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) :=
    fun ⟨h10, _⟩ => by cases h10
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (1 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

theorem inputsEquiv_of_eq {i j j' : Inputs}
    (hj : j = j') (h : InputsEquiv i j') : InputsEquiv i j :=
  ⟨h.1.trans (congrArg Inputs.argv hj.symm),
   h.2.1.trans (congrArg Inputs.dirs hj.symm),
   h.2.2.1.trans (congrArg Inputs.stdin hj.symm),
   fun p => (h.2.2.2 p).trans (congrArg (fun x => filesOf x.files p) hj.symm)⟩

theorem sentWireFast_head_ne_whisper :
    Common443.CompRPlantWire.sentWireFast.head? ≠ some wireWhisperTag := by
  decide +kernel

theorem sentWireFast_pqFromHonest :
    ∀ q, parsePreKeyWire Common443.CompRPlantWire.sentWireFast = some q →
      PqFromHonest (sentBody ssC1Out).toList q.message := by
  intro q hq m hm
  have hout_eq : ssC1Out = Common443.CompRPlantWire.sentWireFast := by
    rw [← sentWirePlant_eq_ssC1Out, Common443.CompRPlantWire.sentWireBytes_eq]; rfl
  have hsb : sentBody ssC1Out = some q.message := by
    rw [hout_eq]
    cases hout : Common443.CompRPlantWire.sentWireFast with
    | nil => rw [hout] at hq; simp [parsePreKeyWire] at hq
    | cons t body =>
      have hne : t ≠ wireWhisperTag := by
        have h := sentWireFast_head_ne_whisper
        rw [hout] at h
        intro he; exact h (congrArg some he)
      unfold sentBody
      simp only [hne, ↓reduceIte]
      change (parsePreKeyWire (t :: body)).map (·.message) = some q.message
      rw [← hout, hq]; rfl
  refine ⟨q.message, ?_, m, hm, rfl⟩
  rw [hsb]; exact List.mem_singleton_self q.message

theorem ssCall2_sentWireFast_evRecv :
    runEventOf (ssCall2 Common443.CompRPlantWire.sentWireFast ssC2Coins) (some (0, ssC2Out)) =
      evRecv Common443.CompRPlantWire.sentWireBytes := by
  unfold runEventOf runInput ssCall2 evRecv
  dsimp only [aliceUuid]
  have hw : Common443.CompRPlantWire.sentWireFast = Common443.CompRPlantWire.sentWireBytes := by
    rw [Common443.CompRPlantWire.sentWireBytes_eq]; rfl
  rw [hw, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]

/-! ## 2. Master Real-Primitive 3-Call Prefix Builders -/

/-- Builds the 3-step `CliTraces` prefix (`alice init`, `alice send`, `bob recv`) from any
admissible real-primitive interpretation `(interp, hc, hReal)` and a continuation `hCont` after
Call 2. -/
theorem ss_cliTraces_real_prefix3
    {interp : ExternInterpretation}
    (hc : ExternContractsHoldCli interp)
    (hReal : RealPrimsMatch interp)
    {w : PQXDHSpqrSetup}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {code2 : Nat} {ev2 : RunEvent}
    (hHeadNe : c2Msg.head? ≠ some wireWhisperTag)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody ssC1Out).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (code2, c2Out)) = ev2)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (.exited code2 c2Out outDir2))
    {tail : List CliEvent}
    (hCont : CliTraces (elfRel H) interp (compRecordsReal interp w)
      ((mkTurn (scrub outDir1) (filesOf (ssBobBaseFiles w)) (sentBody ssC1Out).toList false).after
        (compRecordsReal interp w) (ssCall2 c2Msg ssC2Coins) code2 c2Out outDir2)
      tail)
    (hw : w.withOpk = false := by rfl) :
    CliTraces (elfRel H) interp (compRecordsReal interp w)
      (CliTurn.init (initDirs interp (compRecordsReal interp w)))
      (.run evInit :: .run evSend :: .run ev2 :: tail) := by
  let r := compRecordsReal interp w
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  have hHonBun : HonestBundleDir interp r (ssBundle w) := by
    rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
    exact honestBundleDir_honestPublicBundle hc.1 hwf
  have hAliceEq : commonFiles interp r "alice" = ssAliceBaseFiles w :=
    (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
  have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r = ssBobBaseFiles w :=
    (bobFiles_real_eq hPlaus hReal hSpkId hKpkId hw).trans (realBobBaseFiles_eq_ssBobBaseFiles hPub)
  have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
    rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
  have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
    rw [← hBobEq]
    intro x hx
    exact (List.mem_append.mp hx).elim
      (commonFiles_bob_cliFilePath hwf.1 x) (bobPreKeyFiles_cliFilePath hw hSpkId hKpkId x)
  have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
    rw [← hAliceEq]
    exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
      (commonFiles_alice_bounded hc.1 hwf)
  have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) := by
    rw [← hBobEq]
    refine filesBounded_of_cliFilePaths (fun x hx => (List.mem_append.mp hx).elim
        (commonFiles_bob_cliFilePath hwf.1 x) (bobPreKeyFiles_cliFilePath hw hSpkId hKpkId x))
      (fun x hx => (List.mem_append.mp hx).elim
        (commonFiles_bob_bounded hc.1 hwf x) (bobPreKeyFiles_bounded hc.1 hwf hw x))
  let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
  rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw]
  have hVal0 : ValidCall interp r t0 (ssCall0 w) := by
    have hNoSess0 : t0.records r "alice" = none := by
      dsimp only [t0]
      rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw]
      exact initDirs_alice_no_session interp r
    have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
    exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
      rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
  have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w) := by
    rw [ssInp0_eq_mkInp]
    exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
      (bundleFiles_cliFilePath (ssBundle w))
      (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
      (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
      (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
  have hEv0 : runEventOf (ssCall0 w) (some (0, [])) = evInit := by
    have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
    have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
    unfold runEventOf runInput ssCall0 evInit; dsimp only
    rw [hpbf, Option.map_some, Option.getD_some, hBun, ← hbunEq, cliCoins0_eq_ssC0Coins]; rfl
  let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
  have hAfter0 : t0.after r (ssCall0 w) 0 [] (filesOf files0) = t1 := by
    rw [after_alice_mkTurn_real rfl rfl,
      scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hValid0)]; rfl
  have hVal1 : ValidCall interp r t1 ssCall1 := by
    have hc1Len : ssC1Coins.length = 64 := by decide +kernel
    have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall1, t1, mkTurn]
    exact ⟨hc1Len, hptLen, validRealCall0Files_scrub_bounded hValid0, (fun h => nomatch h),
      Or.inl rfl, rfl, rfl, by decide,
      validRealCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
  have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0) := by
    rw [ssInp1_eq_mkInp]
    exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
      (validRealCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
      (fun x hx => by
        have hv := hValid0; unfold ValidRealCall0Files at hv; simp only [Bool.and_eq_true] at hv
        exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
      (fun _ h => nomatch h) (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
  have hEv1 : runEventOf ssCall1 (some (0, ssC1Out)) = evSend := by
    unfold runEventOf runInput ssCall1 evSend
    rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins, sentWirePlant_eq_ssC1Out]; rfl
  let t2 := mkTurn (scrub outDir1) (filesOf (ssBobBaseFiles w)) (sentBody ssC1Out).toList false
  have hAfter1 : t1.after r ssCall1 0 ssC1Out outDir1 = t2 := by
    rw [after_alice_mkTurn_real rfl rfl]; rfl
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hVal2 : ValidCall interp r t2 (ssCall2 c2Msg ssC2Coins) := by
    have hc2Len : ssC2Coins.length = 32 := by decide +kernel
    dsimp only [ValidCall, BobCallAllowed, ssCall2, t2]
    exact ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
      by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
      Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl hHeadNe, hPq2⟩⟩
  have hInp2 : InputsFor (ssCall2 c2Msg ssC2Coins) (t2.dirs "bob")
      (ssInp2 w c2Msg ssC2Coins) := by
    dsimp only [t2, mkTurn]; simp only [hba, ↓reduceIte]; rw [ssInp2_eq_mkInp]
    exact inputsFor_of_cliFilePaths (ssCall2 c2Msg ssC2Coins) (ssBobBaseFiles w) hBobFp
      (fun _ h => nomatch h)
      (by rw [← hBobEq]; intro x hx
          exact (List.mem_append.mp hx).elim
            (commonFiles_bob_bounded hc.1 hwf x) (bobPreKeyFiles_bounded hc.1 hwf hw x))
      (fun _ h => nomatch h) (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
  rw [← hEv0, ← hEv1, ← hEv2]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
  rw [hAfter0]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
  rw [hAfter1]
  exact CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 hCont

private theorem ss_impl_half_real_prefix3_aux
    {Fits : CryptoProofLib.Refinement.ExternInterpretation × CryptoVerification.SignalSession.CliHooks →
      ProtocolSetup → Prop}
    {w : PQXDHSpqrSetup} {evs tail : List CliEvent}
    (hFits : ∀ {interp}, ExternContractsHoldCli interp → RealPrimsMatch interp →
      Fits (interp, realCliHooks) (compRecordsReal interp w))
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {code2 : Nat} {ev2 : RunEvent}
    (hHeadNe : c2Msg.head? ≠ some wireWhisperTag)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody ssC1Out).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (code2, c2Out)) = ev2)
    (hEvs : .run evInit :: .run evSend :: .run ev2 :: tail = evs)
    (hGuard : ∀ interp, InvertsGuarded interp (compRecordsReal interp w) evs)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (.exited code2 c2Out outDir2))
    (hCont : ∀ interp, ExternContractsHoldCli interp →
      RealPrimsMatch interp →
      CliTraces (elfRel H) interp (compRecordsReal interp w)
        ((mkTurn (scrub outDir1) (filesOf (ssBobBaseFiles w)) (sentBody ssC1Out).toList false).after
          (compRecordsReal interp w) (ssCall2 c2Msg ssC2Coins) code2 c2Out outDir2)
        tail)
    (hw : w.withOpk = false) :
    (cliCompShapeReal addrs).ImplHalf Fits H evs := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  refine ⟨(interp, realCliHooks), compRecordsReal interp w, hFits hc hReal, ⟨hc, hReal⟩, ?_,
    hGuard interp⟩
  rw [← hEvs]
  exact ss_cliTraces_real_prefix3 hc hReal hPlaus hPub hSpkId hKpkId hBun hHeadNe hStdin2
    hPq2 hEv2 H addrs files0 outDir1 outDir2 hValid0 hRun0 hRun1 hRun2
    (hCont interp hc hReal) hw

/-- Pinned real-primitive direct-ELF `ImplHalf` from the 3-call prefix plus an arbitrary
post-Call-2 continuation `hCont`. -/
theorem ss_impl_half_real_pinned_prefix3
    {w : PQXDHSpqrSetup} {evs tail : List CliEvent}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {code2 : Nat} {ev2 : RunEvent}
    (hHeadNe : c2Msg.head? ≠ some wireWhisperTag)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody ssC1Out).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (code2, c2Out)) = ev2)
    (hEvs : .run evInit :: .run evSend :: .run ev2 :: tail = evs)
    (hGuard : ∀ interp, InvertsGuarded interp (compRecordsReal interp w) evs)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (.exited code2 c2Out outDir2))
    (hCont : ∀ interp, ExternContractsHoldCli interp →
      RealPrimsMatch interp →
      CliTraces (elfRel H) interp (compRecordsReal interp w)
        ((mkTurn (scrub outDir1) (filesOf (ssBobBaseFiles w)) (sentBody ssC1Out).toList false).after
          (compRecordsReal interp w) (ssCall2 c2Msg ssC2Coins) code2 c2Out outDir2)
        tail)
    (hw : w.withOpk = false := by rfl) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned w) H evs :=
  ss_impl_half_real_prefix3_aux (cliSetupMatchesRealPinned_of_plausible w hPlaus)
    hPlaus hPub hSpkId hKpkId hBun hHeadNe hStdin2 hPq2 hEv2 hEvs hGuard H addrs files0
    outDir1 outDir2 hValid0 hRun0 hRun1 hRun2 hCont hw

/-- Unpinned real-primitive direct-ELF `ImplHalf` from the 3-call prefix plus an arbitrary
post-Call-2 continuation `hCont`. -/
theorem ss_impl_half_real_prefix3
    {w : PQXDHSpqrSetup} {evs tail : List CliEvent}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {code2 : Nat} {ev2 : RunEvent}
    (hHeadNe : c2Msg.head? ≠ some wireWhisperTag)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody ssC1Out).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (code2, c2Out)) = ev2)
    (hEvs : .run evInit :: .run evSend :: .run ev2 :: tail = evs)
    (hGuard : ∀ interp, InvertsGuarded interp (compRecordsReal interp w) evs)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (.exited code2 c2Out outDir2))
    (hCont : ∀ interp, ExternContractsHoldCli interp →
      RealPrimsMatch interp →
      CliTraces (elfRel H) interp (compRecordsReal interp w)
        ((mkTurn (scrub outDir1) (filesOf (ssBobBaseFiles w)) (sentBody ssC1Out).toList false).after
          (compRecordsReal interp w) (ssCall2 c2Msg ssC2Coins) code2 c2Out outDir2)
        tail)
    (hw : w.withOpk = false := by rfl) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesReal w) H evs :=
  ss_impl_half_real_prefix3_aux (cliSetupMatchesReal_of_plausible w hPlaus)
    hPlaus hPub hSpkId hKpkId hBun hHeadNe hStdin2 hPq2 hEv2 hEvs hGuard H addrs files0
    outDir1 outDir2 hValid0 hRun0 hRun1 hRun2 hCont hw

/-- Pinned 3-call real-primitive direct-ELF `ImplHalf` requiring only
`c2Msg.head? ≠ some wireWhisperTag` (without requiring `checkCanonicalPreKey c2Msg = true`). -/
theorem ss_impl_half_real_pinned_three_calls_head_ne
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {ev2 : RunEvent}
    (hHeadNe : c2Msg.head? ≠ some wireWhisperTag)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody ssC1Out).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, c2Out)) = ev2)
    (hEvs : [CliEvent.run evInit, .run evSend, .run ev2] = evs)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (.exited 0 c2Out outDir2))
    (hw : w.withOpk = false := by rfl) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned w) H evs :=
  ss_impl_half_real_pinned_prefix3 hPlaus hPub hSpkId hKpkId hBun hHeadNe hStdin2 hPq2 hEv2 hEvs
    (fun _ => hEvs ▸ invertsGuarded_of_noInverts rfl) H addrs files0 outDir1 outDir2 hValid0 hRun0
    hRun1 hRun2 (fun _ _ _ => CliTraces.done _) hw

end Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
