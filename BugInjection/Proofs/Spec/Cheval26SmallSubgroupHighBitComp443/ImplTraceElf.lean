/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import Symbolic.Proofs.SpecLemmas.ElfBindingSha256 -- proof-setup: allow-public-import
public import BugInjection.Framework.CliShape
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ShaGuard
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit

/-!
# 3-Call Small-Subgroup CLI Implementation Trace Builder (`Program.pureMem` & Direct-ELF)

Reduces `cliCompShape.ImplHalf` and `(cliCompShapeElf addrs).ImplHalf` for 3-call PreKey traces
to three CLI runs (`init`, `send`, `recv`) validated by `ValidCall0Files`, via one shared
parameterized `ss_cliTraces_pinned_three_calls` builder.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTraceElf

open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (parsePreKeyWire sentBody PqFromHonest)
open DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn DirectorySnapshot ValidCall InputsFor FilesBounded StdinBounded BobCallAllowed
   PreKeyNoMatch CliTraces HonestBundleDir RealHooksAgreeOnInput scrub bundleBlob aliceUuid bobUuid
   initDirs runInput runEventOf)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard
  (realHooksAgreeOnInput_hbInp0 realHooksAgreeOnInput_hbInp1 realHooksAgreeOnInput_hbInp2)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRun cliRunElf filesOf)
open Symbolic.BugInjection (PQXDHSpqrSetup TorsionShiftsRecorded cliCompShape cliCompShapeElf)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (compHooks0 CliSetupMatchesPinned compRecordsI0)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit (cliTurn_mk_eq nat_repr_one)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (bundleFast sentWireBytes highBitWireBytes highBitWireBytes_eq highBit_pqFromHonest)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_cryptoEquationsHold)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evSend evRecv cliEvents)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath filesBounded_of_cliFilePaths bundleFiles_cliFilePath inputsFor_of_cliFilePaths
   honestBundleDir_honestPublicBundle parseBundleFiles_of_honestBundleDir
   honestBundleDir_to_flat_and_honest commonFiles_alice_cliFilePath commonFiles_bob_cliFilePath
   bobPreKeyFiles_cliFilePath commonFiles_alice_bounded commonFiles_bob_bounded
   bobPreKeyFiles_bounded initDirs_alice_no_session)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (compRecordsI0_wf_of_plausible cliSetupMatchesPinned_compI0_of_plausible
   invertsGuarded_of_noInverts checkCanonicalPreKey canonicalPreKey_of_check
   checkRecvStdinBounded stdinBounded_recv_of_check canonicalPreKey_head_ne_whisper
   scrubList scrub_filesOf_eq_filesOf_scrubList ValidCall0Files ValidCall1Files
   validCall0Files_cliFilePath validCall0Files_scrub_cliFilePath validCall0Files_scrub_bounded
   validCall0Files_alice_records_ne_none ssBundle honestPublicBundle_eq_ssBundle
   ssAliceBaseFiles commonFiles_alice_eq_ssAliceBaseFiles ssBobBaseFiles bobFiles_eq_ssBobBaseFiles
   ssC0Coins cliCoins0_eq_ssC0Coins ssC1Pt ptB_eq_ssC1Pt ssC1Coins cB_eq_ssC1Coins
   ssC1Out sentWirePlant_eq_ssC1Out sentWireSS_eq_ssC1Out ssC2Coins rngMsg39_eq_ssC2Coins
   ssC2Out acceptMsg40_eq_ssC2Out ssCall0 ssCall1 ssCall2 mkInp ssInp0 ssInp1 ssInp2
   ssOut0 ssOut1 ssOut2 mkTurn hbC2Msg hbInp0 hbInp1 hbInp2 hbOut0 hbOut1 hbOut2 hbBundle_blob_eq)

private theorem ssInp0_eq_mkInp (w : PQXDHSpqrSetup) :
    ssInp0 w = mkInp (ssCall0 w) (ssAliceBaseFiles w) := by
  simp [ssInp0, mkInp, ssCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem ssInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    ssInp1 files0 = mkInp ssCall1 (scrubList files0) := by
  simp [ssInp1, mkInp, ssCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem ssInp2_eq_mkInp (w : PQXDHSpqrSetup) (c2Msg c2Coins : HwBytes) :
    ssInp2 w c2Msg c2Coins = mkInp (ssCall2 c2Msg c2Coins) (ssBobBaseFiles w) := by
  simp [ssInp2, mkInp, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem initTurn_eq_mkTurn (w : PQXDHSpqrSetup)
    (hSpk : w.spkId = 7) (hKpk : w.kpkId = 9) :
    CliTurn.init (initDirs compI0 (compRecordsI0 w)) =
      mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsI0 w).alice = "alice" from rfl,
    show (compRecordsI0 w).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa; simp [commonFiles_alice_eq_ssAliceBaseFiles w]
  · by_cases hpb : p = "bob"
    · subst hpb; simp [hpa, bobFiles_eq_ssBobBaseFiles w hSpk hKpk]
    · simp [hpa, hpb]

open Classical in
private theorem after_alice_mkTurn {w : PQXDHSpqrSetup} {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "alice") :
    (mkTurn aDir bDir sent false).after (compRecordsI0 w) c 0 out outDir =
      mkTurn (scrub outDir) bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch (compRecordsI0 w) (mkTurn aDir bDir sent false) c) := by
    rintro ⟨_, hbob, _⟩
    have hab : ("alice" : String) = "bob" := hp.symm.trans hbob
    exact absurd hab (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch (compRecordsI0 w) (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

/-- Parameterized 3-call pinned `CliTraces` builder shared across `cliRun`, `cliRunElf`, and
non-canonical Call 2 wires (requiring only `c2Msg.head? ≠ some wireWhisperTag`). -/
theorem ss_cliTraces_pinned_three_calls
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {ev2 : DY.Libsignal.HwEvents.RunEvent}
    (hHeadNe : c2Msg.head? ≠ some wireWhisperTag)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, c2Out)) = ev2)
    (hEvs : [CliEvent.run evInit, .run evSend, .run ev2] = evs)
    (rel : Inputs → Option Outcome → Prop)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : rel (ssInp0 w) (some (ssOut0 files0)))
    (hRun1 : rel (ssInp1 files0) (some (.exited 0 ssC1Out outDir1)))
    (hRun2 : rel (ssInp2 w c2Msg ssC2Coins) (some (.exited 0 c2Out outDir2)))
    (hw : w.withOpk = false := by rfl) :
    CliTraces rel compI0 (compRecordsI0 w)
      (CliTurn.init (initDirs compI0 (compRecordsI0 w))) evs := by
  have hwf := compRecordsI0_wf_of_plausible w hPlaus hw
  rw [← hEvs]
  have hHonBun : HonestBundleDir compI0 (compRecordsI0 w) (ssBundle w) := by
    rw [← honestPublicBundle_eq_ssBundle w]
    exact honestBundleDir_honestPublicBundle compI0_cryptoEquationsHold hwf
  have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
    rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
    exact commonFiles_alice_cliFilePath compI0 (compRecordsI0 w)
  have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
    rw [← bobFiles_eq_ssBobBaseFiles w hSpkId hKpkId]
    intro x hx
    exact (List.mem_append.mp hx).elim (commonFiles_bob_cliFilePath hwf.1 x)
      (bobPreKeyFiles_cliFilePath rfl hSpkId hKpkId x)
  have hBobBdList : ∀ x ∈ ssBobBaseFiles w, x.2.length < 2 ^ 31 := by
    rw [← bobFiles_eq_ssBobBaseFiles w hSpkId hKpkId]
    intro x hx
    exact (List.mem_append.mp hx).elim
      (commonFiles_bob_bounded compI0_cryptoEquationsHold hwf x)
      (bobPreKeyFiles_bounded compI0_cryptoEquationsHold hwf rfl x)
  have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
    rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
    exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath compI0 (compRecordsI0 w))
      (commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
  have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) :=
    filesBounded_of_cliFilePaths hBobFp hBobBdList
  let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
  rw [initTurn_eq_mkTurn w hSpkId hKpkId]
  have hVal0 : ValidCall compI0 (compRecordsI0 w) t0 (ssCall0 w) := by
    have hNoSess0 : t0.records (compRecordsI0 w) "alice" = none := by
      dsimp only [t0]
      rw [← initTurn_eq_mkTurn w hSpkId hKpkId]
      exact initDirs_alice_no_session compI0 (compRecordsI0 w)
    have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
    exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
      rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
  have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w) := by
    rw [ssInp0_eq_mkInp]
    exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
      (bundleFiles_cliFilePath (ssBundle w))
      (by rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
          exact commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
      (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
      (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
  have hEv0 : runEventOf (ssCall0 w) (some (0, [])) = evInit := by
    have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
    have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
    unfold runEventOf runInput ssCall0 evInit
    dsimp only
    rw [hpbf, Option.map_some, Option.getD_some, hBun, ← hbunEq, cliCoins0_eq_ssC0Coins]
    rfl
  let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
  have hAfter0 : t0.after (compRecordsI0 w) (ssCall0 w) 0 [] (filesOf files0) = t1 := by
    rw [after_alice_mkTurn (w := w) rfl,
      scrub_filesOf_eq_filesOf_scrubList (validCall0Files_cliFilePath hValid0)]
    rfl
  have hVal1 : ValidCall compI0 (compRecordsI0 w) t1 ssCall1 := by
    have hc1Len : ssC1Coins.length = 64 := by decide +kernel
    have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall1, t1, mkTurn]
    exact ⟨hc1Len, hptLen, validCall0Files_scrub_bounded hValid0, (fun h => nomatch h),
      Or.inl rfl, rfl, rfl, by decide,
      validCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
  have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0) := by
    rw [ssInp1_eq_mkInp]
    exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
      (validCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
      (fun x hx => by
        have hv := hValid0; unfold ValidCall0Files at hv; simp only [Bool.and_eq_true] at hv
        exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
      (fun _ h => nomatch h)
      (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
  have hEv1 : runEventOf ssCall1 (some (0, ssC1Out)) = evSend := by
    unfold runEventOf runInput ssCall1 evSend
    rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins, sentWirePlant_eq_ssC1Out]
    rfl
  let t2 := mkTurn (scrub outDir1) (filesOf (ssBobBaseFiles w)) (sentBody ssC1Out).toList false
  have hAfter1 : t1.after (compRecordsI0 w) ssCall1 0 ssC1Out outDir1 = t2 :=
    after_alice_mkTurn (w := w) rfl
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hVal2 : ValidCall compI0 (compRecordsI0 w) t2 (ssCall2 c2Msg ssC2Coins) := by
    have hc2Len : ssC2Coins.length = 32 := by decide +kernel
    dsimp only [ValidCall, BobCallAllowed, ssCall2, t2]
    refine ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
      by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
      Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl hHeadNe, ?_⟩⟩
    intro q hq
    have hPq2' := hPq2 q hq
    rw [sentWireSS_eq_ssC1Out] at hPq2'
    exact hPq2'
  have hInp2 : InputsFor (ssCall2 c2Msg ssC2Coins) (t2.dirs "bob")
      (ssInp2 w c2Msg ssC2Coins) := by
    dsimp only [t2, mkTurn]
    simp only [hba, ↓reduceIte]
    rw [ssInp2_eq_mkInp]
    exact inputsFor_of_cliFilePaths (ssCall2 c2Msg ssC2Coins) (ssBobBaseFiles w) hBobFp
      (fun _ h => nomatch h) hBobBdList (fun _ h => nomatch h)
      (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
  rw [← hEv0, ← hEv1, ← hEv2]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
  rw [hAfter0]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
  rw [hAfter1]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
  exact CliTraces.done _

/-- Builds `cliCompShape.ImplHalf` at `CliSetupMatchesPinned w` from three `cliRun` executions. -/
theorem ss_impl_half_pinned_of_three_calls_dirs
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible)
    (hTor : TorsionShiftsRecorded compI0 w.torsionShifts)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg : HwBytes}
    (hCanon : checkCanonicalPreKey c2Msg = true)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message)
    (hEvs : cliEvents c2Msg = evs)
    (H : Arm64.Process.ElfImage)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : cliRun H (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRun H (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRun H (ssInp2 w c2Msg ssC2Coins) = some (.exited 0 ssC2Out outDir2))
    (hSha0 : RealHooksAgreeOnInput compHooks0 (ssInp0 w))
    (hSha1 : RealHooksAgreeOnInput compHooks0 (ssInp1 files0))
    (hSha2 : RealHooksAgreeOnInput compHooks0 (ssInp2 w c2Msg ssC2Coins))
    (hw : w.withOpk = false := by rfl) :
    cliCompShape.ImplHalf (CliSetupMatchesPinned w) H evs := by
  have hFits := cliSetupMatchesPinned_compI0_of_plausible w hPlaus hTor hw
  have hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, ssC2Out)) = evRecv c2Msg := by
    unfold runEventOf runInput ssCall2 evRecv
    rw [rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
    rfl
  refine ⟨(compI0, compHooks0), compRecordsI0 w, hFits, ⟨hFits.2.1, hFits.2.2, rfl, rfl⟩,
    ss_cliTraces_pinned_three_calls hPlaus hSpkId hKpkId hBun
      (canonicalPreKey_head_ne_whisper (canonicalPreKey_of_check hCanon))
      hStdin2 hPq2 hEv2 hEvs
      (DY.Libsignal.Composed.Refinement.Cli.elfRelGuarded H compI0 compHooks0)
      files0 outDir1 outDir2 hValid0 ⟨hRun0, hSha0⟩ ⟨hRun1, hSha1⟩ ⟨hRun2, hSha2⟩ hw,
    hEvs ▸ invertsGuarded_of_noInverts rfl⟩

/-- Specialization of `ss_impl_half_pinned_of_three_calls_dirs` to concrete post-call files. -/
theorem ss_impl_half_pinned_of_three_calls
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible)
    (hTor : TorsionShiftsRecorded compI0 w.torsionShifts)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg : HwBytes}
    (hCanon : checkCanonicalPreKey c2Msg = true)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message)
    (hEvs : cliEvents c2Msg = evs)
    (H : Arm64.Process.ElfImage)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRun H (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRun H (ssInp1 files0) = some (ssOut1 files1))
    (hRun2 : cliRun H (ssInp2 w c2Msg ssC2Coins) = some (ssOut2 ssC2Out files2))
    (hSha0 : RealHooksAgreeOnInput compHooks0 (ssInp0 w))
    (hSha1 : RealHooksAgreeOnInput compHooks0 (ssInp1 files0))
    (hSha2 : RealHooksAgreeOnInput compHooks0 (ssInp2 w c2Msg ssC2Coins))
    (hw : w.withOpk = false := by rfl) :
    cliCompShape.ImplHalf (CliSetupMatchesPinned w) H evs :=
  ss_impl_half_pinned_of_three_calls_dirs hPlaus hTor hSpkId hKpkId hBun hCanon hStdin2 hPq2
    hEvs H files0 (filesOf files1) (filesOf files2) hValid0 hRun0 hRun1 hRun2
    hSha0 hSha1 hSha2 hw

private theorem hb_pqFromHonest :
    ∀ q, parsePreKeyWire hbC2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message := by
  intro q hq
  apply highBit_pqFromHonest q
  rw [highBitWireBytes_eq]
  exact hq

private theorem hb_cliEvents_eq :
    cliEvents hbC2Msg = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.trace := by
  have h1 : hbC2Msg = highBitWireBytes := highBitWireBytes_eq.symm
  rw [h1,
    ← Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.recvMsg38_eq_ss_highBitWireBytes]
  exact Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.cliEvents_eq

/-- Pinned `ImplHalf` for `Cheval26SmallSubgroupHighBitCli` from three concrete CLI runs. -/
theorem impl_half_pinned_of_three_calls
    (H : Arm64.Process.ElfImage)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRun H hbInp0 = some (hbOut0 files0))
    (hRun1 : cliRun H (hbInp1 files0) = some (hbOut1 files1))
    (hRun2 : cliRun H hbInp2 = some (hbOut2 files2)) :
    cliCompShape.ImplHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup)
      H Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.trace :=
  ss_impl_half_pinned_of_three_calls
    (w := Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup)
    (by decide +kernel) (fun _ h => nomatch h) rfl rfl hbBundle_blob_eq
    (by decide +kernel) (by decide +kernel) hb_pqFromHonest hb_cliEvents_eq
    H files0 files1 files2 hValid0 hValid1 hRun0 hRun1 hRun2
    realHooksAgreeOnInput_hbInp0 (realHooksAgreeOnInput_hbInp1 hValid0) realHooksAgreeOnInput_hbInp2

/-- Direct-ELF pinned `ImplHalf` builder accepting an arbitrary `c2Msg.head? ≠ some wireWhisperTag`
hypothesis (shared by canonical and non-canonical Call 2 wires). -/
theorem ss_impl_half_pinned_of_three_calls_dirs_head_ne_elf
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible)
    (hTor : TorsionShiftsRecorded compI0 w.torsionShifts)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {ev2 : DY.Libsignal.HwEvents.RunEvent}
    (hHeadNe : c2Msg.head? ≠ some wireWhisperTag)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, c2Out)) = ev2)
    (hEvs : [CliEvent.run evInit, .run evSend, .run ev2] = evs)
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (.exited 0 c2Out outDir2))
    (hSha0 : RealHooksAgreeOnInput compHooks0 (ssInp0 w))
    (hSha1 : RealHooksAgreeOnInput compHooks0 (ssInp1 files0))
    (hSha2 : RealHooksAgreeOnInput compHooks0 (ssInp2 w c2Msg ssC2Coins))
    (hw : w.withOpk = false := by rfl) :
    (cliCompShapeElf addrs).ImplHalf (CliSetupMatchesPinned w) H evs := by
  have hFits := cliSetupMatchesPinned_compI0_of_plausible w hPlaus hTor hw
  exact ⟨(compI0, compHooks0), compRecordsI0 w, hFits, ⟨hFits.2.1, hFits.2.2, rfl, rfl⟩,
    ss_cliTraces_pinned_three_calls hPlaus hSpkId hKpkId hBun hHeadNe hStdin2 hPq2 hEv2 hEvs
      (DY.Libsignal.Composed.Refinement.Cli.elfRelGuarded H compI0 compHooks0)
      files0 outDir1 outDir2 hValid0 ⟨hRun0, hSha0⟩ ⟨hRun1, hSha1⟩ ⟨hRun2, hSha2⟩ hw,
    hEvs ▸ invertsGuarded_of_noInverts rfl⟩

/-- Builds `(cliCompShapeElf addrs).ImplHalf` at `CliSetupMatchesPinned w` from three `cliRunElf`
executions (`init`, `send`, `recv`) with parameterized Call 2 stdout `c2Out` and run event `ev2`. -/
theorem ss_impl_half_pinned_of_three_calls_dirs_elf
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible)
    (hTor : TorsionShiftsRecorded compI0 w.torsionShifts)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {ev2 : DY.Libsignal.HwEvents.RunEvent}
    (hCanon : checkCanonicalPreKey c2Msg = true)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, c2Out)) = ev2)
    (hEvs : [CliEvent.run evInit, .run evSend, .run ev2] = evs)
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (.exited 0 c2Out outDir2))
    (hSha0 : RealHooksAgreeOnInput compHooks0 (ssInp0 w))
    (hSha1 : RealHooksAgreeOnInput compHooks0 (ssInp1 files0))
    (hSha2 : RealHooksAgreeOnInput compHooks0 (ssInp2 w c2Msg ssC2Coins))
    (hw : w.withOpk = false := by rfl) :
    (cliCompShapeElf addrs).ImplHalf (CliSetupMatchesPinned w) H evs :=
  ss_impl_half_pinned_of_three_calls_dirs_head_ne_elf hPlaus hTor hSpkId hKpkId hBun
    (canonicalPreKey_head_ne_whisper (canonicalPreKey_of_check hCanon))
    hStdin2 hPq2 hEv2 hEvs H addrs files0 outDir1 outDir2 hValid0 hRun0 hRun1 hRun2
    hSha0 hSha1 hSha2 hw

/-- Specialization of `ss_impl_half_pinned_of_three_calls_dirs_elf` to concrete post-call files. -/
theorem ss_impl_half_pinned_of_three_calls_elf
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible)
    (hTor : TorsionShiftsRecorded compI0 w.torsionShifts)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {ev2 : DY.Libsignal.HwEvents.RunEvent}
    (hCanon : checkCanonicalPreKey c2Msg = true)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, c2Out)) = ev2)
    (hEvs : [CliEvent.run evInit, .run evSend, .run ev2] = evs)
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (ssOut1 files1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (ssOut2 c2Out files2))
    (hSha0 : RealHooksAgreeOnInput compHooks0 (ssInp0 w))
    (hSha1 : RealHooksAgreeOnInput compHooks0 (ssInp1 files0))
    (hSha2 : RealHooksAgreeOnInput compHooks0 (ssInp2 w c2Msg ssC2Coins))
    (hw : w.withOpk = false := by rfl) :
    (cliCompShapeElf addrs).ImplHalf (CliSetupMatchesPinned w) H evs :=
  ss_impl_half_pinned_of_three_calls_dirs_elf hPlaus hTor hSpkId hKpkId hBun hCanon hStdin2 hPq2
    hEv2 hEvs H addrs files0 (filesOf files1) (filesOf files2) hValid0 hRun0 hRun1 hRun2
    hSha0 hSha1 hSha2 hw

/-- Direct-ELF pinned `ImplHalf` for `Cheval26SmallSubgroupHighBitCli` from three concrete runs. -/
theorem impl_half_pinned_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs hbInp0 = some (hbOut0 files0))
    (hRun1 : cliRunElf H addrs (hbInp1 files0) = some (hbOut1 files1))
    (hRun2 : cliRunElf H addrs hbInp2 = some (hbOut2 files2)) :
    (cliCompShapeElf addrs).ImplHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup)
      H Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.trace :=
  ss_impl_half_pinned_of_three_calls_elf
    (w := Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup)
    (by decide +kernel) (fun _ h => nomatch h) rfl rfl hbBundle_blob_eq
    (c2Msg := hbC2Msg) (c2Out := ssC2Out) (ev2 := evRecv hbC2Msg)
    (by decide +kernel) (by decide +kernel) hb_pqFromHonest
    (by unfold runEventOf runInput ssCall2 evRecv
        rw [rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]; rfl)
    hb_cliEvents_eq
    H addrs files0 files1 files2 hValid0 hValid1 hRun0 hRun1 hRun2
    realHooksAgreeOnInput_hbInp0 (realHooksAgreeOnInput_hbInp1 hValid0) realHooksAgreeOnInput_hbInp2

end Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTraceElf
