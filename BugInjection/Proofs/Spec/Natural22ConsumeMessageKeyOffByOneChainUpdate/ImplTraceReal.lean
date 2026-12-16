/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug22.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof -- proof-setup: allow-public-import
import Symbolic.Specifications.Concrete.SessionRecord
import Symbolic.Specifications.Concrete.SessionRecordDecidable
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit

/-!
# Real-Primitive Direct-ELF 4-Call + 2-Leak CLI Implementation Trace Builder for `N22`

Reduces `(cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n22Setup) H n22Trace` on any
`H : Arm64.Process.ElfImage` to four `cliRunElf H addrs` outcomes (`n22Inp0`, `n22Inp1 files0`,
`n22Inp2`, `n22Inp3 files2` -> `n22Out0..3`) validated by `ValidRealCall0Files` and
`ValidRealCall2Files`, with zero `RealHooksAgreeOnInput` or `sameCliEval` obligations.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.ImplTraceReal

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (normalizePath)
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession
  (CliElfAddrs Inputs Outcome cliRunElf filesOf partyDirs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Rust (recordBytes)
open DY.Libsignal.Rust.DecodeRecord (decodeRecordRaw)
open DY.Libsignal.Composed.Refinement (ProtocolSetup parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded InputsFor LeaksFrom
   PreKeyNoMatch ValidCall aliceUuid runEventOf runInput scrub)
open Symbolic.BugInjection (cliCompShapeReal)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (after_bob_mkTurn_real filesOf_bobSessPath_eq hbBobBaseFiles_no_session nat_repr_one
   sentWireFast_head_ne_whisper sentWireFast_pqFromHonest sessionPathOf_bob_eq
   ssCall2_sentWireFast_evRecv ss_impl_half_real_pinned_prefix3)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files compRecordsReal realPubKeysMatchTable_hb
   validRealCall0Files_of_validCall0Files)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files bobSessPath checkRecvStdinBounded hbBundle_blob_eq invertsGuarded_of_noInverts
   mkInp mkTurn scrubList scrub_filesOf_eq_filesOf_scrubList ssC1Out ssC2Coins ssC2Out ssCall2
   ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2 stdinBounded_recv_of_check)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real (hbSetup)
open Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof
  (n22LeakKey1 n22LeakKey1Fast n22LeakKey1_eq_fast n22LeakSpqr n22LeakSpqrFast
   n22LeakSpqr_eq_fast n22PrefixEvents n22Setup n22StopCoinsFast n22StopCoins_eq_fast n22StopEv
   n22SuffixEvents n22Trace n22Trace_eq)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath cliEvalAt filesBounded_of_cliFilePaths inputsFor_of_cliFilePaths)

@[expose] def n22Call3 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := []
  coins := n22StopCoinsFast

@[expose] def n22Inp0 : Inputs := ssInp0 n22Setup
@[expose] def n22Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def n22Inp2 : Inputs := ssInp2 n22Setup sentWireFast ssC2Coins

@[expose] def n22Inp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ n22Call3.extra
  stdin := []

@[expose] def n22Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def n22Out1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def n22Out2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2
@[expose] def n22Out3 (files3 : List (String × HwBytes)) : Outcome := .exited 1 [] (filesOf files3)

/-- Validates Bob's mutated Call 2 output files (`files2`) under `elfRel`: valid paths,
`< 2^31` scrubbed file bounds, and canonical `recordBytes` decoding containing both
`n22LeakKey1Fast` in `receiverChains[*].chainKey` and `n22LeakSpqrFast` in `pqRatchetState`. -/
@[expose] def ValidRealCall2Files (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
   | some rec_ =>
     let rr := decodeRecordRaw rec_
     !rec_.isEmpty &&
     (rec_ == recordBytes rr) &&
     rr.current.receiverChains.any (fun rc =>
       match rc.chainKey with
       | some ck => ck.2 == n22LeakKey1Fast
       | none => false) &&
     (n22LeakSpqrFast == rr.current.pqRatchetState)
   | none => false)

@[expose] def ValidRealCall3Files (_files3 : List (String × HwBytes)) : Bool := true

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem fits_eq_hb : CliSetupMatchesRealPinned n22Setup = CliSetupMatchesRealPinned hbSetup := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem n22Inp0_eq_hb : n22Inp0 = ssInp0 hbSetup := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem n22Inp2_eq_hb : n22Inp2 = ssInp2 hbSetup sentWireFast ssC2Coins := rfl

private theorem validRealCall2Files_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) : ∀ x ∈ files2, CliFilePath x.1 := by
  unfold ValidRealCall2Files at h; simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validRealCall2Files_scrub_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) : ∀ x ∈ scrubList files2, CliFilePath x.1 :=
  fun x hx => validRealCall2Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validRealCall2Files_scrub_len {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) : ∀ x ∈ scrubList files2, x.2.length < 2 ^ 31 := by
  unfold ValidRealCall2Files at h; simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validRealCall2Files_scrub_bounded {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) : FilesBounded (filesOf (scrubList files2)) :=
  filesBounded_of_cliFilePaths (validRealCall2Files_scrub_cliFilePath h)
    (validRealCall2Files_scrub_len h)

private theorem validRealCall2Files_leaksFrom {r : ProtocolSetup}
    (ha : r.alice = "alice") {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) (aDir : DirectorySnapshot) (sent : List HwBytes) :
    LeaksFrom r (mkTurn aDir (filesOf (scrubList files2)) sent false)
      [.env (.leak "bob" n22LeakKey1), .env (.leak "bob" n22LeakSpqr)] := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hf := filesOf_bobSessPath_eq (validRealCall2Files_scrub_cliFilePath h)
  have hval := h; unfold ValidRealCall2Files at hval; simp only [Bool.and_eq_true] at hval
  have hrec := hval.2
  cases hev : cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true] at hrec
    obtain ⟨⟨⟨hne, hcanon⟩, hany⟩, hspqr⟩ := hrec
    have hne' : rec_ ≠ [] := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne; exact hne
    have hcanon' : rec_ = recordBytes (decodeRecordRaw rec_) := beq_iff_eq.mp hcanon
    have hspqr' : n22LeakSpqr = (decodeRecordRaw rec_).current.pqRatchetState :=
      n22LeakSpqr_eq_fast.trans (beq_iff_eq.mp hspqr)
    obtain ⟨rc, hrc_mem, hrc_ok⟩ := List.any_eq_true.mp hany
    rcases hck : rc.chainKey with _ | ck
    · simp [hck] at hrc_ok
    · simp only [hck, beq_iff_eq] at hrc_ok
      have hck_eq : n22LeakKey1 = ck.2 := n22LeakKey1_eq_fast.trans hrc_ok.symm
      have hrecord_eq :
          (mkTurn aDir (filesOf (scrubList files2)) sent false).records r "bob" =
            some (recordBytes (decodeRecordRaw rec_)) := by
        unfold CliTurn.records mkTurn
        simp only [hba, ↓reduceIte, sessionPathOf_bob_eq ha, hf, hev]
        split
        · exact absurd ‹_› hne'
        · exact congrArg some hcanon'
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨"bob", n22LeakKey1, Or.inr (Or.inr ⟨decodeRecordRaw rec_, hrecord_eq,
          Or.inr (Or.inr (Or.inl ⟨rc, hrc_mem, Or.inr (Or.inl ⟨ck, hck, hck_eq⟩)⟩))⟩), rfl⟩
      · exact ⟨"bob", n22LeakSpqr, Or.inr (Or.inr ⟨decodeRecordRaw rec_, hrecord_eq,
          Or.inr (Or.inr (Or.inr hspqr'))⟩), rfl⟩

private theorem n22Inp3_eq_mkInp (files2 : List (String × HwBytes)) :
    n22Inp3 files2 = mkInp n22Call3 (scrubList files2) := by
  simp [n22Inp3, mkInp, n22Call3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

/-- Real-primitive direct-ELF `ImplHalf` for `N22ConsumeMessageKeyOffByOneChainUpdateCli` from
`ValidRealCall0Files`, `ValidRealCall2Files`, and four concrete CLI runs. -/
theorem impl_half_real_of_four_calls_validReal
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hValid2 : ValidRealCall2Files files2 = true)
    (hRun0 : cliRunElf H addrs n22Inp0 = some (n22Out0 files0))
    (hRun1 : cliRunElf H addrs (n22Inp1 files0) = some (n22Out1 files1))
    (hRun2 : cliRunElf H addrs n22Inp2 = some (n22Out2 files2))
    (hRun3 : cliRunElf H addrs (n22Inp3 files2) = some (n22Out3 files3)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n22Setup) H n22Trace := by
  rw [fits_eq_hb]; rw [n22Inp0_eq_hb] at hRun0; rw [n22Inp2_eq_hb] at hRun2
  refine ss_impl_half_real_pinned_prefix3 (w := hbSetup)
    (by decide +kernel) realPubKeysMatchTable_hb rfl rfl hbBundle_blob_eq
    sentWireFast_head_ne_whisper (by decide +kernel) sentWireFast_pqFromHonest
    ssCall2_sentWireFast_evRecv n22Trace_eq.symm
    (fun _ => n22Trace_eq ▸ invertsGuarded_of_noInverts rfl)
    H addrs files0 (filesOf files1) (filesOf files2) hValid0 hRun0 hRun1 hRun2 ?_
  intro interp _ _
  let r := compRecordsReal interp hbSetup
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hNoMatch2 : ¬ PreKeyNoMatch r
      (mkTurn (scrub (filesOf files1)) (filesOf (Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssBobBaseFiles hbSetup))
        (sentBody ssC1Out).toList false)
      (ssCall2 sentWireFast ssC2Coins) := by
    rintro ⟨_, _, _, rec_, hrec, _⟩
    exact nomatch ((hbBobBaseFiles_no_session (r := r) rfl (scrub (filesOf files1))
      (sentBody ssC1Out).toList false).symm.trans hrec)
  let t3 := mkTurn (scrub (filesOf files1)) (filesOf (scrubList files2))
    (sentBody ssC1Out).toList false
  have hAfter2 :
      (mkTurn (scrub (filesOf files1))
          (filesOf (Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssBobBaseFiles hbSetup))
          (sentBody ssC1Out).toList false).after
        r (ssCall2 sentWireFast ssC2Coins) 0 ssC2Out (filesOf files2) = t3 := by
    rw [after_bob_mkTurn_real rfl hNoMatch2,
      scrub_filesOf_eq_filesOf_scrubList (validRealCall2Files_cliFilePath hValid2)]
    simp [t3, ssCall2]
  have hLeaks3 : LeaksFrom r t3
      [.env (.leak "bob" n22LeakKey1), .env (.leak "bob" n22LeakSpqr)] :=
    validRealCall2Files_leaksFrom rfl hValid2 (scrub (filesOf files1)) (sentBody ssC1Out).toList
  have hVal3 : ValidCall interp r t3 n22Call3 := by
    have hc3Len : n22StopCoinsFast.length = 32 := by decide +kernel
    have hStdin3 : checkRecvStdinBounded [] = true := by decide +kernel
    dsimp only [ValidCall, BobCallAllowed, n22Call3, t3]
    exact ⟨hc3Len, stdinBounded_recv_of_check hStdin3,
      by simpa [mkTurn, hba] using validRealCall2Files_scrub_bounded hValid2,
      (fun h => nomatch h), Or.inr rfl, rfl, rfl,
      Or.inr ⟨rfl, Or.inl (by decide), fun q hq => by simp [parsePreKeyWire] at hq⟩⟩
  have hInp3 : InputsFor n22Call3 (t3.dirs "bob") (n22Inp3 files2) := by
    dsimp only [t3, mkTurn]; simp only [hba, ↓reduceIte]; rw [n22Inp3_eq_mkInp]
    exact inputsFor_of_cliFilePaths n22Call3 (scrubList files2)
      (validRealCall2Files_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
      (validRealCall2Files_scrub_len hValid2) (fun _ h => nomatch h)
      (by change n22StopCoinsFast.length < 2 ^ 31; decide +kernel)
  have hEv3 : runEventOf n22Call3 (some (1, [])) = n22StopEv := by
    unfold runEventOf runInput n22Call3 n22StopEv; rw [n22StopCoins_eq_fast]; rfl
  rw [hAfter2]
  unfold n22SuffixEvents
  rw [← hEv3]
  exact CliTraces.step
    (leaks := [.env (.leak "bob" n22LeakKey1), .env (.leak "bob" n22LeakSpqr)])
    hLeaks3 hVal3 hInp3 hRun3 (CliTraces.done _)

/-- Drop-in real-primitive direct-ELF `ImplHalf` accepting `ValidCall0Files`, `ValidCall1Files`,
`ValidRealCall2Files`, and `ValidRealCall3Files`. -/
theorem impl_half_real_of_four_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidRealCall2Files files2 = true)
    (_hValid3 : ValidRealCall3Files files3 = true)
    (hRun0 : cliRunElf H addrs n22Inp0 = some (n22Out0 files0))
    (hRun1 : cliRunElf H addrs (n22Inp1 files0) = some (n22Out1 files1))
    (hRun2 : cliRunElf H addrs n22Inp2 = some (n22Out2 files2))
    (hRun3 : cliRunElf H addrs (n22Inp3 files2) = some (n22Out3 files3)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n22Setup) H n22Trace :=
  impl_half_real_of_four_calls_validReal H addrs files0 files1 files2 files3
    (validRealCall0Files_of_validCall0Files hValid0) hValid2 hRun0 hRun1 hRun2 hRun3

end Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.ImplTraceReal
