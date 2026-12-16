/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.Blobs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.RealDisproof -- proof-setup: allow-public-import
import Symbolic.Specifications.Concrete.SessionRecord
import Symbolic.Specifications.Concrete.SessionRecordDecidable
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real

/-!
# Real-Primitive Direct-ELF 4-Call + 2-Leak CLI Implementation Trace Builder for `N39`

Reduces `(cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n39Setup) H trace` on any
`H : Arm64.Process.ElfImage` to four `cliRunElf H addrs` outcomes (`n39Inp0`, `n39Inp1 files0`,
`n39Inp2`, `n39Inp3 files2` -> `n39Out0..3`) validated by `ValidRealCall0Files`,
`ValidRealCall1FilesN39`, and `ValidRealCall2FilesN39`, with zero `RealHooksAgreeOnInput` or
`sameCliEval` obligations.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.ImplTraceReal

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (normalizePath)
open Arm64.Process (ElfImage)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf filesOf partyDirs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Rust (recordBytes)
open DY.Libsignal.Rust.DecodeRecord (decodeRecordRaw)
open DY.Libsignal.Composed.Refinement (PqFromHonest ProtocolSetup sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded InputsFor LeaksFrom
   PreKeyNoMatch ValidCall aliceUuid runEventOf scrub)
open Symbolic.BugInjection (cliCompShapeReal)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli (trace)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (after_bob_mkTurn_real filesOf_aliceSessPath_eq filesOf_bobSessPath_eq hbBobBaseFiles_no_session
   nat_repr_one sentWireFast_head_ne_whisper sentWireFast_pqFromHonest sessionPathOf_alice_eq
   sessionPathOf_bob_eq ssCall2_sentWireFast_evRecv ss_impl_half_real_pinned_prefix3)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files compRecordsReal realPubKeysMatchTable_hb
   validRealCall0Files_of_validCall0Files)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files aliceSessPath bobSessPath checkRecvStdinBounded hbBundle_blob_eq invertsGuarded_of_noInverts
   mkInp mkTurn scrubList scrub_filesOf_eq_filesOf_scrubList ssBobBaseFiles ssC1Out ssC2Coins
   ssC2Out ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2 stdinBounded_recv_of_check)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real (body3Fast_n39)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real (hbSetup)
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Blobs
  (coins3Fast coins3Fast_length in3Fast leakCk1Fast leakSpqr1Fast out3Fast)
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.RealDisproof
  (ev3 in3Fast_split n39Events_eq n39Setup)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath cliEvalAt filesBounded_of_cliFilePaths inputsFor_of_cliFilePaths)

@[expose] def n39Call3 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := in3Fast
  coins := coins3Fast

@[expose] def n39Inp0 : Inputs := ssInp0 n39Setup
@[expose] def n39Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def n39Inp2 : Inputs := ssInp2 n39Setup sentWireFast ssC2Coins

@[expose] def n39Inp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ n39Call3.extra
  stdin := in3Fast

@[expose] def n39Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def n39Out1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def n39Out2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2
@[expose] def n39Out3 (files3 : List (String × HwBytes)) : Outcome :=
  .exited 0 out3Fast (filesOf files3)

/-- Validates Alice's Call 1 output files (`files1`): valid paths and canonical `recordBytes`
decoding containing `leakCk1Fast` in `senderChain.chainKey` and `leakSpqr1Fast` in `pqRatchetState`
(discharging Alice's two `KeyInRecord` leaks at `t3`). -/
@[expose] def ValidRealCall1FilesN39 (files1 : List (String × HwBytes)) : Bool :=
  files1.all (fun f => decide (CliFilePath f.1)) &&
  (match cliEvalAt (normalizePath aliceSessPath) none (scrubList files1) with
   | some rec_ =>
     let rr := decodeRecordRaw rec_
     !rec_.isEmpty &&
     (rec_ == recordBytes rr) &&
     (match rr.current.senderChain with
      | some sc =>
        match sc.chainKey with
        | some ck => ck.2 == leakCk1Fast
        | none => false
      | none => false) &&
     (leakSpqr1Fast == rr.current.pqRatchetState)
   | none => false)

/-- Validates Bob's clean Call 2 output files (`files2`) under `elfRel`: valid paths, `< 2^31`
scrubbed file bounds, and a non-empty session record at `bobSessPath` (discharging
`t3.records ... "bob" ≠ none` for Call 3's `Whisper` `BobCallAllowed` branch). -/
@[expose] def ValidRealCall2FilesN39 (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
   | some rec_ => !rec_.isEmpty
   | none => false)

@[expose] def ValidRealCall3FilesN39 (_files3 : List (String × HwBytes)) : Bool := true

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem fits_eq_hb : CliSetupMatchesRealPinned n39Setup = CliSetupMatchesRealPinned hbSetup := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem n39Inp0_eq_hb : n39Inp0 = ssInp0 hbSetup := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem n39Inp2_eq_hb : n39Inp2 = ssInp2 hbSetup sentWireFast ssC2Coins := rfl

private theorem validRealCall1FilesN39_cliFilePath {files1 : List (String × HwBytes)}
    (h : ValidRealCall1FilesN39 files1 = true) : ∀ x ∈ files1, CliFilePath x.1 := by
  unfold ValidRealCall1FilesN39 at h; simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1 x hx)

private theorem validRealCall1FilesN39_scrub_cliFilePath {files1 : List (String × HwBytes)}
    (h : ValidRealCall1FilesN39 files1 = true) : ∀ x ∈ scrubList files1, CliFilePath x.1 :=
  fun x hx => validRealCall1FilesN39_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validRealCall1FilesN39_leaksFrom {r : ProtocolSetup}
    (ha : r.alice = "alice") {files1 : List (String × HwBytes)}
    (h : ValidRealCall1FilesN39 files1 = true) (bDir : DirectorySnapshot) (sent : List HwBytes) :
    LeaksFrom r (mkTurn (filesOf (scrubList files1)) bDir sent false)
      [.env (.leak "alice" leakCk1Fast), .env (.leak "alice" leakSpqr1Fast)] := by
  have hf := filesOf_aliceSessPath_eq (validRealCall1FilesN39_scrub_cliFilePath h)
  have hval := h; unfold ValidRealCall1FilesN39 at hval; simp only [Bool.and_eq_true] at hval
  have hrec := hval.2
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files1) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true] at hrec
    obtain ⟨⟨⟨hne, hcanon⟩, hsc_ok⟩, hspqr⟩ := hrec
    have hne' : rec_ ≠ [] := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne; exact hne
    have hcanon' : rec_ = recordBytes (decodeRecordRaw rec_) := beq_iff_eq.mp hcanon
    have hspqr' : leakSpqr1Fast = (decodeRecordRaw rec_).current.pqRatchetState :=
      beq_iff_eq.mp hspqr
    rcases hsc : (decodeRecordRaw rec_).current.senderChain with _ | sc
    · simp [hsc] at hsc_ok
    · simp only [hsc] at hsc_ok
      rcases hck : sc.chainKey with _ | ck
      · simp [hck] at hsc_ok
      · simp only [hck, beq_iff_eq] at hsc_ok
        have hrecord_eq :
            (mkTurn (filesOf (scrubList files1)) bDir sent false).records r "alice" =
              some (recordBytes (decodeRecordRaw rec_)) := by
          unfold CliTurn.records mkTurn
          simp only [↓reduceIte, sessionPathOf_alice_eq ha, hf, hev]
          split
          · exact absurd ‹_› hne'
          · exact congrArg some hcanon'
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨"alice", leakCk1Fast, Or.inr (Or.inr ⟨decodeRecordRaw rec_, hrecord_eq,
            Or.inr (Or.inl ⟨sc, hsc, Or.inr ⟨ck, hck, hsc_ok.symm⟩⟩)⟩), rfl⟩
        · exact ⟨"alice", leakSpqr1Fast, Or.inr (Or.inr ⟨decodeRecordRaw rec_, hrecord_eq,
            Or.inr (Or.inr (Or.inr hspqr'))⟩), rfl⟩

private theorem validRealCall2FilesN39_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidRealCall2FilesN39 files2 = true) : ∀ x ∈ files2, CliFilePath x.1 := by
  unfold ValidRealCall2FilesN39 at h; simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validRealCall2FilesN39_scrub_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidRealCall2FilesN39 files2 = true) : ∀ x ∈ scrubList files2, CliFilePath x.1 :=
  fun x hx => validRealCall2FilesN39_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validRealCall2FilesN39_scrub_len {files2 : List (String × HwBytes)}
    (h : ValidRealCall2FilesN39 files2 = true) : ∀ x ∈ scrubList files2, x.2.length < 2 ^ 31 := by
  unfold ValidRealCall2FilesN39 at h; simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validRealCall2FilesN39_scrub_bounded {files2 : List (String × HwBytes)}
    (h : ValidRealCall2FilesN39 files2 = true) : FilesBounded (filesOf (scrubList files2)) :=
  filesBounded_of_cliFilePaths (validRealCall2FilesN39_scrub_cliFilePath h)
    (validRealCall2FilesN39_scrub_len h)

private theorem validRealCall2FilesN39_bob_records_ne_none {r : ProtocolSetup}
    (ha : r.alice = "alice") {files2 : List (String × HwBytes)}
    (h : ValidRealCall2FilesN39 files2 = true) (aDir : DirectorySnapshot) (sent : List HwBytes)
    (bobOff : Bool) :
    (mkTurn aDir (filesOf (scrubList files2)) sent bobOff).records r "bob" ≠ none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hf := filesOf_bobSessPath_eq (validRealCall2FilesN39_scrub_cliFilePath h)
  have hval := h; unfold ValidRealCall2FilesN39 at hval; simp only [Bool.and_eq_true] at hval
  have hrec := hval.2
  cases hev : cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    unfold CliTurn.records mkTurn
    simp only [hba, ↓reduceIte, sessionPathOf_bob_eq ha, hf, hev]
    split
    · exact absurd ‹_› hrec
    · intro hnone; nomatch hnone

private theorem n39Inp3_eq_mkInp (files2 : List (String × HwBytes)) :
    n39Inp3 files2 = mkInp n39Call3 (scrubList files2) := by
  simp [n39Inp3, mkInp, n39Call3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem body3Fast_pqFromHonest (sent : List HwBytes) :
    PqFromHonest sent body3Fast_n39 := by
  intro m hm
  have hbad : (SignalMessage.tryFrom protoSignalCodec body3Fast_n39).isOk = false := by
    decide +kernel
  rw [hm] at hbad; cases hbad

/-- Real-primitive direct-ELF `ImplHalf` for `N39SignalMessageVersionLowNibbleMaskCli` from
`ValidRealCall0Files`, `ValidRealCall1FilesN39`, `ValidRealCall2FilesN39`, and four concrete CLI
runs. -/
theorem impl_half_real_of_four_calls_validReal
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hValid1 : ValidRealCall1FilesN39 files1 = true)
    (hValid2 : ValidRealCall2FilesN39 files2 = true)
    (hRun0 : cliRunElf H addrs n39Inp0 = some (n39Out0 files0))
    (hRun1 : cliRunElf H addrs (n39Inp1 files0) = some (n39Out1 files1))
    (hRun2 : cliRunElf H addrs n39Inp2 = some (n39Out2 files2))
    (hRun3 : cliRunElf H addrs (n39Inp3 files2) = some (n39Out3 files3)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n39Setup) H trace := by
  rw [fits_eq_hb]; rw [n39Inp0_eq_hb] at hRun0; rw [n39Inp2_eq_hb] at hRun2
  refine ss_impl_half_real_pinned_prefix3 (w := hbSetup)
    (by decide +kernel) realPubKeysMatchTable_hb rfl rfl hbBundle_blob_eq
    sentWireFast_head_ne_whisper (by decide +kernel) sentWireFast_pqFromHonest
    ssCall2_sentWireFast_evRecv n39Events_eq
    (fun _ => n39Events_eq ▸ invertsGuarded_of_noInverts rfl)
    H addrs files0 (filesOf files1) (filesOf files2) hValid0 hRun0 hRun1 hRun2 ?_
  intro interp _ _
  let r := compRecordsReal interp hbSetup
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hScrub1 : scrub (filesOf files1) = filesOf (scrubList files1) :=
    scrub_filesOf_eq_filesOf_scrubList (validRealCall1FilesN39_cliFilePath hValid1)
  have hNoMatch2 : ¬ PreKeyNoMatch r
      (mkTurn (filesOf (scrubList files1)) (filesOf (ssBobBaseFiles hbSetup))
        (sentBody ssC1Out).toList false)
      (ssCall2 sentWireFast ssC2Coins) := by
    rintro ⟨_, _, _, rec_, hrec, _⟩
    exact nomatch ((hbBobBaseFiles_no_session (r := r) rfl (filesOf (scrubList files1))
      (sentBody ssC1Out).toList false).symm.trans hrec)
  let t3 := mkTurn (filesOf (scrubList files1)) (filesOf (scrubList files2))
    (sentBody ssC1Out).toList false
  have hAfter2 :
      (mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles hbSetup))
          (sentBody ssC1Out).toList false).after
        r (ssCall2 sentWireFast ssC2Coins) 0 ssC2Out (filesOf files2) = t3 := by
    rw [hScrub1, after_bob_mkTurn_real rfl hNoMatch2,
      scrub_filesOf_eq_filesOf_scrubList (validRealCall2FilesN39_cliFilePath hValid2)]
    simp [t3, ssCall2]
  have hLeaks3 : LeaksFrom r t3
      [.env (.leak "alice" leakCk1Fast), .env (.leak "alice" leakSpqr1Fast)] :=
    validRealCall1FilesN39_leaksFrom rfl hValid1 (filesOf (scrubList files2))
      (sentBody ssC1Out).toList
  have hVal3 : ValidCall interp r t3 n39Call3 := by
    have hStdin3 : checkRecvStdinBounded in3Fast = true := by decide +kernel
    have hBobRec3 := validRealCall2FilesN39_bob_records_ne_none (r := r) rfl hValid2
      (filesOf (scrubList files1)) (sentBody ssC1Out).toList false
    dsimp only [ValidCall, BobCallAllowed, n39Call3, t3]
    exact ⟨coins3Fast_length, stdinBounded_recv_of_check hStdin3,
      by simpa [mkTurn, hba] using validRealCall2FilesN39_scrub_bounded hValid2,
      (fun h => nomatch h), Or.inr rfl, rfl, rfl,
      Or.inl ⟨hBobRec3, body3Fast_n39, in3Fast_split.1, body3Fast_pqFromHonest _⟩⟩
  have hInp3 : InputsFor n39Call3 (t3.dirs "bob") (n39Inp3 files2) := by
    dsimp only [t3, mkTurn]; simp only [hba, ↓reduceIte]; rw [n39Inp3_eq_mkInp]
    exact inputsFor_of_cliFilePaths n39Call3 (scrubList files2)
      (validRealCall2FilesN39_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
      (validRealCall2FilesN39_scrub_len hValid2) (fun _ h => nomatch h)
      (by rw [show n39Call3.coins = coins3Fast from rfl, coins3Fast_length]; decide)
  rw [hAfter2]
  exact CliTraces.step
    (leaks := [.env (.leak "alice" leakCk1Fast), .env (.leak "alice" leakSpqr1Fast)])
    hLeaks3 hVal3 hInp3 hRun3 (CliTraces.done _)

/-- Drop-in real-primitive direct-ELF `ImplHalf` accepting `ValidCall0Files`,
`ValidRealCall1FilesN39`, `ValidRealCall2FilesN39`, and `ValidRealCall3FilesN39`. -/
theorem impl_half_real_of_four_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidRealCall1FilesN39 files1 = true)
    (hValid2 : ValidRealCall2FilesN39 files2 = true)
    (_hValid3 : ValidRealCall3FilesN39 files3 = true)
    (hRun0 : cliRunElf H addrs n39Inp0 = some (n39Out0 files0))
    (hRun1 : cliRunElf H addrs (n39Inp1 files0) = some (n39Out1 files1))
    (hRun2 : cliRunElf H addrs n39Inp2 = some (n39Out2 files2))
    (hRun3 : cliRunElf H addrs (n39Inp3 files2) = some (n39Out3 files3)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n39Setup) H trace :=
  impl_half_real_of_four_calls_validReal H addrs files0 files1 files2 files3
    (validRealCall0Files_of_validCall0Files hValid0) hValid1 hValid2 hRun0 hRun1 hRun2 hRun3

end Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.ImplTraceReal
