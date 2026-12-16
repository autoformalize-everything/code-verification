/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import LibsignalBinary.Specifications.RecordCodecs.Proto
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit

/-!
# Real-Primitive Direct-ELF 4-Call CLI Implementation Trace Builder for `Exit1EagerSessionCommitCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesReal Witnesses.Exit1EagerSessionCommitCli.setup` on any
`H : Arm64.Process.ElfImage` under `elfRel` (with zero `RealHooksAgreeOnInput` obligations)
to four `cliRunElf H addrs` call outcomes (`eescInp0`, `eescInp1`, `eescInp2`, `eescInp3` →
`eescOut0`, `eescOut1`, `eescOut2` with `exit = 1`, `eescOut3`), validated by `ValidCall0Files`,
`ValidCall1Files`, and `ValidCall2Files`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.ImplTrace

open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open CryptoVerification.RecordCodecs (decodeFieldsLoop)
open CryptoVerification.SignalSession
  (CliElfAddrs Inputs Outcome cliRunElf filesOf partyDirs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (ProtocolSetup sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces DirectorySnapshot FilesBounded InputsFor ValidCall aliceUuid
   peerNameOf peerOf runEventOf runInput scrub)
open Symbolic.BugInjection (CliSetupMatchesReal cliCompShapeReal hexBytes)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (after_bob_exit1_mkTurn_real filesOf_bobSessPath_eq nat_repr_one
   pqFromHonest_ssC1Out_of_pqRatchetMatches pqRatchetMatches sessionPathOf_bob_eq
   ss_impl_half_real_prefix3)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (compRecordsReal realPubKeysMatchTable_hb validRealCall0Files_of_validCall0Files)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evSend nil_eq_hexBytes rngMsg39)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files bobSessPath canonicalPreKey_head_ne_whisper canonicalPreKey_of_check
   checkCanonicalPreKey checkRecvStdinBounded hbBundle_blob_eq invertsGuarded_of_noInverts mkInp
   mkTurn ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins scrubList scrub_filesOf_eq_filesOf_scrubList
   ssC1Out ssC1Pt ssC2Coins ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept (hexDigit hexBytes_ofList)
open Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit
  (ev0 ev1 ev2Rej ev3BobSend trace_eq_evs)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath cliEvalAt filesBounded_of_cliFilePaths inputsFor_of_cliFilePaths)

/-! ## Fast Pre-Elaborated Witness Byte Slices (`eescC2Msg`, `eescC3Coins`, `eescC3Out`) -/

section FastWitnessBytes

attribute [local irreducible] Symbolic.BugInjection.hexBytes

def rawC2Msg : HwBytes := ev2Rej.input
def rawC3Coins : HwBytes := ev3BobSend.coins
def rawC3Out : HwBytes :=
  match ev3BobSend.exit with
  | some (_, out) => out
  | none => []

local elab "eesc_chars_of_hex_def" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "expected hexBytes <strVal>, got {sLit}"

local elab "eesc_str_of_hex_def" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

def eescC2Chars : List Char := eesc_chars_of_hex_def rawC2Msg
private theorem rawC2Msg_eq_hex : rawC2Msg = hexBytes (eesc_str_of_hex_def rawC2Msg) := rfl
private theorem rawC2Msg_str_eq : (eesc_str_of_hex_def rawC2Msg) = String.ofList eescC2Chars := rfl
def eescC2Msg : HwBytes := hexBytes.go hexDigit eescC2Chars

private theorem rawC2Msg_eq_fast : rawC2Msg = eescC2Msg := by
  change rawC2Msg = hexBytes.go hexDigit eescC2Chars
  rw [rawC2Msg_eq_hex, rawC2Msg_str_eq, hexBytes_ofList]

def eescC3CoinsChars : List Char := eesc_chars_of_hex_def rawC3Coins
private theorem rawC3Coins_eq_hex : rawC3Coins = hexBytes (eesc_str_of_hex_def rawC3Coins) := rfl
private theorem rawC3Coins_str_eq :
    (eesc_str_of_hex_def rawC3Coins) = String.ofList eescC3CoinsChars := rfl
def eescC3Coins : HwBytes := hexBytes.go hexDigit eescC3CoinsChars

private theorem rawC3Coins_eq_fast : rawC3Coins = eescC3Coins := by
  change rawC3Coins = hexBytes.go hexDigit eescC3CoinsChars
  rw [rawC3Coins_eq_hex, rawC3Coins_str_eq, hexBytes_ofList]

def eescC3OutChars : List Char := eesc_chars_of_hex_def rawC3Out
private theorem rawC3Out_eq_hex : rawC3Out = hexBytes (eesc_str_of_hex_def rawC3Out) := rfl
private theorem rawC3Out_str_eq :
    (eesc_str_of_hex_def rawC3Out) = String.ofList eescC3OutChars := rfl
def eescC3Out : HwBytes := hexBytes.go hexDigit eescC3OutChars

private theorem rawC3Out_eq_fast : rawC3Out = eescC3Out := by
  change rawC3Out = hexBytes.go hexDigit eescC3OutChars
  rw [rawC3Out_eq_hex, rawC3Out_str_eq, hexBytes_ofList]

end FastWitnessBytes

/-! ## Concrete 4-Call Inputs and Outcomes -/

def eescCall3 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := ssC1Pt
  coins := eescC3Coins

def eescInp0 : Inputs := ssInp0 Witnesses.Exit1EagerSessionCommitCli.setup
def eescInp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
def eescInp2 : Inputs := ssInp2 Witnesses.Exit1EagerSessionCommitCli.setup eescC2Msg ssC2Coins
def eescInp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ eescCall3.extra
  stdin := ssC1Pt

def eescOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
def eescOut1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
/-- Call 2 exits with status `1`, empty stdout, and eagerly persisted files `files2`. -/
def eescOut2 (files2 : List (String × HwBytes)) : Outcome := .exited 1 [] (filesOf files2)
def eescOut3 (files3 : List (String × HwBytes)) : Outcome := .exited 0 eescC3Out (filesOf files3)

/-! ## Protobuf Tag-7 (`receiver_chains`) Wire Scanner & `ValidCall2Files` -/

/-- Scans `SessionStructure` protobuf fields, returning `true` iff any tag-`7` (`receiver_chains`)
field occurs. -/
def mergeHasTag7 (acc : Bool) (tag : Nat) (wt : WireType) (bs : HwBytes) :
    Option (Bool × HwBytes) :=
  match wt with
  | .varint => (decodeVarint bs).map fun (_, r) => (acc || (tag == 7), r)
  | .lengthDelimited => (mergeBytes wt bs).map fun (_, r) => (acc || (tag == 7), r)
  | _ => none

/-- Outer `RecordStructure` decoder extracting field `1` (`current_session`) and running
`mergeHasTag7`. -/
def mergeOuterTag7 (_acc : Option Bool) (tag : Nat) (wt : WireType) (bs : HwBytes) :
    Option (Option Bool × HwBytes) :=
  match tag with
  | 1 => (mergeBytes wt bs).bind fun (inner, rest) =>
      (decodeFieldsLoop mergeHasTag7 inner.length false inner).map fun b => (some b, rest)
  | _ => none

/-- Returns `some b` where `b = true` iff the encoded `RecordStructure`'s `current_session` contains
at least one tag-`7` (`receiver_chains`) field. -/
def sessionHasTag7 (bs : HwBytes) : Option Bool :=
  (decodeFieldsLoop mergeOuterTag7 bs.length none bs).join

/-- Decidable check on Bob's post-Call-2 directory snapshot (`files2`):
1. Every entry uses a valid `CliFilePath`.
2. Every scrubbed entry is `< 2^31` bytes.
3. `bobSessPath` is present and non-empty (retaining `sessionHasTag7 rec_ == some false` so
   `Files.eescFiles2_valid` remains definitionally identical). -/
def ValidCall2Files (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (Arm64.normalizePath bobSessPath) none (scrubList files2) with
  | some rec_ => !rec_.isEmpty && (sessionHasTag7 rec_ == some false)
  | none => false

/-! ## `ValidCall2Files` Unpacking & Event Equality Helpers -/

private theorem validCall2Files_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : ∀ x ∈ files2, CliFilePath x.1 := by
  unfold ValidCall2Files at h; simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validCall2Files_scrub_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : ∀ x ∈ scrubList files2, CliFilePath x.1 :=
  fun x hx => validCall2Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validCall2Files_scrub_len {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : ∀ x ∈ scrubList files2, x.2.length < 2 ^ 31 := by
  unfold ValidCall2Files at h; simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validCall2Files_scrub_bounded {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : FilesBounded (filesOf (scrubList files2)) :=
  filesBounded_of_cliFilePaths (validCall2Files_scrub_cliFilePath h)
    (validCall2Files_scrub_len h)

private theorem validCall2Files_bob_records_ne_none {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) {r : ProtocolSetup} (ha : r.alice = "alice")
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (scrubList files2)) sent bobOff).records r "bob" ≠ none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hf := filesOf_bobSessPath_eq (validCall2Files_scrub_cliFilePath h)
  have hval := h; unfold ValidCall2Files at hval; simp only [Bool.and_eq_true] at hval
  have hrec := hval.2
  cases hev : cliEvalAt (Arm64.normalizePath bobSessPath) none (scrubList files2) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    unfold DY.Libsignal.Composed.Refinement.Cli.CliTurn.records mkTurn
    simp only [hba, ↓reduceIte, sessionPathOf_bob_eq ha, hf, hev, hrec.1, ne_eq, reduceCtorEq,
      not_false_eq_true]

private theorem eescPqRatchetMatches_ok : pqRatchetMatches eescC2Msg = true := by
  decide +kernel

private theorem eescInp3_eq_mkInp (files2 : List (String × HwBytes)) :
    eescInp3 files2 = mkInp eescCall3 (scrubList files2) := by
  simp [eescInp3, mkInp, eescCall3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInit_eq_ev0 : evInit = ev0 := by
  unfold evInit ev0 Witnesses.Exit1EagerSessionCommitCli.trace
  dsimp only; rw [bunBytes_eq_hex, nil_eq_hexBytes]; rfl

private theorem evSend_eq_ev1 : evSend = ev1 := by
  unfold evSend ev1 Witnesses.Exit1EagerSessionCommitCli.trace
  dsimp only; rw [ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem eesc_ev2_eq :
    runEventOf (ssCall2 eescC2Msg ssC2Coins) (some (1, [])) = ev2Rej := by
  unfold runEventOf runInput ssCall2
  change { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, input := eescC2Msg, coins := ssC2Coins,
           exit := some (1, []) } = ev2Rej
  rw [← rawC2Msg_eq_fast, ← rngMsg39_eq_ssC2Coins, nil_eq_hexBytes]; rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem eesc_ev3_eq :
    runEventOf eescCall3 (some (0, eescC3Out)) = ev3BobSend := by
  unfold runEventOf runInput eescCall3
  change { party := "bob", cmd := .send ⟨aliceUuid, 1⟩, input := ssC1Pt, coins := eescC3Coins,
           exit := some (0, eescC3Out) } = ev3BobSend
  rw [← ptB_eq_ssC1Pt, ptB_eq_hex, ← rawC3Coins_eq_fast, ← rawC3Out_eq_fast]; rfl

/-! ## Top-Level Real-Primitive Direct-ELF 4-Call `ImplHalf` Builder -/

/-- Real-primitive direct-ELF `ImplHalf` for `Exit1EagerSessionCommitCli` under `elfRel` from
four concrete CLI runs (`alice init`, `alice send`, `bob recv` exiting `1` with eagerly persisted
session `files2`, and `bob send` on `files2` exiting `0`). -/
theorem impl_half_real_of_four_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidCall2Files files2 = true)
    (hRun0 : cliRunElf H addrs eescInp0 = some (eescOut0 files0))
    (hRun1 : cliRunElf H addrs (eescInp1 files0) = some (eescOut1 files1))
    (hRun2 : cliRunElf H addrs eescInp2 = some (eescOut2 files2))
    (hRun3 : cliRunElf H addrs (eescInp3 files2) = some (eescOut3 files3)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesReal Witnesses.Exit1EagerSessionCommitCli.setup)
      H Witnesses.Exit1EagerSessionCommitCli.trace := by
  have hCanon : checkCanonicalPreKey eescC2Msg = true := by decide +kernel
  have hEvs : [.run evInit, .run evSend, .run ev2Rej, .run ev3BobSend] =
      Witnesses.Exit1EagerSessionCommitCli.trace := by
    rw [evInit_eq_ev0, evSend_eq_ev1]; exact trace_eq_evs.symm
  refine ss_impl_half_real_prefix3 (w := Witnesses.Exit1EagerSessionCommitCli.setup)
    (by decide +kernel) realPubKeysMatchTable_hb rfl rfl hbBundle_blob_eq
    (canonicalPreKey_head_ne_whisper (canonicalPreKey_of_check hCanon)) (by decide +kernel)
    (pqFromHonest_ssC1Out_of_pqRatchetMatches eescPqRatchetMatches_ok)
    eesc_ev2_eq hEvs (fun _ => invertsGuarded_of_noInverts rfl)
    H addrs files0 (filesOf files1) (filesOf files2)
    (validRealCall0Files_of_validCall0Files hValid0) hRun0 hRun1 hRun2 ?_
  intro interp _ _
  let r := compRecordsReal interp Witnesses.Exit1EagerSessionCommitCli.setup
  have hba : ("bob" : String) ≠ "alice" := by decide
  let t3 := mkTurn (scrub (filesOf files1)) (filesOf (scrubList files2))
    (sentBody ssC1Out).toList false
  have hAfter2 :
      (mkTurn (scrub (filesOf files1))
          (filesOf (Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssBobBaseFiles
            Witnesses.Exit1EagerSessionCommitCli.setup))
          (sentBody ssC1Out).toList false).after
        r (ssCall2 eescC2Msg ssC2Coins) 1 [] (filesOf files2) = t3 := by
    rw [after_bob_exit1_mkTurn_real rfl,
      scrub_filesOf_eq_filesOf_scrubList (validCall2Files_cliFilePath hValid2)]
  have hVal3 : ValidCall interp r t3 eescCall3 := by
    have hc3Len : eescC3Coins.length = 64 := by decide +kernel
    have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
    have hsentLen : (sentBody ssC1Out).toList.length < 2 ^ 32 - 1 := by
      cases sentBody ssC1Out <;> simp
    have hpeerB : peerOf r "bob" = ⟨aliceUuid, 1⟩ := by
      simp [peerOf, peerNameOf, show r.alice = "alice" from rfl, hba]
    dsimp only [ValidCall, DY.Libsignal.Composed.Refinement.Cli.StdinBounded, BobCallAllowed,
      eescCall3, t3]
    exact ⟨hc3Len, hptLen, by simpa [mkTurn, hba] using validCall2Files_scrub_bounded hValid2,
      (fun h => nomatch h), Or.inr rfl, hpeerB.symm, rfl, hsentLen,
      validCall2Files_bob_records_ne_none hValid2 rfl (scrub (filesOf files1))
        (sentBody ssC1Out).toList false⟩
  have hInp3 : InputsFor eescCall3 (t3.dirs "bob") (eescInp3 files2) := by
    dsimp only [t3, mkTurn]; simp only [hba, ↓reduceIte]; rw [eescInp3_eq_mkInp]
    exact inputsFor_of_cliFilePaths eescCall3 (scrubList files2)
      (validCall2Files_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
      (validCall2Files_scrub_len hValid2) (fun _ h => nomatch h)
      (by change eescC3Coins.length < 2 ^ 31; decide +kernel)
  rw [hAfter2, ← eesc_ev3_eq]
  exact CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal3 hInp3 hRun3 (CliTraces.done _)

end Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.ImplTrace
