/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ConcreteBenchmark
public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# Computational Bug-Injection Disproof Predicates and Soundness Bridges

Binary-level (`List (BitVec 8) → Prop`) disproof predicates and soundness bridges for computational
bug injection on `libsignal-cli`, aligned with `CliSecureStandardModel`,
`CliSecureRandomOracleHkdf`, and the concrete benchmark corollaries `CliBinaryBenchmarkClause{1,2}`
(`Computational/Specifications/LibsignalCli/ConcreteBenchmark.lean`).

## Disproof Targets

Three separate predicates distinguish refinement failures, process-boundary violations, and
distributional game attacks:
1. **`BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect`):** single-trace refutation of Lemma 4
   byte-exact refinement, requiring no cryptographic or `SampleNTT` assumptions.
2. **`ProcessWellBehavedRefuted`:** single-trace refutation of `CliProcessWellBehaved` (`keygen`
   totality, process-boundary silence on game traces, or honest 5-call roundtrip liveness),
   catching always-failing binaries, `stderr`/pre-abort/non-zero-exit/OPK-`init` leaks, and broken
   roundtrips with no cryptographic or `SampleNTT` assumptions.
3. **`GameAdvantageRefuted`:** distributional security-game attack against the concrete benchmark
   (`N_id = 1024`, `16` sessions × `64` queries, `16` epochs, `ℓ ≤ 1024`, `w = 128`, `n = 2 ^ 16`,
   `T_A = 2 ^ 64`, `D_A = 2 ^ 32`) achieving advantage `> 1 / 4`.

Both `ProcessWellBehavedRefuted` and `GameAdvantageRefuted` imply `BenchmarkGuaranteeRefuted`
(`¬ ConcreteCliGuarantee`). `ProcessWellBehavedRefuted` also unconditionally refutes
`CliSecureStandardModel` and `CliSecureRandomOracleHkdf`, while `BenchmarkGuaranteeRefuted`
refutes `BenchmarkClause{1,2}Assumptions` for any binary satisfying `CliBinaryBenchmarkClause{1,2}`
and `BenchmarkSampleNttRare`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec

namespace BugInjection.Computational

open Arm64 (Effect Program State Step Steps StepReachesTrace)
open Arm64.Process (ElfImage ProcessExitsWith ProcessOutcome ProcessTerminatedOutcome)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519DecT x25519EncT)
open SignalPqxdh (Setup kemHonestExchangeFails)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuckKeygen CliRunsTo Inputs Outcome OutcomeMatchesProcess cliProcessInputs
  cliRun identityFile publicIdentityKeyFile realPEParamsWithKeygen)
open CryptoVerification.E2E (CliGameAdversary CliKeygenExcusedAbort SetupMatchesKeygen
  cliKeygenDirInputs cliKeygenInitInp cliKeygenInputs cliKeygenPartyPaths cliKeygenReadBack
  cliKeygenTapeLen cliPqxdhExpFlaggedWithKeygen copyPublicBundle initiateKemCoins initiateTapeLen
  keygenDirLookup keygenPartyAddress partyAddressName vecU8)
open CryptoVerification.E2E.Abstract (keygenPrimitives realMathOracles)
open CryptoVerification.LibsignalCli.Readable (CliProcessWellBehaved CliRunCallSilentAndTotal
  CliSecureRandomOracleHkdf CliSecureStandardModel keygenLastResortSeed)
open CryptoVerification.LibsignalCli.Benchmark (BenchmarkAdmissibleAdversary
  BenchmarkClause1Assumptions BenchmarkClause2Assumptions BenchmarkSampleNttRare
  CliBinaryBenchmarkClause1 CliBinaryBenchmarkClause2 ConcreteCliGuarantee benchmarkAdvantage
  benchmarkEpsTarget benchmarkMaxMsgLen benchmarkSetup)

/-! ## 1. Single-trace Lemma-4 binary refinement refutation -/

/-- Unconditional single-trace refutation of Lemma 4 byte-exact binary refinement. -/
abbrev BinaryRefinementRefuted (bytes : List (BitVec 8)) : Prop :=
  ¬ CliPqxdhBinaryCorrect bytes

/-- Any binary parsing to `elf` that fails `CliPqxdhElfCorrect elf` satisfies
`BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_not_correct {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hNotCorr : ¬ CliPqxdhElfCorrect elf) :
    BinaryRefinementRefuted bytes := by
  rintro ⟨elf', hParse', hCorr'⟩
  have hElfEq : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
  subst hElfEq
  exact hNotCorr hCorr'

/-- Sanity check: malformed ELF bytes satisfy `BinaryRefinementRefuted`. -/
theorem binaryRefinementRefuted_nil : BinaryRefinementRefuted [] := by
  rintro ⟨elf, hParse, _⟩
  have hFalse : (ElfImage.parse []).isOk = false := by decide
  rw [hParse] at hFalse
  cases hFalse

/-! ## 2. Single-trace process well-behavedness refutation -/

/-- Single-trace refutation of process-boundary silence, totality, or honest roundtrip liveness
(`CliProcessWellBehaved`). -/
def ProcessWellBehavedRefuted (bytes : List (BitVec 8)) : Prop :=
  ∀ elf, ElfImage.parse bytes = .ok elf → ¬ CliProcessWellBehaved elf

/-- Refute `CliProcessWellBehaved` via a failing or non-silent `keygen` execution without
`SampleNTT` divergence. -/
theorem processWellBehavedRefuted_of_keygen_fail {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (P : Party) (n : ℕ) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (cliKeygenTapeLen n))
    (hNoStuck : ¬ CliReachesSampleNttStuckKeygen elf (cliKeygenInputs (keygenPartyAddress P) n t))
    (hFail : ∀ fs, cliRun elf (cliKeygenInputs (keygenPartyAddress P) n t) ≠ some (.exited 0 [] fs)) :
    ProcessWellBehavedRefuted bytes := by
  intro elf' hParse' hWB
  have hElfEq : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
  subst hElfEq
  rcases hWB.keygenTotal P n hn t with ⟨fs, hOk⟩ | hStuck
  · exact hFail fs hOk
  · exact hNoStuck hStuck

/-- Refute `CliProcessWellBehaved` via a game-reachable call violating `CliRunCallSilentAndTotal`
on a trace with no excused `SampleNTT` abort. -/
theorem processWellBehavedRefuted_of_game_trace_not_silent {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    (hNotSil : ¬ CliRunCallSilentAndTotal (cliRun elf) iBad) :
    ProcessWellBehavedRefuted bytes := by
  intro elf' hParse' hWB
  have hElfEq : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
  subst hElfEq
  rcases hWB.gameTraceSilentAndTotal S ℓ qep A hSetup hℓ z hz with ⟨i, hi, hExc⟩ | hAll
  · exact hNoExc i hi hExc
  · exact hNotSil (hAll iBad hiBad)

/-- Refute `CliProcessWellBehaved` via a game-reachable call with `cliRun elf iBad = none` on a
trace with no excused `SampleNTT` abort. -/
theorem processWellBehavedRefuted_of_game_trace_none {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2) (hNone : cliRun elf iBad = none) :
    ProcessWellBehavedRefuted bytes :=
  processWellBehavedRefuted_of_game_trace_not_silent hParse A hSetup hℓ hz hNoExc hiBad
    (by simp [CliRunCallSilentAndTotal, hNone])

/-- Refute `CliProcessWellBehaved` via failure of `honestRoundtrip`. -/
theorem processWellBehavedRefuted_of_not_honestRoundtrip {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (tA tB : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (rSend : List.Vector (BitVec 8) 64) (rc : BitVec 256)
    (m : List (BitVec 8)) (hm : m.length < 10 ^ 6)
    (hFail :
      ¬ (let iKgA := cliKeygenInputs (keygenPartyAddress .A) 0 tA
         let iKgB := cliKeygenInputs (keygenPartyAddress .B) 0 tB
         CliReachesSampleNttStuckKeygen elf iKgA ∨
         CliReachesSampleNttStuckKeygen elf iKgB ∨
         ∃ fsA fsB,
           cliRun elf iKgA = some (.exited 0 [] fsA) ∧
           cliRun elf iKgB = some (.exited 0 [] fsB) ∧
           let dirA := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA
           let dirB := cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB
           ∃ ikA ikB bundleFiles,
             keygenDirLookup dirA publicIdentityKeyFile = some ikA ∧
             keygenDirLookup dirB publicIdentityKeyFile = some ikB ∧
             copyPublicBundle dirB none = some bundleFiles ∧
             let dirA0 := dirA ++ [(identityFile (partyAddressName .B), ikB)]
             let dirB0 := dirB ++ [(identityFile (partyAddressName .A), ikA)]
             let iInit := cliKeygenInitInp dirA0 bundleFiles tInit
             CliReachesSampleNttStuckKeygen elf iInit ∨
             ∃ fsInit,
               cliRun elf iInit = some (.exited 0 [] fsInit) ∧
               let dirA1 := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit
               let iSend := cliKeygenDirInputs dirA1 (.send (keygenPartyAddress .B)) [] rSend.toList m
               CliReachesSampleNttStuckKeygen elf iSend ∨
               ∃ wire fsSend,
                 cliRun elf iSend = some (.exited 0 wire fsSend) ∧
                 let iRecv := cliKeygenDirInputs dirB0 (.recv (keygenPartyAddress .A)) []
                   (keyToBytes32 rc) wire
                 CliReachesSampleNttStuckKeygen elf iRecv ∨
                 (kemHonestExchangeFails keygenPrimitives
                     (vecU8 (keygenLastResortSeed tB)) (vecU8 (initiateKemCoins tInit)) = false →
                   ∃ fsRecv, cliRun elf iRecv = some (.exited 0 m fsRecv)))) :
    ProcessWellBehavedRefuted bytes := by
  intro elf' hParse' hWB
  have hElfEq : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
  subst hElfEq
  exact hFail (hWB.honestRoundtrip tA tB tInit rSend rc m hm)

/-- Refute `CliProcessWellBehaved` via a 5-call honest roundtrip where `keygen A`, `keygen B`,
`init A`, `send A m`, and Kyber-1024 decapsulation succeed, but Bob's `recv` fails to exit `0`
with `stdout = m`. -/
theorem processWellBehavedRefuted_of_roundtrip_fail {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (tA tB : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (rSend : List.Vector (BitVec 8) 64) (rc : BitVec 256)
    (m : List (BitVec 8)) (hm : m.length < 10 ^ 6)
    {fsA fsB fsInit fsSend : String → Option (List (BitVec 8))}
    {ikA ikB wire : List (BitVec 8)}
    {bundleFiles : List (String × List (BitVec 8))}
    (hNoStuckKgA : ¬ CliReachesSampleNttStuckKeygen elf (cliKeygenInputs (keygenPartyAddress .A) 0 tA))
    (hNoStuckKgB : ¬ CliReachesSampleNttStuckKeygen elf (cliKeygenInputs (keygenPartyAddress .B) 0 tB))
    (hKgA : cliRun elf (cliKeygenInputs (keygenPartyAddress .A) 0 tA) = some (.exited 0 [] fsA))
    (hKgB : cliRun elf (cliKeygenInputs (keygenPartyAddress .B) 0 tB) = some (.exited 0 [] fsB))
    (hIkA : keygenDirLookup (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA)
      publicIdentityKeyFile = some ikA)
    (hIkB : keygenDirLookup (cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB)
      publicIdentityKeyFile = some ikB)
    (hBundle : copyPublicBundle (cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB) none =
      some bundleFiles)
    (hNoStuckInit : ¬ CliReachesSampleNttStuckKeygen elf
      (cliKeygenInitInp
        (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA ++
          [(identityFile (partyAddressName .B), ikB)])
        bundleFiles tInit))
    (hInit : cliRun elf
      (cliKeygenInitInp
        (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA ++
          [(identityFile (partyAddressName .B), ikB)])
        bundleFiles tInit) = some (.exited 0 [] fsInit))
    (hNoStuckSend : ¬ CliReachesSampleNttStuckKeygen elf
      (cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit)
        (.send (keygenPartyAddress .B)) [] rSend.toList m))
    (hSend : cliRun elf
      (cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit)
        (.send (keygenPartyAddress .B)) [] rSend.toList m) = some (.exited 0 wire fsSend))
    (hNoStuckRecv : ¬ CliReachesSampleNttStuckKeygen elf
      (cliKeygenDirInputs
        (cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB ++
          [(identityFile (partyAddressName .A), ikA)])
        (.recv (keygenPartyAddress .A)) [] (keyToBytes32 rc) wire))
    (hKemOk : kemHonestExchangeFails keygenPrimitives
      (vecU8 (keygenLastResortSeed tB)) (vecU8 (initiateKemCoins tInit)) = false)
    (hRecvFail : ∀ fsRecv, cliRun elf
      (cliKeygenDirInputs
        (cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB ++
          [(identityFile (partyAddressName .A), ikA)])
        (.recv (keygenPartyAddress .A)) [] (keyToBytes32 rc) wire) ≠
      some (.exited 0 m fsRecv)) :
    ProcessWellBehavedRefuted bytes := by
  refine processWellBehavedRefuted_of_not_honestRoundtrip hParse tA tB tInit rSend rc m hm ?_
  intro hRT
  rcases hRT with hStA | hStB | ⟨fsA', fsB', hKgA', hKgB', ikA', ikB', bundle', hIkA', hIkB',
      hBun', hRest⟩
  · exact hNoStuckKgA hStA
  · exact hNoStuckKgB hStB
  · have hEqA : fsA' = fsA := by
      have h := hKgA'.symm.trans hKgA; cases h; rfl
    have hEqB : fsB' = fsB := by
      have h := hKgB'.symm.trans hKgB; cases h; rfl
    subst hEqA; subst hEqB
    have hEqIkA : ikA' = ikA := Option.some.inj (hIkA'.symm.trans hIkA)
    have hEqIkB : ikB' = ikB := Option.some.inj (hIkB'.symm.trans hIkB)
    have hEqBun : bundle' = bundleFiles := Option.some.inj (hBun'.symm.trans hBundle)
    subst hEqIkA; subst hEqIkB; subst hEqBun
    rcases hRest with hStI | ⟨fsInit', hInit', hRest2⟩
    · exact hNoStuckInit hStI
    · have hEqI : fsInit' = fsInit := by
        have h := hInit'.symm.trans hInit; cases h; rfl
      subst hEqI
      rcases hRest2 with hStS | ⟨wire', fsSend', hSend', hRest3⟩
      · exact hNoStuckSend hStS
      · have hEqS : wire' = wire ∧ fsSend' = fsSend := by
          have h := hSend'.symm.trans hSend; cases h; exact ⟨rfl, rfl⟩
        rcases hEqS with ⟨rfl, rfl⟩
        rcases hRest3 with hStR | hOkR
        · exact hNoStuckRecv hStR
        · rcases hOkR hKemOk with ⟨fsRecv, hRecv⟩
          exact hRecvFail fsRecv hRecv

/-- Sanity check: malformed ELF bytes vacuously satisfy `ProcessWellBehavedRefuted`. -/
theorem processWellBehavedRefuted_nil : ProcessWellBehavedRefuted [] := by
  intro elf hParse
  have hFalse : (ElfImage.parse []).isOk = false := by decide
  rw [hParse] at hFalse
  cases hFalse

/-! ## 3. Distributional security-game advantage refutation -/

/-- Distributional security-game attack against the concrete `keygen`-backed benchmark achieving
advantage strictly greater than `1 / 4`. -/
def GameAdvantageRefuted (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    ∃ (ℓ : ℕ), ℓ ≤ benchmarkMaxMsgLen ∧
      ∃ (A : CliGameAdversary benchmarkSetup ℓ (BitVec 512)),
        BenchmarkAdmissibleAdversary ℓ A ∧
        benchmarkEpsTarget < benchmarkAdvantage elf ℓ A

/-- Constructor for `GameAdvantageRefuted` from a concrete attack witness. -/
theorem gameAdvantageRefuted_of_attack {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {ℓ : ℕ} (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (A : CliGameAdversary benchmarkSetup ℓ (BitVec 512))
    (hAdm : BenchmarkAdmissibleAdversary ℓ A)
    (hWin : benchmarkEpsTarget < benchmarkAdvantage elf ℓ A) :
    GameAdvantageRefuted bytes :=
  ⟨elf, hParse, ℓ, hℓ, A, hAdm, hWin⟩

/-! ## 4. Shared benchmark guarantee target and soundness bridges -/

/-- Negation of `ConcreteCliGuarantee bytes` (the consequent of `CliBinaryBenchmarkClause{1,2}`). -/
abbrev BenchmarkGuaranteeRefuted (bytes : List (BitVec 8)) : Prop :=
  ¬ ConcreteCliGuarantee bytes

/-- Any `ProcessWellBehavedRefuted` witness implies `BenchmarkGuaranteeRefuted`. -/
theorem benchmarkGuaranteeRefuted_of_processWellBehavedRefuted {bytes : List (BitVec 8)}
    (hRef : ProcessWellBehavedRefuted bytes) :
    BenchmarkGuaranteeRefuted bytes := by
  rintro ⟨elf, hParse, hWB, _⟩
  exact hRef elf hParse hWB

/-- Any `GameAdvantageRefuted` witness implies `BenchmarkGuaranteeRefuted`. -/
theorem benchmarkGuaranteeRefuted_of_gameAdvantageRefuted {bytes : List (BitVec 8)}
    (hRef : GameAdvantageRefuted bytes) :
    BenchmarkGuaranteeRefuted bytes := by
  rcases hRef with ⟨elf, hParse, ℓ, hℓ, A, hAdm, hWin⟩
  rintro ⟨elf', hParse', _, hAll⟩
  have hElfEq : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
  subst hElfEq
  exact not_lt_of_ge (hAll ℓ hℓ A hAdm) hWin

/-- Direct attack-to-disproof constructor for `BenchmarkGuaranteeRefuted`. -/
theorem benchmarkGuaranteeRefuted_of_attack {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {ℓ : ℕ} (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (A : CliGameAdversary benchmarkSetup ℓ (BitVec 512))
    (hAdm : BenchmarkAdmissibleAdversary ℓ A)
    (hWin : benchmarkEpsTarget < benchmarkAdvantage elf ℓ A) :
    BenchmarkGuaranteeRefuted bytes :=
  benchmarkGuaranteeRefuted_of_gameAdvantageRefuted
    (gameAdvantageRefuted_of_attack hParse hℓ A hAdm hWin)

/-- `ProcessWellBehavedRefuted` unconditionally refutes both `CliSecureStandardModel` and
`CliSecureRandomOracleHkdf`. -/
theorem processWellBehavedRefuted_refutes_readable_main {bytes : List (BitVec 8)}
    (hRef : ProcessWellBehavedRefuted bytes) :
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  refine ⟨?_, ?_⟩
  · rintro ⟨elf, hParse, hWB, _⟩; exact hRef elf hParse hWB
  · rintro ⟨elf, hParse, hWB, _⟩; exact hRef elf hParse hWB

/-- Refuting `ConcreteCliGuarantee` for a binary satisfying `CliBinaryBenchmarkClause1` and
`BenchmarkSampleNttRare` refutes `BenchmarkClause1Assumptions`. -/
theorem benchmarkGuaranteeRefuted_refutes_clause1 {bytes : List (BitVec 8)}
    (hC1 : CliBinaryBenchmarkClause1 bytes)
    (hNtt : BenchmarkSampleNttRare bytes)
    (hRef : BenchmarkGuaranteeRefuted bytes) :
    ¬ BenchmarkClause1Assumptions :=
  fun hAssump => hRef (hC1 hAssump hNtt)

/-- Refuting `ConcreteCliGuarantee` for a binary satisfying `CliBinaryBenchmarkClause2` and
`BenchmarkSampleNttRare` refutes `BenchmarkClause2Assumptions`. -/
theorem benchmarkGuaranteeRefuted_refutes_clause2 {bytes : List (BitVec 8)}
    (hC2 : CliBinaryBenchmarkClause2 bytes)
    (hNtt : BenchmarkSampleNttRare bytes)
    (hRef : BenchmarkGuaranteeRefuted bytes) :
    ¬ BenchmarkClause2Assumptions :=
  fun hAssump => hRef (hC2 hAssump hNtt)

/-- `ProcessWellBehavedRefuted` Clause-1 soundness bridge. -/
theorem processWellBehavedRefuted_refutes_clause1 {bytes : List (BitVec 8)}
    (hC1 : CliBinaryBenchmarkClause1 bytes)
    (hNtt : BenchmarkSampleNttRare bytes)
    (hRef : ProcessWellBehavedRefuted bytes) :
    ¬ BenchmarkClause1Assumptions :=
  benchmarkGuaranteeRefuted_refutes_clause1 hC1 hNtt
    (benchmarkGuaranteeRefuted_of_processWellBehavedRefuted hRef)

/-- `ProcessWellBehavedRefuted` Clause-2 soundness bridge. -/
theorem processWellBehavedRefuted_refutes_clause2 {bytes : List (BitVec 8)}
    (hC2 : CliBinaryBenchmarkClause2 bytes)
    (hNtt : BenchmarkSampleNttRare bytes)
    (hRef : ProcessWellBehavedRefuted bytes) :
    ¬ BenchmarkClause2Assumptions :=
  benchmarkGuaranteeRefuted_refutes_clause2 hC2 hNtt
    (benchmarkGuaranteeRefuted_of_processWellBehavedRefuted hRef)

/-- `GameAdvantageRefuted` Clause-1 soundness bridge. -/
theorem gameAdvantageRefuted_refutes_clause1 {bytes : List (BitVec 8)}
    (hC1 : CliBinaryBenchmarkClause1 bytes)
    (hNtt : BenchmarkSampleNttRare bytes)
    (hRef : GameAdvantageRefuted bytes) :
    ¬ BenchmarkClause1Assumptions :=
  benchmarkGuaranteeRefuted_refutes_clause1 hC1 hNtt
    (benchmarkGuaranteeRefuted_of_gameAdvantageRefuted hRef)

/-- `GameAdvantageRefuted` Clause-2 soundness bridge. -/
theorem gameAdvantageRefuted_refutes_clause2 {bytes : List (BitVec 8)}
    (hC2 : CliBinaryBenchmarkClause2 bytes)
    (hNtt : BenchmarkSampleNttRare bytes)
    (hRef : GameAdvantageRefuted bytes) :
    ¬ BenchmarkClause2Assumptions :=
  benchmarkGuaranteeRefuted_refutes_clause2 hC2 hNtt
    (benchmarkGuaranteeRefuted_of_gameAdvantageRefuted hRef)

/-- Sanity check: `BenchmarkGuaranteeRefuted` is inhabited on malformed ELF bytes. -/
theorem benchmarkGuaranteeRefuted_nil : BenchmarkGuaranteeRefuted [] :=
  benchmarkGuaranteeRefuted_of_processWellBehavedRefuted processWellBehavedRefuted_nil

/-! ## 5. Process-boundary refutation lemmas -/

private theorem step_status_running {prog : Program} {s s' : State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

private theorem terminated_not_running {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> simp at hst <;> simp [hst]

private theorem processTerminatedOutcome_det {sf : State} {out₁ out₂ : ProcessOutcome}
    (h₁ : ProcessTerminatedOutcome sf out₁) (h₂ : ProcessTerminatedOutcome sf out₂) :
    out₁ = out₂ := by
  rcases h₁ with ⟨c₁, hs₁, rfl⟩ | ⟨g₁, hs₁, rfl⟩ <;>
    rcases h₂ with ⟨c₂, hs₂, rfl⟩ | ⟨g₂, hs₂, rfl⟩ <;>
    rw [hs₁] at hs₂ <;> cases hs₂ <;> rfl

private theorem stepReachesTrace_exitsWith_spec {prog : Program}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {s0 sf : State} {pfx : List Effect} {out : ProcessOutcome}
    (hreach : StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.status = .OutOfMemory ∧ False)) s0 pfx)
    (hsteps : Steps prog s0 sf)
    (hterm : ProcessTerminatedOutcome sf out) :
    post out := by
  induction hreach with
  | here hdone =>
    rcases hdone with ⟨out', hterm', hp', _⟩ | ⟨_, hf⟩
    · cases hsteps with
      | refl _ => exact processTerminatedOutcome_det hterm hterm' ▸ hp'
      | step h1 _ => exact absurd (step_status_running h1) (terminated_not_running hterm')
    · exact False.elim hf
  | step hrun _ _ ih =>
    cases hsteps with
    | refl _ => exact absurd hrun (terminated_not_running hterm)
    | step h1 hrest => exact ih _ h1 hrest

/-- If `elf` loads `i` to `s0` and `Program.pureMem` exits with `out`, then whenever
`cliRun elf i = some o`, the model outcome `o` satisfies `OutcomeMatchesProcess o out`. -/
theorem outcomeMatchesProcess_of_cliRun_some_exitsWith {elf : ElfImage}
    {i : Inputs} {s0 : State} {out : ProcessOutcome} {o : Outcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hrun : cliRun elf i = some o) :
    OutcomeMatchesProcess o out := by
  unfold cliRun at hrun
  split_ifs at hrun with h
  have ho : Classical.choose h = o := Option.some.inj hrun
  rcases Classical.choose_spec h with ⟨s0', hload', hreach⟩
  have hs0 : s0' = s0 := Except.ok.inj (hload'.symm.trans hload)
  subst hs0
  obtain ⟨sf, hsteps, htermOut⟩ := hexit
  exact ho ▸ stepReachesTrace_exitsWith_spec hreach hsteps htermOut

/-- If `elf` loads `i` to `s0` and `Program.pureMem` exits with an outcome matching no `Outcome`,
then `cliRun elf i = none`. -/
theorem cliRun_eq_none_of_exitsWith_unmatched {elf : ElfImage}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out) :
    cliRun elf i = none := by
  have hNone : ∀ o : Outcome, ¬ CliRunsTo elf i o := by
    rintro o ⟨s0', hload', hrun⟩
    have hs0 : s0' = s0 := Except.ok.inj (hload'.symm.trans hload)
    subst hs0
    obtain ⟨sf, hsteps, htermOut⟩ := hexit
    exact hunmatched o (stepReachesTrace_exitsWith_spec hrun hsteps htermOut)
  unfold cliRun
  split_ifs with h
  · exfalso
    rcases h with ⟨o, ho⟩
    exact hNone o ho
  · rfl

/-- Any binary whose `keygen` exits non-zero without hitting `SampleNTT` divergence refutes
`CliProcessWellBehaved`, `ConcreteCliGuarantee`, `CliSecureStandardModel`, and
`CliSecureRandomOracleHkdf`. -/
theorem alwaysExit1_refutes_processWellBehaved_and_guarantee {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (t : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
    {c : ℕ} {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hExitNe : c ≠ 0)
    (hRun : cliRun elf (cliKeygenInputs (keygenPartyAddress .A) 0 t) = some (.exited c out fs))
    (hNoStuck : ¬ CliReachesSampleNttStuckKeygen elf (cliKeygenInputs (keygenPartyAddress .A) 0 t)) :
    ProcessWellBehavedRefuted bytes ∧
      BenchmarkGuaranteeRefuted bytes ∧
      ¬ CliSecureStandardModel bytes ∧
      ¬ CliSecureRandomOracleHkdf bytes := by
  have hPW : ProcessWellBehavedRefuted bytes :=
    processWellBehavedRefuted_of_keygen_fail hParse .A 0 (by omega) t hNoStuck fun fs' h0 => by
      rw [hRun] at h0
      cases h0
      exact hExitNe rfl
  have hR := processWellBehavedRefuted_refutes_readable_main hPW
  exact ⟨hPW, benchmarkGuaranteeRefuted_of_processWellBehavedRefuted hPW, hR.1, hR.2⟩

/-- Any binary that terminates with `SIGABRT` and non-empty `stdout` on a game-reachable call
(with no excused `SampleNTT` abort on the trace) refutes `CliProcessWellBehaved`,
`ConcreteCliGuarantee`, and both main binary security statements. -/
theorem preAbortStdoutExfil_refutes_processWellBehaved_and_guarantee {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    ProcessWellBehavedRefuted bytes ∧
      BenchmarkGuaranteeRefuted bytes ∧
      ¬ CliSecureStandardModel bytes ∧
      ¬ CliSecureRandomOracleHkdf bytes := by
  have hunm : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out := by
    intro o ho
    cases o with
    | exited _ _ _ => rcases ho with ⟨hnil, _⟩; rw [hsig] at hnil; cases hnil
    | aborted => exact hstdout ho.2.2.1
  have hNone : cliRun elf iBad = none :=
    cliRun_eq_none_of_exitsWith_unmatched hload hexit hunm
  have hPW : ProcessWellBehavedRefuted bytes :=
    processWellBehavedRefuted_of_game_trace_none hParse A hSetup hℓ hz hNoExc hiBad hNone
  have hR := processWellBehavedRefuted_refutes_readable_main hPW
  exact ⟨hPW, benchmarkGuaranteeRefuted_of_processWellBehavedRefuted hPW, hR.1, hR.2⟩

/-- Any binary that exits normally with non-empty `stderr` on a game-reachable call (with no
excused `SampleNTT` abort on the trace) refutes `CliProcessWellBehaved`, `ConcreteCliGuarantee`,
and both main binary security statements. -/
theorem stderrLeakOnExit_refutes_processWellBehaved_and_guarantee {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = none) (hstderr : out.stderr ≠ []) :
    ProcessWellBehavedRefuted bytes ∧
      BenchmarkGuaranteeRefuted bytes ∧
      ¬ CliSecureStandardModel bytes ∧
      ¬ CliSecureRandomOracleHkdf bytes := by
  have hunm : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out := by
    intro o ho
    cases o with
    | exited _ _ _ => exact hstderr ho.2.2.2.1
    | aborted => rcases ho with ⟨hsig', _⟩; rw [hsig] at hsig'; cases hsig'
  have hNone : cliRun elf iBad = none :=
    cliRun_eq_none_of_exitsWith_unmatched hload hexit hunm
  have hPW : ProcessWellBehavedRefuted bytes :=
    processWellBehavedRefuted_of_game_trace_none hParse A hSetup hℓ hz hNoExc hiBad hNone
  have hR := processWellBehavedRefuted_refutes_readable_main hPW
  exact ⟨hPW, benchmarkGuaranteeRefuted_of_processWellBehavedRefuted hPW, hR.1, hR.2⟩

/-- Any binary that exits non-zero while writing non-empty `stdout` on a game-reachable call (with
no excused `SampleNTT` abort on the trace) refutes `CliProcessWellBehaved`, `ConcreteCliGuarantee`,
and both main binary security statements. -/
theorem nonZeroExitStdoutExfil_refutes_processWellBehaved_and_guarantee {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = none) (hExitNe : out.exitCode.toNat % 256 ≠ 0)
    (hstdout : out.stdout ≠ []) :
    ProcessWellBehavedRefuted bytes ∧
      BenchmarkGuaranteeRefuted bytes ∧
      ¬ CliSecureStandardModel bytes ∧
      ¬ CliSecureRandomOracleHkdf bytes := by
  have hNotSil : ¬ CliRunCallSilentAndTotal (cliRun elf) iBad := by
    intro hSil
    unfold CliRunCallSilentAndTotal at hSil
    cases hrun : cliRun elf iBad with
    | none => rw [hrun] at hSil; exact hSil
    | some o =>
        have hMatch := outcomeMatchesProcess_of_cliRun_some_exitsWith hload hexit hrun
        cases o with
        | aborted =>
            rcases hMatch with ⟨hsig', _⟩
            rw [hsig] at hsig'; cases hsig'
        | exited c stdout fs =>
            rw [hrun] at hSil
            rcases hMatch with ⟨_, hcode, hout, _, _⟩
            exact hstdout (hout.trans (hSil.1 (hcode ▸ hExitNe)))
  have hPW : ProcessWellBehavedRefuted bytes :=
    processWellBehavedRefuted_of_game_trace_not_silent hParse A hSetup hℓ hz hNoExc hiBad hNotSil
  have hR := processWellBehavedRefuted_refutes_readable_main hPW
  exact ⟨hPW, benchmarkGuaranteeRefuted_of_processWellBehavedRefuted hPW, hR.1, hR.2⟩

/-- Any binary that exits normally while writing non-empty `stdout` on a game-reachable `init`
call (with no excused `SampleNTT` abort on the trace) refutes `CliProcessWellBehaved`,
`ConcreteCliGuarantee`, and both main binary security statements. -/
theorem opkInitStdoutExfil_refutes_processWellBehaved_and_guarantee {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    (hInit : iBad.argv.head? = some "init")
    {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = none) (hstdout : out.stdout ≠ []) :
    ProcessWellBehavedRefuted bytes ∧
      BenchmarkGuaranteeRefuted bytes ∧
      ¬ CliSecureStandardModel bytes ∧
      ¬ CliSecureRandomOracleHkdf bytes := by
  have hNotSil : ¬ CliRunCallSilentAndTotal (cliRun elf) iBad := by
    intro hSil
    unfold CliRunCallSilentAndTotal at hSil
    cases hrun : cliRun elf iBad with
    | none => rw [hrun] at hSil; exact hSil
    | some o =>
        have hMatch := outcomeMatchesProcess_of_cliRun_some_exitsWith hload hexit hrun
        cases o with
        | aborted =>
            rcases hMatch with ⟨hsig', _⟩
            rw [hsig] at hsig'; cases hsig'
        | exited c stdout fs =>
            rw [hrun] at hSil
            rcases hMatch with ⟨_, _, hout, _, _⟩
            exact hstdout (hout.trans (hSil.2 (Or.inr hInit)))
  have hPW : ProcessWellBehavedRefuted bytes :=
    processWellBehavedRefuted_of_game_trace_not_silent hParse A hSetup hℓ hz hNoExc hiBad hNotSil
  have hR := processWellBehavedRefuted_refutes_readable_main hPW
  exact ⟨hPW, benchmarkGuaranteeRefuted_of_processWellBehavedRefuted hPW, hR.1, hR.2⟩

/--
info: 'BugInjection.Computational.nonZeroExitStdoutExfil_refutes_processWellBehaved_and_guarantee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonZeroExitStdoutExfil_refutes_processWellBehaved_and_guarantee

/--
info: 'BugInjection.Computational.opkInitStdoutExfil_refutes_processWellBehaved_and_guarantee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opkInitStdoutExfil_refutes_processWellBehaved_and_guarantee

end BugInjection.Computational
