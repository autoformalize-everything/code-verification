/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import Symbolic.Proofs.LegacyFromInit.Binary
public import BugInjection.Mutants.Synthetic.Bug17.Witness
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
public import BugInjection.Proofs.Spec.RealPrims.AbortStdoutExfilBridge
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemMat0A
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemMat0B
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemRow0

/-!
# Direct-ELF 2-Call Real-Primitive Disproof Bridge for `PreAbortStdoutExfilCli`

Discharges `¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes` for the
`synthetic-pre-abort-stdout-exfil` mutant ELF with zero `RealHooksAgreeOnInput` guards via
`RealPrims.AbortStdoutExfilBridge.not_signalSessionSecureReal_pa_of_unmatched`, from:
1. Call 0 (`paInp0`): `init` exiting `0` with output directory `paOut0 files0`;
2. Call 1 (`paInp1 files0`): `send` on `"secret-msg-before-abort"` terminating via `SIGABRT`
   (`signal = some 6`) with non-empty `stdout` (1,905 B on the mutant ELF) and
   `¬ CliReachesSampleNttStuckElf elf addrs (paInp1 files0)`.

Also exports `mlkem768FromSeedTerminates_mlkemSeed0`, reusing the already-certified Keccak/matrix
theorems `mlkem_mat0_01_ok`, `mlkem_mat0_2_ok`, and `mlkem_row0_ok` with zero new Keccak
reduction.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticPreAbortStdoutExfil.ImplTrace

public section

set_option autoImplicit false
set_option maxRecDepth 200000

open Arm64.Process (ElfImage ProcessExitsWith ProcessOutcome)
open CryptoGames.MLKEM (
  Mlkem768FromSeedTerminates Poly Shake128MatrixTerminates Shake128SeedTerminates
)
open CryptoGames.SHA3 (sha3_512List)
open CryptoVerification.SignalSession (
  CliElfAddrs CliReachesSampleNttStuckElf Inputs Outcome OutcomeMatchesProcess
  cliProcessInputs cliProgElf cliRunElf coinsFile partyDirs resolveCliElfAddrs
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (CliCall bobUuid)
open DY.Libsignal.Composed.Security (SignalSessionSecureLegacy)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  ValidCall0Files scrubList ssC1Coins ssInp0 ssOut0
)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (
  sendCallOf sendInpOf validRealCall0Files_of_validCall0Files
)
open Symbolic.BugInjection.Proofs.RealPrims.AbortStdoutExfilBridge (
  not_signalSessionSecureReal_pa_of_unmatched
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast forceListBV8_eq sha3_512Fast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  checkMatrixRowFast checkSampleNttEntry forceMatrix_eq forcePolyVec_eq
  sampleNttFast sampleNttFast_snd_terminates
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemDefs (
  checkMlkemRowGivenMat mlkem768KeyPairGivenMat
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (
  compMlkemMat0Lit compMlkemRho0Lit mlkemDk0 mlkemSeed0 mlkemSeed0_length
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemMat0A (mlkem_mat0_01_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemMat0B (mlkem_mat0_2_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemRow0 (mlkem_row0_ok)

/-! ## 1. Witness Call Inputs and Outputs -/

/-- 23-byte plaintext stdin `"secret-msg-before-abort"` of Call 1. -/
@[expose] def paPtExfil : HwBytes :=
  [0x73#8, 0x65#8, 0x63#8, 0x72#8, 0x65#8, 0x74#8, 0x2d#8,
   0x6d#8, 0x73#8, 0x67#8, 0x2d#8,
   0x62#8, 0x65#8, 0x66#8, 0x6f#8, 0x72#8, 0x65#8, 0x2d#8,
   0x61#8, 0x62#8, 0x6f#8, 0x72#8, 0x74#8]

/-- Call 0 (`init` on Bob's honest bundle). -/
@[expose] def paInp0 : Inputs :=
  ssInp0 Symbolic.BugInjection.Synthetic.Witnesses.PreAbortStdoutExfilCli.setup

/-- Expected Call 0 outcome (`exited 0 [] (filesOf files0)`). -/
@[expose] def paOut0 (files0 : List (String × HwBytes)) : Outcome :=
  ssOut0 files0

/-- Call 1 structured `CliCall` (`send` `"secret-msg-before-abort"` with coins `ssC1Coins`). -/
@[expose] def paCall1 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := paPtExfil
  coins := ssC1Coins

/-- Concrete Call 1 process `Inputs` after Call 0 exits `0` with `files0`. -/
@[expose] def paInp1 (files0 : List (String × HwBytes)) : Inputs :=
  { argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
    dirs := partyDirs
    files := scrubList files0 ++ [(coinsFile, ssC1Coins)]
    stdin := paPtExfil }

private theorem paPtExfil_eq_bridge :
    paPtExfil = RealPrims.AbortStdoutExfilBridge.paPtExfil := by
  decide +kernel

private theorem ssC1Coins_eq_paCoins1 :
    ssC1Coins = RealPrims.AbortStdoutExfilBridge.paCoins1 := by
  decide +kernel

private theorem paInp1_eq_sendInpOf (files0 : List (String × HwBytes)) :
    paInp1 files0 =
      sendInpOf RealPrims.AbortStdoutExfilBridge.paPtExfil
        RealPrims.AbortStdoutExfilBridge.paCoins1 files0 := by
  simp [paInp1, sendInpOf, sendCallOf, CliCall.extra, paPtExfil_eq_bridge, ssC1Coins_eq_paCoins1]

/-! ## 2. Zero-Keccak Proof of `Mlkem768FromSeedTerminates ⟨mlkemSeed0, mlkemSeed0_length⟩` -/

private theorem checkSampleNttEntry_terminates {seed34 : List (BitVec 8)} {exp : Poly}
    (h : checkSampleNttEntry seed34 exp = true) :
    Shake128SeedTerminates seed34 := by
  unfold checkSampleNttEntry at h
  rcases hsn : sampleNttFast seed34 with ⟨p, ok⟩
  rw [hsn] at h
  cases ok with
  | false => cases h
  | true => exact sampleNttFast_snd_terminates (by rw [hsn])

private theorem checkMatrixRowFast_terminates {k r : Nat} {rho : List (BitVec 8)}
    {transpose : Bool} {rowExp : Array Poly}
    (h : checkMatrixRowFast k r rho transpose rowExp = true)
    (c : Nat) (hc : c < k) :
    Shake128SeedTerminates (rho.take 32 ++
      [BitVec.ofNat 8 (if transpose then c else r),
       BitVec.ofNat 8 (if transpose then r else c)]) := by
  unfold checkMatrixRowFast at h
  rw [forceListBV8_eq] at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨_, hall⟩
  have hent := List.all_eq_true.mp hall c (List.mem_range.mpr hc)
  cases transpose <;> exact checkSampleNttEntry_terminates hent

private theorem mlkem768FromSeedTerminates_of_rows (seed : List.Vector (BitVec 8) 64)
    {aMat : Array (Array Poly)} {rhoLit dkExp : List (BitVec 8)}
    (hm01 : (checkMatrixRowFast 3 0 rhoLit true (arrayGetDFast aMat 0 (Array.mk [])) &&
             checkMatrixRowFast 3 1 rhoLit true (arrayGetDFast aMat 1 (Array.mk []))) = true)
    (hm2 : checkMatrixRowFast 3 2 rhoLit true (arrayGetDFast aMat 2 (Array.mk [])) = true)
    (hrow : checkMlkemRowGivenMat aMat rhoLit seed.toList dkExp = true) :
    Mlkem768FromSeedTerminates seed := by
  have hrho : (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32 = rhoLit := by
    unfold checkMlkemRowGivenMat mlkem768KeyPairGivenMat at hrow
    simp only [forceListBV8_eq, forceMatrix_eq, forcePolyVec_eq, id_eq, Bool.and_eq_true] at hrow
    rw [← sha3_512Fast_eq]
    exact beq_iff_eq.mp hrow.1.1.1.1.1.1.2
  unfold Mlkem768FromSeedTerminates
  change Shake128MatrixTerminates ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) 3
  rw [hrho]
  rcases (Bool.and_eq_true _ _).mp hm01 with ⟨hm0, hm1⟩
  intro i j hi hj
  rcases j with _ | _ | _ | j
  · exact checkMatrixRowFast_terminates hm0 i hi
  · exact checkMatrixRowFast_terminates hm1 i hi
  · exact checkMatrixRowFast_terminates hm2 i hi
  · omega

/-- Certifies `Mlkem768FromSeedTerminates ⟨mlkemSeed0, mlkemSeed0_length⟩` directly from the
already-compiled certificates `mlkem_mat0_01_ok`, `mlkem_mat0_2_ok`, and `mlkem_row0_ok` with zero
new Keccak kernel computation. -/
theorem mlkem768FromSeedTerminates_mlkemSeed0 :
    Mlkem768FromSeedTerminates ⟨mlkemSeed0, mlkemSeed0_length⟩ :=
  mlkem768FromSeedTerminates_of_rows ⟨mlkemSeed0, mlkemSeed0_length⟩
    (aMat := compMlkemMat0Lit) (rhoLit := compMlkemRho0Lit) (dkExp := mlkemDk0)
    mlkem_mat0_01_ok mlkem_mat0_2_ok mlkem_row0_ok

/-! ## 3. Direct-ELF 2-Call Refutation of `SignalSessionSecureLegacy` -/

/-- Direct-ELF 2-call refutation of `SignalSessionSecureLegacy` via `CliElfProgressLegacy` on
`PreAbortStdoutExfilCli`: Call 0 (`init`) exits `0` with valid session files `files0`, and Call 1
(`send`) terminates with `SIGABRT` (`out.signal = some 6`) and non-empty `stdout` while avoiding
all stuck `SampleNTT` seeds (`¬ CliReachesSampleNttStuckElf`). -/
theorem not_signalSessionSecureReal_of_two_calls_elf
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    (hparse : ElfImage.parse bytes = .ok elf)
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    (files0 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : cliRunElf elf addrs paInp0 = some (paOut0 files0))
    {s0 : Arm64.State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs (paInp1 files0)) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs (paInp1 files0)) :
    ¬ SignalSessionSecureLegacy bytes := by
  have hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out := by
    rintro (⟨code, stdout, dir⟩ | _) hmatch
    · exact absurd hmatch.1 (by simp [hsig])
    · exact hstdout hmatch.2.2.1
  rw [paInp1_eq_sendInpOf files0] at hload hNoStuck
  exact not_signalSessionSecureReal_pa_of_unmatched hparse hres files0
    (validRealCall0Files_of_validCall0Files hValid0)
    hRun0 hload hexit hunmatched hNoStuck

end

end Symbolic.BugInjection.Proofs.SyntheticPreAbortStdoutExfil.ImplTrace
