/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64.FastExec.Chunked

/-!
# Spec-Free `SampleNTT` PC-Avoidance & Seed-Guard Runners (`AbortNonEmptyStdoutCore`)

Pure `Arm64` + `ProofLib.Arm64.FastExec.Chunked` definitions and guarded/PC-avoiding chunk runners
split out of `AbortNonEmptyStdoutSound` so `PreAbortStdoutExfil/FastInputs.lean` and generated
`Call*/C*.lean` chunks import zero `LibsignalBinary.Specifications.*`, `Symbolic.*`,
`Computational.*`, `GeneratedLean.*`, or `BugInjection.Framework.*` modules.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore

public section

set_option autoImplicit false

open Arm64 (State)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState PartialReachableSafe checkPartialAbortedNonEmptyStdout
  fastRunChunkPartialAvoidPcs fastRunChunkPartialGuarded fastRunExactPartialAvoidPcs
  fastRunExactPartialGuarded
)

/-! ## 1. `SampleNTT` Entry-Point Addresses & Guard Predicate -/

/-- Image-free container holding the 5 `libcrux_ml_kem` `SampleNTT` entry-point virtual addresses
checked against `.symtab`-resolved `CliElfAddrs` in `AbortNonEmptyStdoutSound`. -/
structure SampleNttAddrs where
  kyberEncapsVa   : BitVec 64
  kyberDecapsVa   : BitVec 64
  mlkemFromSeedVa : BitVec 64
  mlkemEncaps1Va  : BitVec 64
  mlkemDecapsVa   : BitVec 64
  deriving DecidableEq, Repr

/-- All 5 `SampleNTT` entry-point VAs (for zero-overhead `DecCache`-based avoidance chunks). -/
@[expose] def SampleNttAddrs.allPcs (s : SampleNttAddrs) : List (BitVec 64) :=
  [s.kyberEncapsVa, s.kyberDecapsVa, s.mlkemFromSeedVa, s.mlkemEncaps1Va, s.mlkemDecapsVa]

/-- The 4 non-`from_seed` `SampleNTT` entry-point VAs. -/
@[expose] def SampleNttAddrs.other4Pcs (s : SampleNttAddrs) : List (BitVec 64) :=
  [s.kyberEncapsVa, s.kyberDecapsVa, s.mlkemEncaps1Va, s.mlkemDecapsVa]

/-- Per-step executable guard on `Arm64PartialFastState`: rejects the 4 non-`from_seed`
`SampleNTT` entry points and, whenever `pc = s.mlkemFromSeedVa`, requires the 64 bytes pointed
to by `x0` (static, stack, or relocatable `mmap`) to be concrete and equal to `allowedSeed`. -/
@[expose] def checkMlkemSeed (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (ps : Arm64PartialFastState) : Bool :=
  let pc := ps.fs.pc
  if pc == s.kyberEncapsVa || pc == s.kyberDecapsVa ||
     pc == s.mlkemEncaps1Va || pc == s.mlkemDecapsVa then
    false
  else if pc == s.mlkemFromSeedVa then
    match ps.readBytesConcrete? (ps.fs.readReg64 .x0) (ps.getGprTag .x0) 64 with
    | some bs => bs == allowedSeed
    | none => false
  else
    true

/-- Alias for `checkMlkemSeed` used with `fastRunChunkPartialGuarded` / `fastRunExactPartialGuarded`. -/
abbrev guardMlkemSeed (s : SampleNttAddrs) (allowedSeed : List (BitVec 8)) :
    Arm64PartialFastState → Bool :=
  checkMlkemSeed s allowedSeed

/-- Architectural safety invariant along every `.Running` state: none of the 4 other `SampleNTT`
entry points are visited, and any visit to `s.mlkemFromSeedVa` passes `allowedSeed` at `x0`. -/
@[expose] def SampleNttSafe (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (u : State) : Prop :=
  u.pc ≠ s.kyberEncapsVa ∧
  u.pc ≠ s.kyberDecapsVa ∧
  u.pc ≠ s.mlkemEncaps1Va ∧
  u.pc ≠ s.mlkemDecapsVa ∧
  (u.pc = s.mlkemFromSeedVa → u.mem.readBytes (u.readReg64 .x0) 64 = allowedSeed)

theorem sampleNttSafe_of_avoidAllPcs {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {u : State} (h : ∀ va ∈ s.allPcs, u.pc ≠ va) :
    SampleNttSafe s allowedSeed u := by
  have hKe : u.pc ≠ s.kyberEncapsVa := h _ (by simp [SampleNttAddrs.allPcs])
  have hKd : u.pc ≠ s.kyberDecapsVa := h _ (by simp [SampleNttAddrs.allPcs])
  have hMf : u.pc ≠ s.mlkemFromSeedVa := h _ (by simp [SampleNttAddrs.allPcs])
  have hMe : u.pc ≠ s.mlkemEncaps1Va := h _ (by simp [SampleNttAddrs.allPcs])
  have hMd : u.pc ≠ s.mlkemDecapsVa := h _ (by simp [SampleNttAddrs.allPcs])
  exact ⟨hKe, hKd, hMe, hMd, fun hEq => absurd hEq hMf⟩

theorem checkMlkemSeed_sound {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {u : State}
    (hag : ps.Agrees ρ u) (_hrun : u.status = .Running)
    (hchk : checkMlkemSeed s allowedSeed ps = true) :
    SampleNttSafe s allowedSeed u := by
  unfold checkMlkemSeed at hchk
  dsimp only at hchk
  split at hchk
  · cases hchk
  · rename_i hnot4
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot4
    obtain ⟨⟨⟨hneKe, hneKd⟩, hneMe⟩, hneMd⟩ := hnot4
    have hpc : u.pc = ps.fs.pc := hag.pc
    refine ⟨by rw [hpc]; exact hneKe, by rw [hpc]; exact hneKd,
      by rw [hpc]; exact hneMe, by rw [hpc]; exact hneMd, fun hmf => ?_⟩
    have hmf' : ps.fs.pc = s.mlkemFromSeedVa := hpc.symm.trans hmf
    simp only [hmf', beq_self_eq_true, ↓reduceIte] at hchk
    cases hread : ps.readBytesConcrete? (ps.fs.readReg64 .x0) (ps.getGprTag .x0) 64 with
    | none => rw [hread] at hchk; cases hchk
    | some bs =>
      rw [hread] at hchk
      have hbs : bs = allowedSeed := eq_of_beq hchk
      obtain ⟨_, hmem⟩ := ps.readBytesConcrete?_sound hag (hag.readReg64_agrees .x0) hread
      rw [hmem, hbs]

theorem guardMlkemSeed_sound {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {u : State}
    (hag : ps.Agrees ρ u) (hrun : u.status = .Running)
    (hchk : guardMlkemSeed s allowedSeed ps = true) :
    SampleNttSafe s allowedSeed u :=
  checkMlkemSeed_sound hag hrun hchk

/-! ## 2. Spec-Free Chunk Runners & `PartialReachableSafe` Constructors -/

/-- Run a `2 ^ k`-step frozen-`.text` chunk avoiding all 5 `SampleNTT` entry points via `DecCache`. -/
@[expose] def runPartialChunkAvoidSampleNtt (s : SampleNttAddrs) (k : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunChunkPartialAvoidPcs s.allPcs k ps

/-- Run an exact `n`-step frozen-`.text` chunk avoiding all 5 `SampleNTT` entry points via `DecCache`. -/
@[expose] def runPartialExactAvoidSampleNtt (s : SampleNttAddrs) (n : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunExactPartialAvoidPcs s.allPcs n ps

/-- Run a `2 ^ k`-step guarded chunk checking `guardMlkemSeed s allowedSeed` at every step. -/
@[expose] def runPartialChunkGuardMlkemSeed (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (k : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunChunkPartialGuarded (guardMlkemSeed s allowedSeed) k ps

/-- Run an exact `n`-step guarded chunk checking `guardMlkemSeed s allowedSeed` at every step. -/
@[expose] def runPartialExactGuardMlkemSeed (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (n : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunExactPartialGuarded (guardMlkemSeed s allowedSeed) n ps

/-- Final `2 ^ k`-step chunk checker verifying `SampleNTT` avoidance and `SIGABRT` with non-empty `stdout`. -/
@[expose] def checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt (s : SampleNttAddrs) (k : Nat)
    (ps : Arm64PartialFastState) : Bool :=
  match fastRunChunkPartialAvoidPcs s.allPcs k ps with
  | none => false
  | some psf => checkPartialAbortedNonEmptyStdout psf

/-- Final `n`-step chunk checker verifying `SampleNTT` avoidance and `SIGABRT` with non-empty `stdout`. -/
@[expose] def checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt (s : SampleNttAddrs) (n : Nat)
    (ps : Arm64PartialFastState) : Bool :=
  match fastRunExactPartialAvoidPcs s.allPcs n ps with
  | none => false
  | some psf => checkPartialAbortedNonEmptyStdout psf

theorem partialReachableSafe_of_avoidChunk {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {k : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : runPartialChunkAvoidSampleNtt s k ps0 = some ps1) :
    PartialReachableSafe (SampleNttSafe s allowedSeed) ps0 ps1 :=
  (PartialReachableSafe.of_fastRunChunkPartialAvoidPcs h).mono
    (fun _ => sampleNttSafe_of_avoidAllPcs)

theorem partialReachableSafe_of_avoidExact {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : runPartialExactAvoidSampleNtt s n ps0 = some ps1) :
    PartialReachableSafe (SampleNttSafe s allowedSeed) ps0 ps1 :=
  (PartialReachableSafe.of_fastRunExactPartialAvoidPcs h).mono
    (fun _ => sampleNttSafe_of_avoidAllPcs)

theorem partialReachableSafe_of_guardChunk {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {k : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : runPartialChunkGuardMlkemSeed s allowedSeed k ps0 = some ps1) :
    PartialReachableSafe (SampleNttSafe s allowedSeed) ps0 ps1 :=
  PartialReachableSafe.of_fastRunChunkPartialGuarded
    (fun _ _ _ hag hrun hchk => guardMlkemSeed_sound hag hrun hchk) h

theorem partialReachableSafe_of_guardExact {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : runPartialExactGuardMlkemSeed s allowedSeed n ps0 = some ps1) :
    PartialReachableSafe (SampleNttSafe s allowedSeed) ps0 ps1 :=
  PartialReachableSafe.of_fastRunExactPartialGuarded
    (fun _ _ _ hag hrun hchk => guardMlkemSeed_sound hag hrun hchk) h

end

end Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore
