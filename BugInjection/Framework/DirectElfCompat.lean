/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# Direct-ELF Compatibility Shims for `Symbolic.BugInjection`

Bug-injection compatibility wrappers outside every promoted headline's trusted base. Provides
`CliElfAddrs`, `resolveCliElfAddrs`, `cliProgElf`, `CliRunsToElf`, `cliRunElf`,
`MlKemSampleNttStuckAtElf`, and `CliReachesSampleNttStuckElf` inside
`CryptoVerification.SignalSession` so `Symbolic.BugInjection` direct-ELF disproofs bridge cleanly
to the `Program.pureMem` binary statements `CliRunsTo`, `cliRun`, and `CliReachesSampleNttStuck`.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession

/-- Untrusted compatibility container holding the 5 `libcrux_ml_kem` `SampleNTT` entry-point virtual
addresses for `Symbolic.BugInjection` direct-ELF disproofs. -/
structure CliElfAddrs where
  kyberEncapsVa   : BitVec 64 := 0#64
  kyberDecapsVa   : BitVec 64 := 0#64
  mlkemFromSeedVa : BitVec 64 := 0#64
  mlkemEncaps1Va  : BitVec 64 := 0#64
  mlkemDecapsVa   : BitVec 64 := 0#64
  deriving DecidableEq, Repr

/-- Extract the 5 `SampleNTT` `.symtab` virtual addresses from `elf.symbols` (defaulting missing or
ambiguous entries to `0#64`). -/
def cliElfAddrsOfElf (elf : Arm64.Process.ElfImage) : CliElfAddrs where
  kyberEncapsVa   := (Arm64.Obj.lookupUnique kyber1024EncapsSym elf.symbols).getD 0#64
  kyberDecapsVa   := (Arm64.Obj.lookupUnique kyber1024DecapsSym elf.symbols).getD 0#64
  mlkemFromSeedVa := (Arm64.Obj.lookupUnique mlkem768FromSeedSym elf.symbols).getD 0#64
  mlkemEncaps1Va  := (Arm64.Obj.lookupUnique mlkem768Encaps1Sym elf.symbols).getD 0#64
  mlkemDecapsVa   := (Arm64.Obj.lookupUnique mlkem768DecapsSym elf.symbols).getD 0#64

/-- Total `.symtab` address resolver returning `.ok (cliElfAddrsOfElf elf)` for any parsed `elf`. -/
def resolveCliElfAddrs (_bytes : List (BitVec 8)) (elf : Arm64.Process.ElfImage) :
    Except String CliElfAddrs :=
  .ok (cliElfAddrsOfElf elf)

abbrev cliProgElf (_addrs : CliElfAddrs) : Arm64.Program :=
  Arm64.Program.pureMem

abbrev CliRunsToElf (elf : Arm64.Process.ElfImage) (_addrs : CliElfAddrs) :
    Inputs → Outcome → Prop :=
  CliRunsTo elf

noncomputable abbrev cliRunElf (elf : Arm64.Process.ElfImage) (_addrs : CliElfAddrs) : CliRun :=
  cliRun elf

theorem readBytes_len_aux (m : Arm64.Memory) (base : BitVec 64) (n : Nat) :
    (m.readBytes base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _)

/-- Address-record counterpart of `MlKemSampleNttStuckAt`. -/
def MlKemSampleNttStuckAtElf (addrs : CliElfAddrs) (u : Arm64.State) : Prop :=
  (u.pc = addrs.kyberEncapsVa ∧
    ¬ CryptoGames.MLKEM.Kyber1024EncapsTerminates (u.mem.readBytes (u.readReg64 .x0) 1568)) ∨
  (u.pc = addrs.kyberDecapsVa ∧
    ¬ CryptoGames.MLKEM.Kyber1024DecapsTerminates (u.mem.readBytes (u.readReg64 .x0) 3168)) ∨
  (u.pc = addrs.mlkemFromSeedVa ∧
    ¬ CryptoGames.MLKEM.Mlkem768FromSeedTerminates
        ⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len_aux _ _ 64⟩) ∨
  (u.pc = addrs.mlkemEncaps1Va ∧
    ¬ CryptoGames.MLKEM.Mlkem768Encaps1Terminates
        (u.mem.readBytes (u.readReg64 .x0) (u.readReg64 .x1).toNat)) ∨
  (u.pc = addrs.mlkemDecapsVa ∧
    ¬ CryptoGames.MLKEM.Mlkem768DecapsTerminates
        ⟨u.mem.readBytes (u.readReg64 .x0) 2400, readBytes_len_aux _ _ 2400⟩)

/-- Address-record counterpart of `CliReachesSampleNttStuck`. -/
def CliReachesSampleNttStuckElf (elf : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (i : Inputs) : Prop :=
  ∃ s0 u, elf.loadState (cliProcessInputs i) = .ok s0 ∧
    Arm64.Steps Arm64.Program.pureMem s0 u ∧
    u.status = .Running ∧ MlKemSampleNttStuckAtElf addrs u

/-- Any `CliReachesSampleNttStuck elf i` implies `CliReachesSampleNttStuckElf elf addrs i` whenever
`resolveCliElfAddrs bytes elf = .ok addrs`. -/
theorem cliReachesSampleNttStuck_imp_elf
    {bytes : List (BitVec 8)} {elf : Arm64.Process.ElfImage} {addrs : CliElfAddrs} {i : Inputs}
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    (h : CliReachesSampleNttStuck elf i) :
    CliReachesSampleNttStuckElf elf addrs i := by
  have haddrs : addrs = cliElfAddrsOfElf elf := (Except.ok.inj hres).symm
  subst haddrs
  rcases h with ⟨s0, u, hload, hsteps, hrun, hstuck⟩
  refine ⟨s0, u, hload, hsteps, hrun, ?_⟩
  rcases hstuck with ⟨hlk, hnt⟩ | ⟨hlk, hnt⟩ | ⟨hlk, hnt⟩ | ⟨hlk, hnt⟩ | ⟨hlk, hnt⟩
  · exact Or.inl ⟨by simp [cliElfAddrsOfElf, hlk], hnt⟩
  · exact Or.inr (Or.inl ⟨by simp [cliElfAddrsOfElf, hlk], hnt⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨by simp [cliElfAddrsOfElf, hlk], ?_⟩))
    intro ht; apply hnt; convert ht
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [cliElfAddrsOfElf, hlk], hnt⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [cliElfAddrsOfElf, hlk], ?_⟩)))
    intro ht; apply hnt; convert ht

end CryptoVerification.SignalSession
