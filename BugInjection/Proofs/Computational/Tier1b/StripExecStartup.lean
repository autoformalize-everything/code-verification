/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid

/-!
# Stripped-Execute Aborting Whole-Process Adequacy (`Tier1b.StripExecStartup`)

Composes `MutantStartup.cli_mutant_start_execAt_abort` with `StripExecAvoid` (`stripExecElfImage`,
`stripExecElfImage_loadState`, `loadState_noWeirdExec`, `stripExec_runsTo_sound`) to turn an
aborting-`main` `ExecAt onExit` proof carved on `stripExecMem (inRange badLo badHi) s0.mem` into:
1. a real `ProcessExitsWith Program.pureMem s0 out` witness with `onExit out`, and
2. an unconditional execution-avoidance invariant `∀ u, Steps Program.pureMem s0 u →
   u.status = .Running → ∀ k < 4, inRange badLo badHi (u.pc + k) = false`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1b.StripExecStartup

open Arm64 (Perm Program State Steps USER_VA_LIMIT)
open Arm64.Process (
  ElfImage ProcessExitsWith ProcessInit ProcessOutcome STACK_BASE_MIN
)
open AtomSep (
  Entails ExecAt SepPersistent SepProp emp fullStateWorldAt memPool
  elf_loadState_adequacy_at sepConj_emp
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveAuxvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout)
open VerifiedLibraries.Mallocng (mkMallocngIfaceGib2_ctx_of_loaded mkMallocngIfaceGib2_init_heapCore)
open CryptoVerification.SignalSession (
  ArgvFitsInitialStack Inputs LoadablePath PrintableAsciiArg cliProcessInputs
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  brk_bounds_of_wellFormed cliInputs0 cliMuslAllocDepsGib2 cliMuslAllocDepsGib2_ctx
  cli_loadState_ok cli_loadState_sp_and_cap
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  CliMainStepAbortAt MutantCliStartupPlacement MutantStartupCliCtx MutantStartupCoreLoaded
  cli_mutant_start_execAt_abort mutantMkMallocngGib2OnExit
)
open BugInjection.Proofs.Computational.Tier1b.StripExecAvoid (
  inRange loadState_noWeirdExec stripExecElfImage stripExecElfImage_loadState
  stripExecMem stripExecState stripExec_runsTo_sound
)

/-- Unconditional (`0`-excuse) `.gib2` whole-process aborting adequacy with `[badLo, badHi)`
execute-avoidance on the real unpatched mutant ELF `elf`. -/
theorem cli_mutant_runsTo_stripExec_abort_gib2 {elf : ElfImage} {i : Inputs}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx badLo badHi : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp}
    [SepPersistent LoadedCtx]
    (hlo : badLo % Arm64.Obj.pageSize = 0)
    (hhi : badHi % Arm64.Obj.pageSize = 0)
    (hentry_out : inRange badLo badHi entryAddr = false)
    (hseg_rx : ∀ r ∈ elf.segments, r.perm.x = true → r.perm = Perm.rx)
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d) (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool (stripExecMem (inRange badLo badHi) s0.mem) (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmain : ∀ s0, elf.loadState (cliProcessInputs i) = .ok s0 →
      CliMainStepAbortAt .gib2 pl (LoadedCtx ∗ emp) s0.sp i onExit
        (mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum)
        phdrAddr entryAddr phnum tdataBytes) :
    ∃ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 ∧
      (∃ out, ProcessExitsWith Program.pureMem s0 out ∧ onExit out) ∧
      (∀ u, Steps Program.pureMem s0 u → u.status = .Running →
        ∀ k < 4, inRange badLo badHi (u.pc + BitVec.ofNat 64 k) = false) := by
  obtain ⟨s0, hload⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  have hwf' := (cli_loadState_sp_and_cap hbrk hascii hfit hload).1
  obtain ⟨hb_min, hb_lim⟩ := brk_bounds_of_wellFormed hwf' hentry hpl.entry_ge_mmap_min hbrk
  have hload' : (stripExecElfImage badLo badHi elf).loadState (cliProcessInputs i) =
      .ok (stripExecState (inRange badLo badHi) s0) :=
    stripExecElfImage_loadState hlo hhi (hentry ▸ hentry_out) hload
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  have hexec : fullStateWorldAt .gib2 (stripExecState (inRange badLo badHi) s0) ⊢
      ExecAt onExit (stripExecElfImage badLo badHi elf).entry := by
    rw [← sepConj_emp (fullStateWorldAt .gib2 (stripExecState (inRange badLo badHi) s0))]
    exact cli_mutant_start_execAt_abort .gib2 hpl htls hentry hphdr hphent hphnum
      hbrk hascii hfit hload' (hcarve s0 hload) hloaded_core hloaded_cli hwritable
      (mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum)
      (fun γ => by
        have hc := mkMallocngIfaceGib2_ctx_of_loaded hpl.mallocng muslDeps
          (execveAuxvPtr s0.sp (cliInputs0 i))
          (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
          (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
        rw [cliMuslAllocDepsGib2_ctx] at hc; exact hc)
      (by
        have hinit := mkMallocngIfaceGib2_init_heapCore hpl.mallocng muslDeps
          (execveAuxvPtr s0.sp (cliInputs0 i))
          (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
          (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8
          elf.brkStart (2 ^ 30) 130800 hb_min hb_lim
          (by decide : 2 ^ 30 ≤ AtomSep.VaGranularity.gib2.slotBytes)
        refine Entails.trans (AtomSep.sepConj_mono_left (cliShaHwStorageInv pl) hinit) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ (cliShaHwStorageInv pl)) (AtomSep.bupd_mono ?_)
        rw [AtomSep.sepExists_sepConj_left]
        exact Entails.rfl)
      (hmain s0 hload)
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤
      USER_VA_LIMIT
    decide
  have hruns' := elf_loadState_adequacy_at .gib2 (oom := fun _ => False) htop rfl hload' hexec
  have hnw := loadState_noWeirdExec hseg_rx hload
  have hsound := stripExec_runsTo_sound hnw hruns'
  exact ⟨s0, hload, hsound.1, fun u hu hru => (hsound.2 u hu hru).2⟩

end BugInjection.Proofs.Computational.Tier1b.StripExecStartup
