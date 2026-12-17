/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Logic.SyscallsCore
import ProofLib.Core.VaSlotsCore
import ProofLib.Core.ModelBasicSyscallsCore
import ProofLib.Core.ModelVmSyscallsCore
import ProofLib.Core.ModelVmProtectCore
import ProofLib.Core.ModelVmMadviseCore
import ProofLib.Core.ModelOracleSyscallsCore

/-!
# Polymorphic `SyscallArch` & `LinuxSyscallEnv` Regression Suite (`ProofLib.Core.Testing.SyscallArchTests`)

- **Layer / Role**: Untrusted regression tests (`ProofLibCoreTesting`, zero ISA-specific imports).
- **Purpose**: Exercises:
  1. Polymorphic `[IpmLogic Prop_] [SyscallArch Prop_]` persistent-code-context combinators in
     `ProofLib.Logic.SyscallsCore` (`or_in_ctx`, `exists_in_ctx`, `pure_in_ctx`,
     `step_code_in_ctx`, `step_syscall_in_ctx`, `step_syscall_halt_in_ctx`,
     `step_syscall_disj_in_ctx`, `step_syscall_exists_in_ctx`,
     `step_syscall_exists_pure_in_ctx`, and `step_syscall_disj_exists_pure_in_ctx`).
  2. Concrete synthetic 47-bit (144-byte `stat`) and 48-bit (128-byte `stat`, TBI-style untagging)
     `VaSlotConfig` and `LinuxSyscallEnv` instantiations across `vaSlotsRelCore_validMmapAddr_exists_at`
     and `linuxStep_*` theorems in `prooflib-core`.
-/

set_option autoImplicit false

local stepindex Nat

namespace ProofLib.Testing.SyscallArchTests

open AsmCore AsmCore.Process AtomSep AtomSep.IPM AtomSep.SyscallArch

/-! ## 1. Polymorphic `[IpmLogic Prop_] [SyscallArch Prop_]` Combinator Tests -/

/-- 1. `or_in_ctx` eliminates a framed separating disjunction. -/
theorem poly_or_in_ctx {Prop_ : Type} [L : IpmLogic Prop_] [A : SyscallArch Prop_]
    {cfg : A.Cfg} {pc : BitVec 64} {ctx P1 P2 R : Prop_} {post : BitVec 64 → Prop_}
    (h1 : A.reaches cfg pc (L.sepConj ctx (L.sepConj P1 R)) post)
    (h2 : A.reaches cfg pc (L.sepConj ctx (L.sepConj P2 R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj (L.sepOr P1 P2) R)) post :=
  or_in_ctx h1 h2

/-- 2. `exists_in_ctx` eliminates a framed `Type`-level separating existential. -/
theorem poly_exists_in_ctx {Prop_ : Type} [L : IpmLogic Prop_] [A : SyscallArch Prop_]
    {cfg : A.Cfg} {pc : BitVec 64} {ctx R : Prop_} {Φ : BitVec 64 → Prop_}
    {post : BitVec 64 → Prop_}
    (h : ∀ addr : BitVec 64, A.reaches cfg pc (L.sepConj ctx (L.sepConj (Φ addr) R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj (L.sepExistsT Φ) R)) post :=
  exists_in_ctx h

/-- 3. `pure_in_ctx` eliminates a framed pure side condition. -/
theorem poly_pure_in_ctx {Prop_ : Type} [L : IpmLogic Prop_] [A : SyscallArch Prop_]
    {φ : Prop} {cfg : A.Cfg} {pc : BitVec 64} {ctx P R : Prop_} {post : BitVec 64 → Prop_}
    (h : φ → A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj (L.sepConj (L.pure φ) P) R)) post :=
  pure_in_ctx h

/-- 4. `step_code_in_ctx` sequences an arbitrary single-exit instruction in a persistent context. -/
theorem poly_step_code_in_ctx {Prop_ : Type} [L : IpmLogic Prop_] [A : SyscallArch Prop_]
    {cfg : A.Cfg} {pc nextPc : BitVec 64} {ctx P Q R : Prop_} {codeBs : List (BitVec 8)}
    {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc codeBs))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc codeBs) P)
      (fun pc' => L.sepConj (L.pure (pc' = nextPc)) Q))
    (hcont : A.reaches cfg nextPc (L.sepConj ctx (L.sepConj Q R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_code_in_ctx hpers hcode hstep hcont

/-- 5. `step_syscall_in_ctx` advances `pc` by `A.syscallInsnLen` while preserving `ctx` and `R`. -/
theorem poly_step_syscall_in_ctx {Prop_ : Type} [L : IpmLogic Prop_] [A : SyscallArch Prop_]
    {cfg : A.Cfg} {pc : BitVec 64} {ctx P Q R : Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen)) Q))
    (hcont : A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj Q R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_in_ctx hpers hcode hstep hcont

/-- 6. `step_syscall_halt_in_ctx` discharges halting syscalls for arbitrary `post`. -/
theorem poly_step_syscall_halt_in_ctx {Prop_ : Type} [L : IpmLogic Prop_] [A : SyscallArch Prop_]
    {cfg : A.Cfg} {pc : BitVec 64} {ctx P R : Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_halt_in_ctx hpers hcode hstep

/-- 7. `step_syscall_disj_in_ctx` splits a 2-way disjunctive syscall postcondition. -/
theorem poly_step_syscall_disj_in_ctx {Prop_ : Type} [L : IpmLogic Prop_] [A : SyscallArch Prop_]
    {cfg : A.Cfg} {pc : BitVec 64} {ctx P Q1 Q2 R : Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen)) (L.sepOr Q1 Q2)))
    (hcont1 : A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj Q1 R)) post)
    (hcont2 : A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj Q2 R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_disj_in_ctx hpers hcode hstep hcont1 hcont2

/-- 8. `step_syscall_exists_in_ctx` unpacks an existential syscall postcondition. -/
theorem poly_step_syscall_exists_in_ctx {Prop_ : Type} [L : IpmLogic Prop_] [A : SyscallArch Prop_]
    {cfg : A.Cfg} {pc : BitVec 64} {ctx P R : Prop_} {Φ : Nat → Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen)) (L.sepExistsT Φ)))
    (hcont : ∀ n : Nat,
      A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj (Φ n) R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_exists_in_ctx hpers hcode hstep hcont

/-- 9. `step_syscall_exists_pure_in_ctx` unpacks an existential witness and pure side condition. -/
theorem poly_step_syscall_exists_pure_in_ctx {Prop_ : Type} [L : IpmLogic Prop_]
    [A : SyscallArch Prop_] {cfg : A.Cfg} {pc : BitVec 64} {ctx P R : Prop_}
    {φ : BitVec 64 → Prop} {Φ : BitVec 64 → Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen))
        (L.sepExistsT fun base : BitVec 64 => L.sepConj (L.pure (φ base)) (Φ base))))
    (hcont : ∀ base : BitVec 64, φ base →
      A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj (Φ base) R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_exists_pure_in_ctx hpers hcode hstep hcont

/-- 10. `step_syscall_disj_exists_pure_in_ctx` unpacks a success-or-error syscall postcondition
    and chains with a halting syscall via `AtomSep.SyscallArch` aliases. -/
theorem poly_step_syscall_disj_exists_pure_chain {Prop_ : Type} [L : IpmLogic Prop_]
    [A : SyscallArch Prop_] {cfg : A.Cfg} {pc : BitVec 64} {ctx P Q2 R : Prop_}
    {φ : BitVec 64 → Prop} {Q1 : BitVec 64 → Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode1 : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hcode2 : L.Entails ctx (A.codeAt (pc + A.syscallInsnLen) A.syscallBytes))
    (hstep1 : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen))
        (L.sepOr (L.sepExistsT fun base : BitVec 64 => L.sepConj (L.pure (φ base)) (Q1 base)) Q2)))
    (hcont1 : ∀ base : BitVec 64, φ base →
      A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj (Q1 base) R)) post)
    (hstep2 : A.reaches cfg (pc + A.syscallInsnLen)
      (L.sepConj (A.codeAt (pc + A.syscallInsnLen) A.syscallBytes) Q2) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  AtomSep.SyscallArch.step_syscall_disj_exists_pure_in_ctx hpers hcode1 hstep1 hcont1
    (AtomSep.SyscallArch.step_syscall_halt_in_ctx hpers hcode2 hstep2)

/-! ## 2. Concrete Synthetic 47-Bit & 48-Bit `VaSlotConfig` / `LinuxSyscallEnv` Tests -/

private def synth47InitSupply : VaGranularity → Nat
  | .gib64  => 1998
  | .gib2   => 65200
  | .gib1   => 130400
  | .mib512 => 260800
  | .mib256 => 521600
  | .mib64  => 2090000

/-- Synthetic 47-bit user VA configuration (`[2^38, 2^47 - 4096)`). -/
private def synth47Config : VaSlotConfig where
  vaLimit := 0x7ffffffff000
  initSupply := synth47InitSupply
  vaLimit_le := by decide
  vaLimit_ge_base := by decide
  initSupply_ge_one g := by cases g <;> decide
  initSupply_le_numSlots g := by cases g <;> decide
  gap_bound g := by
    cases g <;> (dsimp only [synth47InitSupply, VaGranularity.maxVmaBytes, VaGranularity.slotBytes]; omega)

/-- Synthetic 48-bit user VA configuration (`[2^38, 2^48)`). -/
private def synth48Config : VaSlotConfig where
  vaLimit := 2 ^ 48
  initSupply := VaGranularity.initSupply
  vaLimit_le := by decide
  vaLimit_ge_base := by decide
  initSupply_ge_one g := by cases g <;> decide
  initSupply_le_numSlots g := by cases g <;> decide
  gap_bound g := by cases g <;> decide

private def synth47Abi : SyscallAbi where
  userVaLimit := 0x00007ffffffff000#64
  untagAddr := id
  oDirectory := 0x10000#64
  oNofollow := 0x20000#64
  oLargefile := 0x0#64
  encodeStat := fun _ => List.replicate 144 0#8
  minSigStkSz := 2048#64
  uapiSaFlags := 0xffffffff#64

private def synth48Abi : SyscallAbi where
  userVaLimit := 0x0001000000000000#64
  untagAddr := fun a => a &&& 0x00ffffffffffffff#64
  oDirectory := 0x4000#64
  oNofollow := 0x8000#64
  oLargefile := 0x10000#64
  encodeStat := fun _ => List.replicate 128 0#8
  minSigStkSz := 5120#64
  uapiSaFlags := 0xffffffff#64

/-- Synthetic 47-bit `LinuxSyscallEnv` with identity untagging and 144-byte `struct stat`. -/
private def synth47Env : LinuxSyscallEnv where
  cfg := synth47Config
  abi := synth47Abi
  vaLimit_eq := rfl
  untag_of_le _ _ := rfl
  statLen := 144
  length_encodeStat _ := List.length_replicate

/-- Synthetic 48-bit `LinuxSyscallEnv` with top-byte untagging and 128-byte `struct stat`. -/
private def synth48Env : LinuxSyscallEnv where
  cfg := synth48Config
  abi := synth48Abi
  vaLimit_eq := rfl
  untag_of_le x hx := by
    apply BitVec.eq_of_toNat_eq
    have hmask : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
    have hlt : x.toNat < 2 ^ 56 := by
      have hcfg : synth48Config.vaLimit = 2 ^ 48 := rfl
      omega
    simp only [synth48Abi, BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hlt]
  statLen := 128
  length_encodeStat _ := List.length_replicate

/-- 11. `vaSlotsRelCore_validMmapAddr_exists_at` instantiates cleanly on both 47-bit and 48-bit
    `VaSlotConfig`s. -/
theorem synth_vaSlots_mmap_exists_47 (g : VaGranularity) {m : Memory} {k size : Nat}
    (hk : 0 < k) (hr : VaSlotsRelCore synth47Config m (VaAccount.ofPool g { val := k }))
    (hpos : 0 < size) (hle : size ≤ g.maxVmaBytes) (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr synth47Config.vaLimit m base size :=
  vaSlotsRelCore_validMmapAddr_exists_at synth47Config g hk hr hpos hle halign

theorem synth_vaSlots_mmap_exists_48 (g : VaGranularity) {m : Memory} {k size : Nat}
    (hk : 0 < k) (hr : VaSlotsRelCore synth48Config m (VaAccount.ofPool g { val := k }))
    (hpos : 0 < size) (hle : size ≤ g.maxVmaBytes) (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr synth48Config.vaLimit m base size :=
  vaSlotsRelCore_validMmapAddr_exists_at synth48Config g hk hr hpos hle halign

/-- 12. `linuxStep_getpid` on both 47-bit and 48-bit environments. -/
theorem synth_getpid_47 {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop} :
    LinuxSyscallStep synth47Env (SyscallHandlerRel.ofFn execGetpid) args {}
      onExit onOom (fun ret f => ret = SIM_TID ∧ f = {}) :=
  linuxStep_getpid

theorem synth_getpid_48 {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop} :
    LinuxSyscallStep synth48Env (SyscallHandlerRel.ofFn execGetpid) args {}
      onExit onOom (fun ret f => ret = SIM_TID ∧ f = {}) :=
  linuxStep_getpid

/-- 13. `linuxStep_exit` on a synthetic 47-bit environment. -/
theorem synth_exit_47 {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    {outBs errBs : List (BitVec 8)} {dqFs : Iris.DFrac}
    {entries : FsPath → Option FsEntry}
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := args.a0 &&& 0xff#64, signal := none,
               stdout := outBs, stderr := errBs, fs := fs }) :
    LinuxSyscallStep synth47Env (SyscallHandlerRel.ofFn execExit) args
      (LinuxMemFrag.fragStdout outBs •
        (LinuxMemFrag.fragStderr errBs • LinuxMemFrag.fragFsEntries dqFs entries))
      onExit onOom post :=
  linuxStep_exit hexit

/-- 14. `linuxStep_write_stdout` on a synthetic 48-bit environment. -/
theorem synth_write_stdout_48 {buf : BitVec 64} {dq : Iris.DFrac} {oldOut : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop} :
    let bs : List (BitVec 8) := [0x68#8, 0x69#8]
    let args : SyscallArgs := { a0 := 1#64, a1 := buf, a2 := 2#64 }
    LinuxSyscallStep synth48Env (SyscallHandlerRel.ofFn execWrite) args
      (LinuxMemFrag.fragPtsTo buf dq bs • LinuxMemFrag.fragStdout oldOut)
      onExit onOom
      (fun ret f => ret = 2#64 ∧
        f = LinuxMemFrag.fragPtsTo buf dq bs • LinuxMemFrag.fragStdout (oldOut ++ bs)) :=
  linuxStep_write_stdout rfl rfl (by decide) (fun h => nomatch h)

/-- 15. `linuxStep_read_stdin` on a synthetic 47-bit environment. -/
theorem synth_read_stdin_47 {buf : BitVec 64} {rem : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop} :
    let args : SyscallArgs := { a0 := 0#64, a1 := buf, a2 := 4#64 }
    let chunk := rem.take 4
    LinuxSyscallStep synth47Env (SyscallHandlerRel.ofFn execRead) args
      (LinuxMemFrag.fragPtsToUninit buf 4 • LinuxMemFrag.fragStdin rem)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 chunk.length ∧
        f = LinuxMemFrag.fragPtsTo buf (.own 1) chunk •
              (LinuxMemFrag.fragPtsToUninit (buf + BitVec.ofNat 64 chunk.length)
                  (4 - chunk.length) •
                LinuxMemFrag.fragStdin (rem.drop chunk.length))) :=
  linuxStep_read_stdin rfl rfl (by decide) (fun h => by omega)

/-- 16. `linuxStep_brk_query` on a synthetic 47-bit environment. -/
theorem synth_brk_query_47 {brkStart curBrk : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop} :
    let args : SyscallArgs := { a0 := 0#64 }
    LinuxSyscallStep synth47Env (SyscallHandlerRel.ofFn execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk) onExit onOom
      (fun ret fPost => ret = curBrk ∧ fPost = LinuxMemFrag.fragBrk brkStart curBrk) :=
  linuxStep_brk_query synth47Env (Or.inl rfl)

/-- 17. `linuxStep_mmap_anon_rw_at` on both 47-bit and 48-bit environments. -/
theorem synth_mmap_anon_rw_47 {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} :
    let args : SyscallArgs :=
      { a0 := 0#64, a1 := 4096#64, a2 := MMAP_PROT_RW, a3 := MMAP_FLAGS_PRIVATE_ANON, a5 := 0#64 }
    let size := AsmCore.pageAlignUp args.a1.toNat
    LinuxSyscallStep synth47Env execMmapRel args
      (LinuxMemFrag.fragPhysMem size • LinuxMemFrag.fragVaSlotsAt .gib64 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ synth47Env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size • LinuxMemFrag.fragAnonRange ret size) :=
  linuxStep_mmap_anon_rw_at synth47Env .gib64
    (by decide) (by decide) rfl (Or.inl rfl) rfl

theorem synth_mmap_anon_rw_48 {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} :
    let args : SyscallArgs :=
      { a0 := 0#64, a1 := 4096#64, a2 := MMAP_PROT_RW, a3 := MMAP_FLAGS_PRIVATE_ANON, a5 := 0#64 }
    let size := AsmCore.pageAlignUp args.a1.toNat
    LinuxSyscallStep synth48Env execMmapRel args
      (LinuxMemFrag.fragPhysMem size • LinuxMemFrag.fragVaSlotsAt .gib64 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ synth48Env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size • LinuxMemFrag.fragAnonRange ret size) :=
  linuxStep_mmap_anon_rw_at synth48Env .gib64
    (by decide) (by decide) rfl (Or.inl rfl) rfl

/-- 18. `linuxStep_mprotect_zero` on a synthetic 48-bit environment (exercises `untag_of_le`). -/
theorem synth_mprotect_zero_48 {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} :
    let args : SyscallArgs := { a0 := 0x10000#64, a1 := 0#64, a2 := MMAP_PROT_NONE }
    LinuxSyscallStep synth48Env (SyscallHandlerRel.ofFn execMprotect) args
      {} onExit onOom (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  linuxStep_mprotect_zero (Or.inl rfl) (by decide) rfl (by decide)

/-- 19. `linuxStep_munmap` on a synthetic 47-bit environment. -/
theorem synth_munmap_47 {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} :
    let args : SyscallArgs := { a0 := 0x20000#64, a1 := 4096#64 }
    LinuxSyscallStep synth47Env (SyscallHandlerRel.ofFn execMunmap) args
      (LinuxMemFrag.fragPtsToUninit 0x20000#64 4096) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPhysMem 4096) :=
  linuxStep_munmap (by decide) (by decide) (by decide)
    (RawMunmapRegionCore.uninit 0x20000#64 4096 (by decide))

/-- 20. `linuxStep_madvise_invalid_advice` on a synthetic 47-bit environment. -/
theorem synth_madvise_invalid_47 {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} :
    let args : SyscallArgs := { a0 := 0x20000#64, a1 := 4096#64, a2 := 0x1234#64 }
    LinuxSyscallStep synth47Env (SyscallHandlerRel.ofFn execMadvise) args {} onExit onOom
      (fun ret fPost => ret = -EINVAL ∧ fPost = {}) :=
  linuxStep_madvise_invalid_advice synth47Env (by decide)

/-- 21. `linuxStep_fstat_file_uninit` instantiates cleanly at both 128-byte (`synth48Env`) and
    144-byte (`synth47Env`) `statLen`. -/
theorem synth_fstat_file_128 {statBuf : BitVec 64} {dqFd dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let args : SyscallArgs := { a0 := 3#64, a1 := statBuf }
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    LinuxSyscallStep synth48Env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragFdOwn 3#64 dqFd desc •
       (LinuxMemFrag.fragFsEntries dqFs entries •
        LinuxMemFrag.fragPtsToUninit statBuf 128 : LinuxMemFrag)) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn 3#64 dqFd desc •
            (LinuxMemFrag.fragFsEntries dqFs entries •
             LinuxMemFrag.fragPtsTo statBuf (.own 1) (synth48Env.abi.encodeStat entry) : LinuxMemFrag)) :=
  linuxStep_fstat_file_uninit rfl (by decide) hkind

theorem synth_fstat_file_144 {statBuf : BitVec 64} {dqFd dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let args : SyscallArgs := { a0 := 3#64, a1 := statBuf }
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    LinuxSyscallStep synth47Env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragFdOwn 3#64 dqFd desc •
       (LinuxMemFrag.fragFsEntries dqFs entries •
        LinuxMemFrag.fragPtsToUninit statBuf 144 : LinuxMemFrag)) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn 3#64 dqFd desc •
            (LinuxMemFrag.fragFsEntries dqFs entries •
             LinuxMemFrag.fragPtsTo statBuf (.own 1) (synth47Env.abi.encodeStat entry) : LinuxMemFrag)) :=
  linuxStep_fstat_file_uninit rfl (by decide) hkind

end ProofLib.Testing.SyscallArchTests
