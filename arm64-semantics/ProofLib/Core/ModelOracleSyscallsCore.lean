/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Drivers.Random
public import AsmCore.Syscalls.Kernel.Time
public import AsmCore.Syscalls.Fs.Fcntl
public import AsmCore.Syscalls.Fs.Stat
public import AsmCore.Syscalls.Fs.ReadWrite
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallFsDefsCore
import ProofLib.Core.LinuxMemHelpers

/-!
# Architecture-Neutral Non-Deterministic, `fcntl`, `fstat`, & `lseek` Syscall Soundness (`ProofLib.Core.ModelOracleSyscallsCore`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Proves `LinuxSyscallStep` transition soundness over `LinuxMemFrag` and `LinuxMemRel`
  for non-deterministic syscalls (`execGetrandomRel`, `execClockGettimeRel`) and
  descriptor-control / metadata / seek syscalls (`execFcntl`, `execFstat`, `execLseek`).
  Lifted onto architectural register banks once by each ISA.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. Shared Pure & `LinuxMemRel` Helpers -/

private theorem slt_zero32_false_of_zeroExtend64 {w : BitVec 32} {fd : BitVec 64}
    (hfd : w.zeroExtend 64 = fd) (hlt : fd.toNat < 2 ^ 31) :
    w.slt 0#32 = false := by
  have hw_lt : w.toNat < 2 ^ 31 := by
    have heq : (w.zeroExtend 64).toNat = fd.toNat := congrArg BitVec.toNat hfd
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64)] at heq
    omega
  rw [BitVec.slt_eq_decide]
  have hw_int : w.toInt = (w.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * w.toNat < 2 ^ 32 by omega]
  have h0_int : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [hw_int, h0_int]; exact decide_eq_false (by omega)

private theorem linuxMemRel_ptsTo_to_uninit {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {oldBs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs • frame)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr oldBs.length • frame) := by
  have hpre := linuxMemRel_mono_left hrel
  have hlen64 : oldBs.length ≤ 2 ^ 64 := linuxMemRel_ptsTo_len_le hpre
  refine linuxMemRel_of_mem_same_perm (fun _ => rfl) (fun _ => rfl) (keepsFrozen_refl m)
    (by simp [LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragPtsTo])
    (by simp [LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragPtsTo]) ?_ hrel
  intro a c hc
  by_cases hIdx : (a - addr).toNat < oldBs.length
  · have hfrNone : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hbad := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = _
          rw [hfa]; simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]; rfl)
        rcases cf with _ | ⟨dq2, _⟩ | _ <;>
          first
          | exact False.elim hbad
          | exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hbad.1.validN)
    have hnew : (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a =
        some (.inl (.excl ⟨.uninit⟩)) := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]
    change (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a • frame.dataMem a = some c at hc
    rw [hnew, hfrNone] at hc; injection hc with hcEq; subst hcEq
    obtain ⟨_, _, _, hnlf, _, hperm⟩ :=
      hpre.1 a (.inr (.own 1, Iris.toAgree ⟨oldBs[(a - addr).toNat]'hIdx⟩)) (by
        simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte])
    exact ⟨hperm, hnlf⟩
  · have hnewNone : (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]
    have holdNone : (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]
    change (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a • frame.dataMem a = some c at hc
    rw [hnewNone] at hc
    exact hrel.1 a c (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = some c
      rw [holdNone]; exact hc)

private theorem linuxSyscallStep_weaken_pre {env : LinuxSyscallEnv} {h : SyscallHandlerRel}
    {args : SyscallArgs} {fPre1 fPre2 : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hweaken : ∀ m os frame,
      LinuxMemRel env.cfg m os (fPre2 • frame) → LinuxMemRel env.cfg m os (fPre1 • frame))
    (hs : LinuxSyscallStep env h args fPre1 onExit onOom post) :
    LinuxSyscallStep env h args fPre2 onExit onOom post := by
  intro m os hva hsig hrel2
  have hrel1 : LinuxMemRel env.cfg m os fPre1 := by
    have h1 := hweaken m os {} (by simpa [Iris.ORA.unit_right_id_L] using hrel2)
    simpa [Iris.ORA.unit_right_id_L] using h1
  obtain ⟨htot, hstep⟩ := hs m os hva hsig hrel1
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with hExit | hOom | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl hExit
  · exact Or.inr (Or.inl hOom)
  · exact Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost,
      fun frame hfr => hupd frame (hweaken m os frame hfr), hp⟩)

private theorem linuxSyscallStep_ptsTo_of_uninit {env : LinuxSyscallEnv} {h : SyscallHandlerRel}
    {args : SyscallArgs} {addr : BitVec 64} {oldBytes : List (BitVec 8)} {len : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hlen : oldBytes.length = len)
    (hs : LinuxSyscallStep env h args (LinuxMemFrag.fragPtsToUninit addr len) onExit onOom post) :
    LinuxSyscallStep env h args (LinuxMemFrag.fragPtsTo addr (.own 1) oldBytes) onExit onOom post := by
  subst hlen
  exact linuxSyscallStep_weaken_pre (fun _ _ _ hfr => linuxMemRel_ptsTo_to_uninit hfr) hs

private theorem linuxStep_upd_fdOwn {env : LinuxSyscallEnv} {h : SyscallHandler}
    {args : SyscallArgs} {fd : BitVec 64} {desc desc' : FdEntry} {ret : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdet : ∀ (m : Memory) (os : LinuxOsState),
      os.fs.fds fd = some desc →
      h env.abi args m os = SyscallResult.retVal m (os.setFs (os.fs.setFd fd (some desc'))) ret)
    (hkind : desc'.kind = desc.kind := by rfl)
    (hacc : desc'.accMode = desc.accMode := by rfl) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn h) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun r f => r = ret ∧ f = LinuxMemFrag.fragFdOwn fd (.own 1) desc') := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq hrel
  rw [hdet m os hsfd]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragFdOwn fd (.own 1) desc',
    fun _ hfr => linuxMemRel_upd_fd hfr hkind hacc, rfl, rfl⟩

/-! ## 2. `getrandom` (`AsmCore.execGetrandomRel`) -/

/-- `getrandom` with `0 < args.a1.toNat ≤ MAX_RW_COUNT` into uninitialized
    `fragPtsToUninit args.a0 args.a1.toNat`, non-deterministically writing `args.a1.toNat` bytes
    and returning `args.a1`. -/
theorem linuxStep_getrandom_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags_mask : args.a2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : args.a1.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < args.a1.toNat := by omega) :
    LinuxSyscallStep env execGetrandomRel args
      (LinuxMemFrag.fragPtsToUninit args.a0 args.a1.toNat) onExit onOom
      (fun ret f =>
        ret = args.a1 ∧
        ∃ bytes : List (BitVec 8), bytes.length = args.a1.toNat ∧
          f = LinuxMemFrag.fragPtsTo args.a0 (.own 1) bytes) := by
  intro m os hva hsig hrel
  obtain ⟨_, hcw⟩ := linuxMemRel_ptsToUninit_canWrite hrel
  have hexcl_beq :
      ((args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) ==
        (GRND_RANDOM ||| GRND_INSECURE)) = false := beq_eq_false_iff_ne.mpr hflags_excl
  have hcnt_gt : ¬ (args.a1.toNat > MAX_RW_COUNT) := by omega
  have hcnt0 : (args.a1 == 0#64) = false :=
    beq_eq_false_iff_ne.mpr fun h => by rw [h] at hpos; simp at hpos
  have hstep_iff : ∀ P : SyscallResult → Prop,
      execGetrandomRel env.abi args m os P ↔
        ∃ bytes : List (BitVec 8), bytes.length = args.a1.toNat ∧
          P (SyscallResult.retVal (m.writeBytes args.a0 bytes) os args.a1) := fun P => by
    unfold execGetrandomRel
    simp only [hflags_mask, bne_self_eq_false, hexcl_beq, Bool.false_or, hcnt_gt, hcnt0,
      Bool.false_eq_true, ↓reduceIte, hcw, Bool.not_true]
  refine ⟨⟨SyscallResult.retVal (m.writeBytes args.a0 (List.replicate args.a1.toNat 0#8)) os args.a1,
      fun P hP => (hstep_iff P).mpr ⟨List.replicate args.a1.toNat 0#8, List.length_replicate, hP⟩⟩,
    fun P hP => ?_⟩
  obtain ⟨bytes, hlen, hPr⟩ := (hstep_iff P).mp hP
  refine ⟨SyscallResult.retVal (m.writeBytes args.a0 bytes) os args.a1, hPr,
    LinuxMem.writeBytes_keepsFrozen (hlen.symm ▸ hcw),
    Or.inr (Or.inr ⟨rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva args.a0 bytes, hsig,
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bytes,
      fun frame hfr => linuxMemRel_upd_uninit_writeBytes (hlen.symm ▸ hfr),
      rfl, bytes, hlen, rfl⟩)⟩

/-- `getrandom` with `0 < args.a1.toNat ≤ MAX_RW_COUNT` overwriting initialized
    `fragPtsTo args.a0 (.own 1) oldBytes`. -/
theorem linuxStep_getrandom {env : LinuxSyscallEnv} {args : SyscallArgs}
    {oldBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags_mask : args.a2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : args.a1.toNat ≤ MAX_RW_COUNT)
    (hlen : oldBytes.length = args.a1.toNat)
    (hpos : 0 < args.a1.toNat := by omega) :
    LinuxSyscallStep env execGetrandomRel args
      (LinuxMemFrag.fragPtsTo args.a0 (.own 1) oldBytes) onExit onOom
      (fun ret f =>
        ret = args.a1 ∧
        ∃ bytes : List (BitVec 8), bytes.length = args.a1.toNat ∧
          f = LinuxMemFrag.fragPtsTo args.a0 (.own 1) bytes) :=
  linuxSyscallStep_ptsTo_of_uninit hlen
    (linuxStep_getrandom_uninit hflags_mask hflags_excl hcount hpos)

/-- `getrandom` with `count = 0` (`args.a1 = 0#64`) and `args.a0.toNat ≤ env.cfg.vaLimit`,
    returning `0#64` without touching memory. -/
theorem linuxStep_getrandom_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags_mask : args.a2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount0 : args.a1 = 0#64)
    (hva : args.a0.toNat ≤ env.cfg.vaLimit := by omega) :
    LinuxSyscallStep env execGetrandomRel args {} onExit onOom
      (fun ret f => ret = 0#64 ∧ f = {}) := by
  intro m os hva_m hsig _
  have hexcl_beq :
      ((args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) ==
        (GRND_RANDOM ||| GRND_INSECURE)) = false := beq_eq_false_iff_ne.mpr hflags_excl
  have hcnt_gt : ¬ ((0#64 : BitVec 64).toNat > MAX_RW_COUNT) := by decide
  have hva' : args.a0.toNat ≤ env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; exact hva
  have hstep_iff : ∀ P : SyscallResult → Prop,
      execGetrandomRel env.abi args m os P ↔ P (SyscallResult.retVal m os 0#64) := fun P => by
    unfold execGetrandomRel
    simp only [hcount0, hflags_mask, bne_self_eq_false, hexcl_beq, Bool.false_or, hcnt_gt,
      beq_self_eq_true, hva', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨SyscallResult.retVal m os 0#64, fun P hP => (hstep_iff P).mpr hP⟩, fun P hP => ?_⟩
  exact ⟨SyscallResult.retVal m os 0#64, (hstep_iff P).mp hP, keepsFrozen_refl m,
    Or.inr (Or.inr ⟨rfl, rfl, rfl, hva_m, hsig, {}, fun _ h => h, rfl, rfl⟩)⟩

/-! ## 3. `clock_gettime` (`AsmCore.execClockGettimeRel`) -/

/-- `clock_gettime` into uninitialized `fragPtsToUninit args.a1 16` for valid static POSIX clock
    IDs `0..7` (`args.a0.truncate 32`), non-deterministically writing an encoded `Timespec` and
    returning `0#64`. -/
theorem linuxStep_clock_gettime_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hclk : (args.a0.truncate 32).toNat ≤ 7) :
    LinuxSyscallStep env execClockGettimeRel args
      (LinuxMemFrag.fragPtsToUninit args.a1 16) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        ∃ ts : Timespec, f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) (encodeTimespec ts)) := by
  intro m os hva hsig hrel
  obtain ⟨_, hcw16⟩ := linuxMemRel_ptsToUninit_canWrite hrel
  have hnle : ¬ ((args.a0.truncate 32).toNat > 7) := by omega
  have hstep_iff : ∀ P : SyscallResult → Prop,
      execClockGettimeRel env.abi args m os P ↔
        ∃ ts : Timespec, P (SyscallResult.retVal (m.writeBytes args.a1 (encodeTimespec ts)) os 0#64) :=
    fun P => by
      unfold execClockGettimeRel
      simp only [hnle, ↓reduceIte, hcw16, Bool.not_true, Bool.false_eq_true]
  refine ⟨⟨SyscallResult.retVal (m.writeBytes args.a1 (encodeTimespec {})) os 0#64,
      fun P hP => (hstep_iff P).mpr ⟨{}, hP⟩⟩,
    fun P hP => ?_⟩
  obtain ⟨ts, hPr⟩ := (hstep_iff P).mp hP
  have hlen := length_encodeTimespec ts
  refine ⟨SyscallResult.retVal (m.writeBytes args.a1 (encodeTimespec ts)) os 0#64, hPr,
    LinuxMem.writeBytes_keepsFrozen (hlen.symm ▸ hcw16),
    Or.inr (Or.inr ⟨rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva args.a1 (encodeTimespec ts),
      hsig, LinuxMemFrag.fragPtsTo args.a1 (.own 1) (encodeTimespec ts),
      fun frame hfr => linuxMemRel_upd_uninit_writeBytes (hlen.symm ▸ hfr),
      rfl, ts, rfl⟩)⟩

/-- `clock_gettime` overwriting initialized 16-byte `fragPtsTo args.a1 (.own 1) oldBytes`. -/
theorem linuxStep_clock_gettime {env : LinuxSyscallEnv} {args : SyscallArgs}
    {oldBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hclk : (args.a0.truncate 32).toNat ≤ 7)
    (hlen : oldBytes.length = 16) :
    LinuxSyscallStep env execClockGettimeRel args
      (LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBytes) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        ∃ ts : Timespec, f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) (encodeTimespec ts)) :=
  linuxSyscallStep_ptsTo_of_uninit hlen (linuxStep_clock_gettime_uninit hclk)

/-! ## 4. `fcntl` (`AsmCore.execFcntl`) -/

/-- `fcntl` with `cmd = F_GETFD` (`1`) on an open `.localFile` or `.localDir` descriptor,
    preserving `fragFdOwn fd dq desc` for any fraction `dq` and returning `FD_CLOEXEC` (`0`/`1`). -/
theorem linuxStep_fcntl_getfd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : args.a1.truncate 32 = F_GETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir ∨ desc.kind = .stdio) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f =>
        ret = (if desc.cloexec then 1#64 else 0#64) ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq hrel
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_ok : (desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio) = true := by
    rcases hkind with hk | hk | hk <;> (rw [hk]; decide)
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m os (if desc.cloexec then 1#64 else 0#64) := by
    unfold execFcntl
    simp only [hcmd, hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ok,
      Bool.not_true, beq_self_eq_true]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, LinuxMemFrag.fragFdOwn fd dq desc,
    fun _ h => h, rfl, rfl⟩

/-- `fcntl` with `cmd = F_SETFD` (`2`) on an open `.localFile`, `.localDir`, or `.stdio` descriptor,
    updating `cloexec := (args.a2 &&& 1#64) != 0#64` and returning `0#64`. -/
theorem linuxStep_fcntl_setfd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : args.a1.truncate 32 = F_SETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir ∨ desc.kind = .stdio) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1)
          { desc with cloexec := (args.a2 &&& 1#64) != 0#64 }) := by
  refine linuxStep_upd_fdOwn fun m os hsfd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_ok : (desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio) = true := by
    rcases hkind with hk | hk | hk <;> (rw [hk]; decide)
  have hcmd_ne : (F_SETFD_W32 == F_GETFD_W32) = false := by decide
  unfold execFcntl
  simp only [hcmd, hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ok,
    Bool.not_true, hcmd_ne, beq_self_eq_true]

/-- `fcntl` with `cmd = F_GETFL` (`3`) on an open `.localFile` or `.localDir` descriptor,
    preserving `fragFdOwn fd dq desc` for any fraction `dq` and returning
    `fdStatusFlags env.abi desc`. -/
theorem linuxStep_fcntl_getfl {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : args.a1.truncate 32 = F_GETFL_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f =>
        ret = fdStatusFlags env.abi desc ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq hrel
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_ok : (desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio) = true := by
    rcases hkind with hk | hk <;> (rw [hk]; decide)
  have hk_not_stdio : (desc.kind == .stdio) = false := by
    rcases hkind with hk | hk <;> (rw [hk]; decide)
  have hne1 : (F_GETFL_W32 == F_GETFD_W32) = false := by decide
  have hne2 : (F_GETFL_W32 == F_SETFD_W32) = false := by decide
  have hne3 : (F_GETFL_W32 == F_DUPFD_W32 || F_GETFL_W32 == F_DUPFD_CLOEXEC_W32) = false := by decide
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m os (fdStatusFlags env.abi desc) := by
    unfold execFcntl
    simp only [hcmd, hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ok,
      Bool.not_true, hne1, hne2, hne3, beq_self_eq_true]
    simp only [hk_not_stdio, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, LinuxMemFrag.fragFdOwn fd dq desc,
    fun _ h => h, rfl, rfl⟩

/-- Every value returned by `stdioStatusFlags` is non-negative (`< 2 ^ 31`, sign bit 0 in 32-bit)
    whenever `abi.oLargefile < 2 ^ 31`. -/
theorem stdioStatusFlags_nonneg {abi : SyscallAbi} {fs : FsState} {fd : BitVec 64} {desc : FdEntry}
    (hlarge : abi.oLargefile.toNat < 2 ^ 31) :
    (stdioStatusFlags abi fs fd desc).toNat < 2 ^ 31 ∧
      ((stdioStatusFlags abi fs fd desc).truncate 32).msb = false := by
  have hmsb_of_lt : ∀ x : BitVec 64, x.toNat < 2 ^ 31 → (x.truncate 32).msb = false := by
    intro x hlt
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hmod : x.toNat % 2 ^ 32 = x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact decide_eq_false (by omega)
  have hlt : (stdioStatusFlags abi fs fd desc).toNat < 2 ^ 31 := by
    unfold stdioStatusFlags
    have hacc : ∀ m : FdAccessMode, (match m with | .rdonly => (0#64 : BitVec 64) | .wronly => 1#64 | .rdwr => 2#64).toNat < 2 ^ 31 := by
      intro m; cases m <;> decide
    cases fs.stdioKindOf fd desc with
    | pipe => exact hacc desc.accMode
    | tty | regFile =>
      dsimp only
      split
      · rename_i fl _
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
        have hfl := fl.isLt
        rw [Nat.mod_eq_of_lt (by omega)]; exact hfl
      · have hor : ∀ a b : BitVec 64, a.toNat < 2 ^ 31 → b.toNat < 2 ^ 31 → (a ||| b).toNat < 2 ^ 31 := by
          intro a b ha hb
          rw [BitVec.toNat_or]
          exact Nat.or_lt_two_pow ha hb
        exact hor _ _ (hacc desc.accMode) hlarge
  exact ⟨hlt, hmsb_of_lt _ hlt⟩

/-- `fcntl` with `cmd = F_GETFL` (`3`) on an open `.stdio` descriptor `fd ≥ 1`, preserving
    `fragFdOwn fd dq desc` and returning a non-negative 32-bit status flags word
    (`ret.toNat < 2 ^ 31` and `(ret.truncate 32).msb = false`). -/
theorem linuxStep_fcntl_getfl_stdio_fd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : args.a1.truncate 32 = F_GETFL_W32)
    (hkind : desc.kind = .stdio)
    (hlarge : env.abi.oLargefile.toNat < 2 ^ 31) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f =>
        ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq hrel
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_ok : (desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio) = true := by
    rw [hkind]; decide
  have hk_stdio : (desc.kind == .stdio) = true := by rw [hkind]; decide
  have hne1 : (F_GETFL_W32 == F_GETFD_W32) = false := by decide
  have hne2 : (F_GETFL_W32 == F_SETFD_W32) = false := by decide
  have hne3 : (F_GETFL_W32 == F_DUPFD_W32 || F_GETFL_W32 == F_DUPFD_CLOEXEC_W32) = false := by decide
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m os (stdioStatusFlags env.abi os.fs fd desc) := by
    unfold execFcntl
    simp only [hcmd, hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ok,
      Bool.not_true, hne1, hne2, hne3, beq_self_eq_true]
    simp only [hk_stdio, ↓reduceIte]
  rw [heq]
  obtain ⟨hlt, hmsb⟩ := stdioStatusFlags_nonneg (fs := os.fs) (fd := fd) (desc := desc) hlarge
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, LinuxMemFrag.fragFdOwn fd dq desc,
    fun _ h => h, hlt, hmsb, rfl⟩

/-- `fcntl` on a negative 32-bit descriptor (`args.a0.truncate 32 <s 0`), returning `-EBADF`. -/
theorem linuxStep_fcntl_neg_ebadf {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hneg : (args.a0.truncate 32).slt 0#32 = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args {} onExit onOom
      (fun ret f => ret = -EBADF ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun m os _ _ => by
    unfold execFcntl; simp only [hneg, ↓reduceIte]

/-! ## 5. `fstat` (`AsmCore.execFstat`) -/

/-- `fstat` on an open `.localFile` or `.localDir` descriptor into uninitialized
    `fragPtsToUninit args.a1 env.statLen`, writing `env.abi.encodeStat entry` (e.g., 128 bytes on
    AArch64 `asm-generic`) and returning `0#64`. -/
theorem linuxStep_fstat_file_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFd dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragFdOwn fd dqFd desc •
       (LinuxMemFrag.fragFsEntries dqFs entries •
        LinuxMemFrag.fragPtsToUninit args.a1 env.statLen : LinuxMemFrag)) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd dqFd desc •
            (LinuxMemFrag.fragFsEntries dqFs entries •
             LinuxMemFrag.fragPtsTo args.a1 (.own 1) (env.abi.encodeStat entry) : LinuxMemFrag)) := by
  intro entry
  generalize hbs_def : env.abi.encodeStat entry = bs
  have hbs_len : bs.length = env.statLen := by rw [← hbs_def]; exact env.length_encodeStat entry
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨_, hent⟩ := linuxMemRel_fsEntries_eq
    (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  obtain ⟨_, hcw⟩ := linuxMemRel_ptsToUninit_canWrite
    (linuxMemRel_mono_right (linuxMemRel_mono_right hrel))
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_bad : (desc.kind != .localFile && desc.kind != .localDir) = false := by
    rcases hkind with hk | hk <;> (rw [hk]; decide)
  have hk_ns : (desc.kind == .stdio) = false := by
    rcases hkind with hk | hk <;> (rw [hk]; decide)
  have hfiles :
      (if desc.kind == .localDir then FsEntry.dir
       else (os.fs.files desc.path).getD (.file [])) = entry := by
    dsimp only [entry]; simp [FsState.files, FsState.getEntry, hent]
  have heq : execFstat env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 bs) os 0#64 := by
    unfold execFstat
    simp only [hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ns, hk_bad, hfiles, hbs_def,
      hbs_len, hcw, Bool.not_true]
  rw [heq]
  refine ⟨LinuxMem.writeBytes_keepsFrozen (hbs_len.symm ▸ hcw), rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a1 bs, hsig,
    LinuxMemFrag.fragFdOwn fd dqFd desc •
      (LinuxMemFrag.fragFsEntries dqFs entries •
       LinuxMemFrag.fragPtsTo args.a1 (.own 1) bs : LinuxMemFrag),
    fun frame hfr => ?_, rfl, rfl⟩
  have hperm_in : ∀ (a b c d : LinuxMemFrag),
      (a • (b • c : LinuxMemFrag)) • d = c • (a • (b • d : LinuxMemFrag)) := fun _ _ _ _ => by ac_rfl
  have hperm_out : ∀ (a b c d : LinuxMemFrag),
      c • (a • (b • d : LinuxMemFrag)) = (a • (b • c : LinuxMemFrag)) • d := fun _ _ _ _ => by ac_rfl
  rw [← hperm_out]
  exact linuxMemRel_upd_uninit_writeBytes (hperm_in _ _ _ _ ▸ hbs_len.symm ▸ hfr)

/-- `fstat` overwriting initialized `env.statLen`-byte `fragPtsTo args.a1 (.own 1) oldBytes`. -/
theorem linuxStep_fstat_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFd dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {oldBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hlen : oldBytes.length = env.statLen) :
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragFdOwn fd dqFd desc •
       (LinuxMemFrag.fragFsEntries dqFs entries •
        LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBytes : LinuxMemFrag)) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd dqFd desc •
            (LinuxMemFrag.fragFsEntries dqFs entries •
             LinuxMemFrag.fragPtsTo args.a1 (.own 1) (env.abi.encodeStat entry) : LinuxMemFrag)) := by
  refine linuxSyscallStep_weaken_pre (fun m os frame hfr => ?_)
    (linuxStep_fstat_file_uninit hfd hfd_lt hkind)
  have hperm_in : ∀ (a b c d : LinuxMemFrag),
      (a • (b • c : LinuxMemFrag)) • d = c • (a • (b • d : LinuxMemFrag)) := fun _ _ _ _ => by ac_rfl
  have hperm_out : ∀ (a b c d : LinuxMemFrag),
      c • (a • (b • d : LinuxMemFrag)) = (a • (b • c : LinuxMemFrag)) • d := fun _ _ _ _ => by ac_rfl
  rw [← hlen, ← hperm_out]
  exact linuxMemRel_ptsTo_to_uninit (hperm_in _ _ _ _ ▸ hfr)

/-- `fstat` on a negative 32-bit descriptor (`args.a0.truncate 32 <s 0`), returning `-EBADF`. -/
theorem linuxStep_fstat_neg_ebadf {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hneg : (args.a0.truncate 32).slt 0#32 = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args {} onExit onOom
      (fun ret f => ret = -EBADF ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun m os _ _ => by
    unfold execFstat; simp only [hneg, ↓reduceIte]

/-! ## 6. `lseek` (`AsmCore.execLseek`) -/

private theorem ite_lseek_bounds {α : Type} (x : Int) (e1 e2 ok : α)
    (h0 : 0 ≤ x) (hlt : x < (FS_SAFE_MAX_FILESIZE : Int)) :
    (if (decide (x < 0) || decide (x ≥ 2 ^ 63)) = true then e1
     else if decide (x ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = true then e2
     else ok) = ok := by
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hb : (decide (x < 0) || decide (x ≥ 2 ^ 63)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hs : decide (x ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = false :=
    decide_eq_false (by change ¬ (x ≥ (FS_SAFE_MAX_FILESIZE : Int)); omega)
  simp only [hb, hs, Bool.false_eq_true, ↓reduceIte]

/-- `lseek` with `whence = SEEK_SET` (`0`) on an open `.localFile` descriptor, setting
    `offset := args.a1.toNat` (`args.a1.toNat < FS_SAFE_MAX_FILESIZE`) without requiring
    `fragFsEntries`. -/
theorem linuxStep_lseek_set {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : args.a2.truncate 32 = SEEK_SET_W32)
    (hoff : args.a1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos }) := by
  refine linuxStep_upd_fdOwn fun m os hsfd => ?_
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have ha1_int : args.a1.toInt = (args.a1.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * args.a1.toNat < 2 ^ 64 by omega]
  have hk_f : (desc.kind != .localFile) = false := by rw [hkind]; decide
  have hk_ns : (desc.kind == .stdio) = false := by rw [hkind]; decide
  have hk_nd : (desc.kind == .localDir) = false := by rw [hkind]; decide
  have h34 : (SEEK_SET_W32 == 3#32 || SEEK_SET_W32 == 4#32) = false := by decide
  have h00 : (SEEK_SET_W32 == 0#32) = true := by decide
  have hbad_off : ((args.a1.toNat : Int) < 0 || (args.a1.toNat : Int) ≥ 2 ^ 63) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hsafe_off : decide ((args.a1.toNat : Int) ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = false :=
    decide_eq_false (by change ¬ ((args.a1.toNat : Int) ≥ (FS_SAFE_MAX_FILESIZE : Int)); omega)
  unfold execLseek
  simp only [hwhence, ha1_int, hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ns, hk_nd, hk_f,
    h34, h00, Int.zero_add, Int.toNat_natCast, hbad_off, hsafe_off]

/-- `lseek` with `whence = SEEK_CUR` (`1`) on an open `.localFile` descriptor, updating
    `offset := ((desc.offset : Int) + args.a1.toInt).toNat` below `FS_SAFE_MAX_FILESIZE`
    without requiring `fragFsEntries`. -/
theorem linuxStep_lseek_cur {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + args.a1.toInt)
    (hnew_lt : (desc.offset : Int) + args.a1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + args.a1.toInt).toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos }) := by
  refine linuxStep_upd_fdOwn fun m os hsfd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_f : (desc.kind != .localFile) = false := by rw [hkind]; decide
  have hk_ns : (desc.kind == .stdio) = false := by rw [hkind]; decide
  have hk_nd : (desc.kind == .localDir) = false := by rw [hkind]; decide
  have h34 : (SEEK_CUR_W32 == 3#32 || SEEK_CUR_W32 == 4#32) = false := by decide
  have h10 : (SEEK_CUR_W32 == 0#32) = false := by decide
  have h11 : (SEEK_CUR_W32 == 1#32) = true := by decide
  unfold execLseek
  simp only [hwhence, hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ns, hk_nd, hk_f, h34,
    h10, h11]
  exact ite_lseek_bounds (Int.ofNat desc.offset + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt

/-- Unified `lseek` on an open `.localFile` descriptor across `SEEK_SET` (`0`), `SEEK_CUR` (`1`),
    and `SEEK_END` (`2`) below `FS_SAFE_MAX_FILESIZE`, updating
    `offset := ((base : Int) + args.a1.toInt).toNat` and returning `BitVec.ofNat 64 newPos`. -/
theorem linuxStep_lseek_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {base : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hbase : lseekBaseOffset entries desc (args.a2.truncate 32) = some base)
    (hnew_nonneg : 0 ≤ (base : Int) + args.a1.toInt)
    (hnew_lt : (base : Int) + args.a1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((base : Int) + args.a1.toInt).toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       LinuxMemFrag.fragFsEntries dqFs entries) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos } •
            LinuxMemFrag.fragFsEntries dqFs entries) := by
  intro newPos
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨_, hent⟩ := linuxMemRel_fsEntries_eq (linuxMemRel_mono_right hrel)
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_f : (desc.kind != .localFile) = false := by rw [hkind]; decide
  have hk_ns : (desc.kind == .stdio) = false := by rw [hkind]; decide
  have hk_nd : (desc.kind == .localDir) = false := by rw [hkind]; decide
  let desc' : FdEntry := { desc with offset := newPos }
  have heq : execLseek env.abi args m os =
      SyscallResult.retVal m (os.setFs (os.fs.setFd fd (some desc'))) (BitVec.ofNat 64 newPos) := by
    unfold execLseek
    simp only [hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ns, hk_nd, hk_f]
    unfold lseekBaseOffset SEEK_SET_W32 SEEK_CUR_W32 SEEK_END_W32 at hbase
    by_cases h0 : args.a2.truncate 32 == 0#32
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hbase; subst hbase
      rw [eq_of_beq h0]
      have hd0 : (0#32 == 3#32 || 0#32 == 4#32) = false := by decide
      simp only [hd0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact ite_lseek_bounds (0 + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt
    · by_cases h1 : args.a2.truncate 32 == 1#32
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbase
        subst hbase
        rw [eq_of_beq h1]
        have hd1 : (1#32 == 3#32 || 1#32 == 4#32) = false := by decide
        have hd10 : (1#32 == 0#32) = false := by decide
        simp only [hd1, hd10, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact ite_lseek_bounds (Int.ofNat desc.offset + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt
      · by_cases h2 : args.a2.truncate 32 == 2#32
        · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbase
          subst hbase
          rw [eq_of_beq h2]
          have hd2 : (2#32 == 3#32 || 2#32 == 4#32) = false := by decide
          have hd20 : (2#32 == 0#32) = false := by decide
          have hd21 : (2#32 == 1#32) = false := by decide
          have hf : os.fs.files desc.path = ({ entries := entries } : FsState).files desc.path := by
            simp [FsState.files, FsState.getEntry, hent]
          rw [hf]; dsimp only [desc', newPos]
          simp only [hd2, hd20, hd21, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          unfold FsState.fileBytes at hnew_nonneg hnew_lt ⊢
          cases hfe : ({ entries := entries } : FsState).files desc.path with
          | none =>
            simp only [hfe, List.length_nil] at hnew_nonneg hnew_lt ⊢
            exact ite_lseek_bounds (0 + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt
          | some e =>
            cases e <;> simp only [hfe, List.length_nil] at hnew_nonneg hnew_lt ⊢
            · exact ite_lseek_bounds _ _ _ _ hnew_nonneg hnew_lt
            · exact ite_lseek_bounds (0 + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt
        · simp [h0, h1, h2] at hbase
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragFdOwn fd (.own 1) desc' • LinuxMemFrag.fragFsEntries dqFs entries,
    fun frame hfr => ?_, rfl, rfl⟩
  have hperm_in :
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc • LinuxMemFrag.fragFsEntries dqFs entries) • frame =
      LinuxMemFrag.fragFdOwn fd (.own 1) desc • (LinuxMemFrag.fragFsEntries dqFs entries • frame) := by
    ac_rfl
  have hperm_out :
      LinuxMemFrag.fragFdOwn fd (.own 1) desc' • (LinuxMemFrag.fragFsEntries dqFs entries • frame) =
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • LinuxMemFrag.fragFsEntries dqFs entries) • frame := by
    ac_rfl
  rw [← hperm_out]
  exact linuxMemRel_upd_fd (hperm_in ▸ hfr)

/-- `lseek` with `whence = SEEK_END` (`2`) on an open `.localFile` descriptor, updating
    `offset := ((fileLen : Int) + args.a1.toInt).toNat` below `FS_SAFE_MAX_FILESIZE` against
    `fragFsEntries dqFs entries`. -/
theorem linuxStep_lseek_end {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : args.a2.truncate 32 = SEEK_END_W32)
    (hnew_nonneg :
      0 ≤ ((({ entries := entries } : FsState).fileBytes desc.path).length : Int) + args.a1.toInt)
    (hnew_lt :
      ((({ entries := entries } : FsState).fileBytes desc.path).length : Int) + args.a1.toInt <
        (FS_SAFE_MAX_FILESIZE : Int)) :
    let fileLen := (({ entries := entries } : FsState).fileBytes desc.path).length
    let newPos := ((fileLen : Int) + args.a1.toInt).toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       LinuxMemFrag.fragFsEntries dqFs entries) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos } •
            LinuxMemFrag.fragFsEntries dqFs entries) :=
  linuxStep_lseek_file hfd hfd_lt hkind
    (by simp [lseekBaseOffset, hwhence, SEEK_SET_W32, SEEK_CUR_W32, SEEK_END_W32])
    hnew_nonneg hnew_lt

/-- `lseek` on a negative 32-bit descriptor (`args.a0.truncate 32 <s 0`), returning `-EBADF`. -/
theorem linuxStep_lseek_neg_ebadf {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hneg : (args.a0.truncate 32).slt 0#32 = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args {} onExit onOom
      (fun ret f => ret = -EBADF ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun m os _ _ => by
    unfold execLseek; simp only [hneg, ↓reduceIte]

/-- `lseek` with `whence = SEEK_SET` (`0`) on an open `.localDir` descriptor, setting
    `offset := args.a1.toNat` (`args.a1.toNat < 2 ^ 63`) without requiring `fragFsEntries`. -/
theorem linuxStep_lseek_dir_set {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hwhence : args.a2.truncate 32 = SEEK_SET_W32)
    (hoff : args.a1.toNat < 2 ^ 63) :
    let newPos := args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos }) := by
  refine linuxStep_upd_fdOwn fun m os hsfd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have ha1_int : args.a1.toInt = (args.a1.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * args.a1.toNat < 2 ^ 64 by omega]
  have hk_ns : (desc.kind == .stdio) = false := by rw [hkind]; decide
  have hk_d : (desc.kind == .localDir) = true := by rw [hkind]; decide
  have h00 : (SEEK_SET_W32 == 0#32) = true := by decide
  have hbad_off : ((args.a1.toNat : Int) < 0 || (args.a1.toNat : Int) ≥ 2 ^ 63) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold execLseek
  simp only [hwhence, ha1_int, hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ns, hk_d,
    h00, Bool.true_or, Int.zero_add, Int.toNat_natCast, hbad_off]

/-- `lseek` with `whence = SEEK_CUR` (`1`) on an open `.localDir` descriptor, updating
    `offset := ((desc.offset : Int) + args.a1.toInt).toNat` below `2 ^ 63` without requiring
    `fragFsEntries`. -/
theorem linuxStep_lseek_dir_cur {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + args.a1.toInt)
    (hnew_lt : (desc.offset : Int) + args.a1.toInt < 2 ^ 63) :
    let newPos := ((desc.offset : Int) + args.a1.toInt).toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos }) := by
  refine linuxStep_upd_fdOwn fun m os hsfd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_ns : (desc.kind == .stdio) = false := by rw [hkind]; decide
  have hk_d : (desc.kind == .localDir) = true := by rw [hkind]; decide
  have h10 : (SEEK_CUR_W32 == 0#32) = false := by decide
  have h11 : (SEEK_CUR_W32 == 1#32) = true := by decide
  have hbad_off : (decide ((Int.ofNat desc.offset + args.a1.toInt) < 0) ||
      decide ((Int.ofNat desc.offset + args.a1.toInt) ≥ 2 ^ 63)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    change ¬ ((desc.offset : Int) + args.a1.toInt < 0) ∧
      ¬ ((desc.offset : Int) + args.a1.toInt ≥ 2 ^ 63)
    omega
  unfold execLseek
  simp only [hwhence, hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ns, hk_d, h10, h11,
    Bool.false_or, hbad_off]
  rfl

/-- `lseek` returning `-EINVAL` on an open `.localDir` descriptor (negative `SEEK_SET` offset,
    negative or `≥ 2^63` `SEEK_CUR` result, or unknown `whence ∉ 0..4`), preserving
    `fragFdOwn fd dq desc` for any fraction `dq`. -/
theorem linuxStep_lseek_dir_einval {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hbad :
      (args.a2.truncate 32 = SEEK_SET_W32 ∧ args.a1.toInt < 0) ∨
      (args.a2.truncate 32 = SEEK_CUR_W32 ∧
        ((desc.offset : Int) + args.a1.toInt < 0 ∨ (desc.offset : Int) + args.a1.toInt ≥ 2 ^ 63)) ∨
      (args.a2.truncate 32 ≠ 0#32 ∧ args.a2.truncate 32 ≠ 1#32 ∧
       args.a2.truncate 32 ≠ 2#32 ∧ args.a2.truncate 32 ≠ 3#32 ∧
       args.a2.truncate 32 ≠ 4#32)) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f => ret = -EINVAL ∧ f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq hrel
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hk_ns : (desc.kind == .stdio) = false := by rw [hkind]; decide
  have hk_d : (desc.kind == .localDir) = true := by rw [hkind]; decide
  have heq : execLseek env.abi args m os = SyscallResult.retVal m os (-EINVAL) := by
    unfold execLseek
    simp only [hslt, Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hk_ns, hk_d]
    rcases hbad with ⟨hw, hneg⟩ | ⟨hw, hbounds⟩ | ⟨h0, h1, h2, h3, h4⟩
    · have h00 : (SEEK_SET_W32 == 0#32) = true := by decide
      have hb : (decide (args.a1.toInt < 0) || decide (args.a1.toInt ≥ 2 ^ 63)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl hneg
      simp only [hw, h00, Bool.true_or, ↓reduceIte, Int.zero_add, hb]
    · have h10 : (SEEK_CUR_W32 == 0#32) = false := by decide
      have h11 : (SEEK_CUR_W32 == 1#32) = true := by decide
      have hb : (decide ((Int.ofNat desc.offset + args.a1.toInt) < 0) ||
                 decide ((Int.ofNat desc.offset + args.a1.toInt) ≥ 2 ^ 63)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        change (desc.offset : Int) + args.a1.toInt < 0 ∨ (desc.offset : Int) + args.a1.toInt ≥ 2 ^ 63
        exact hbounds
      simp only [hw, h10, h11, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hb]
    · have hb0 : (args.a2.truncate 32 == 0#32) = false := beq_false_of_ne h0
      have hb1 : (args.a2.truncate 32 == 1#32) = false := beq_false_of_ne h1
      have hb2 : (args.a2.truncate 32 == 2#32) = false := beq_false_of_ne h2
      have hb3 : (args.a2.truncate 32 == 3#32) = false := beq_false_of_ne h3
      have hb4 : (args.a2.truncate 32 == 4#32) = false := beq_false_of_ne h4
      simp only [hb0, hb1, hb2, hb3, hb4, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, fun _ h => h, rfl, rfl⟩

/-- `lseek` with `whence = SEEK_SET` (`0`) on an open `.localFile` or `.localDir` descriptor,
    setting `offset := args.a1.toNat` (`args.a1.toNat < FS_SAFE_MAX_FILESIZE`). -/
theorem linuxStep_lseek_set_or_dir {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : args.a2.truncate 32 = SEEK_SET_W32)
    (hoff : args.a1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos }) :=
  hkind.elim
    (fun hk => linuxStep_lseek_set hfd hfd_lt hk hwhence hoff)
    (fun hk => linuxStep_lseek_dir_set hfd hfd_lt hk hwhence
      (by have : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl; omega))

/-- `lseek` with `whence = SEEK_CUR` (`1`) on an open `.localFile` or `.localDir` descriptor,
    updating `offset := ((desc.offset : Int) + args.a1.toInt).toNat` below `FS_SAFE_MAX_FILESIZE`. -/
theorem linuxStep_lseek_cur_or_dir {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + args.a1.toInt)
    (hnew_lt : (desc.offset : Int) + args.a1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + args.a1.toInt).toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos }) :=
  hkind.elim
    (fun hk => linuxStep_lseek_cur hfd hfd_lt hk hwhence hnew_nonneg hnew_lt)
    (fun hk => linuxStep_lseek_dir_cur hfd hfd_lt hk hwhence hnew_nonneg
      (by have : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl; omega))

end AtomSep
