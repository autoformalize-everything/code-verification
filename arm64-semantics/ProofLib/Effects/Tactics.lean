/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Effects.Hoare
public import ProofLib.Effects.ABI
public import ProofLib.Effects.TacticsCore
public import ProofLib.Sep.Tactics

/-!
# Persistent-Code Context Steppers & Evaluation Tactics (`ProofLib.Effects.Tactics`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: AArch64 persistent-`codeAt` region steppers (`*_ctx`, backed by
  `ProofLib.Effects.TacticsCore`) and pure-evaluator normalization tactics (`eff_eval`) so
  instruction-by-instruction CT, memory-bound, and syscall-equivalence proofs avoid manual
  `codeAt` slicing, `sep_perm` plumbing, and ad-hoc evaluator macros.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process AtomSep AtomSep.IPM

/-- Canonical AArch64 `CodeSliceArch` instance backed by `AtomSep.codeAt`. -/
@[expose, reducible] def arm64CodeSliceArch : CodeSliceArch SepProp instIpmLogicAtomSep where
  codeAt := codeAt
  codeAt_pers := fun _ _ => by infer_instance
  codeAt_append := codeAt_append

/-! ## 1. Persistent `codeAt` Region Steppers -/

private theorem lift_codeWord_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    {P0 P Q0 Q : SepProp}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hpre : P ⊢ P0) (hpost : Q0 ⊢ Q)
    (hstep : ReachesEffAt onExit pc (codeAt pc (leBytes32 w) ∗ P0) nextPc Q0) :
    ReachesEffAt onExit pc (codeAt base codeBs ∗ P) nextPc (codeAt base codeBs ∗ Q) :=
  reachesEffAtG_with_codeWord (A := arm64EffHoareArch) arm64CodeSliceArch
    hclen hoff hpc hslice
    (ReachesEffAt.conseq (sepConj_mono_right _ hpre) hstep hpost)

/-- Pure/branch step in CT mode (`PSTATE.DIT = 1`) directly inside persistent `codeAt base bs`. -/
theorem step_pure_ct_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true ∗ regsOwn rb') :=
  lift_codeWord_ctx hlen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_pure_ct (onExit := onExit) (dq := dq) (ct0 := ct0) halign hdec heval hpure hdit_pres)

/-- Conditional branch step (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`) in CT mode
    (`PSTATE.DIT = 1`) directly inside persistent `codeAt base bs`. -/
theorem step_condBr_ct_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {taken : Bool}
    {dq : Dfrac} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (htaken : condBrTaken? inst rb = some taken) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .branch taken]) ∗ ditOwn dq true ∗ regsOwn rb') :=
  lift_codeWord_ctx hlen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_condBr_ct (onExit := onExit) (dq := dq) (ct0 := ct0) halign hdec heval htaken)

/-- Pure/branch step in memory-bound-only mode directly inside persistent `codeAt base bs`. -/
theorem step_pure_mem_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb') :=
  lift_codeWord_ctx hlen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_pure_mem (onExit := onExit) halign hdec heval hzero hdit_pres)

/-- Pure/branch step in syscall-equivalence mode directly inside persistent `codeAt base bs`. -/
theorem step_pure_sysc_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ syscOnlyCtx ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ syscOnlyCtx ∗ regsOwn rb') :=
  lift_codeWord_ctx hlen hoff hpc hslice Entails.rfl Entails.rfl
    (step_pure_sysc (onExit := onExit) halign hdec heval hzero hdit_pres)

/-- `MSR DIT, #<imm4>` step in CT mode inside persistent `codeAt base bs`. -/
theorem step_msr_dit_ct_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {imm4 : BitVec 4} {oldDit : Bool} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some (.msrDitImm imm4)) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .full oldDit)
      (pc + 4#64)
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗
        ditOwn .full (imm4.getLsbD 0)) :=
  lift_codeWord_ctx hlen hoff hpc hslice Entails.rfl Entails.rfl
    (step_msr_dit_ct (onExit := onExit) (oldDit := oldDit) (ct0 := ct0) halign hdec)

/-- General load step in CT + exact memory-credit mode inside persistent `codeAt base bs`. -/
theorem step_mem_read_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc ea : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq dqDit : Dfrac} {width : Nat} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        memCredits width ∗ regsOwn rb ∗ ptsTo ea dq bs)
      nextPc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
        ditOwn dqDit true ∗ memSpent width ∗ regsOwn rb' ∗ ptsTo ea dq bs) :=
  lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_mem_read_ct_spend (onExit := onExit) (dq := dq) (dqDit := dqDit)
      (ct0 := ct0) halign hdec hsp had hlen hfin heff hditCov)

/-- General store step (overwriting `ptsTo`) in CT + exact memory-credit mode inside persistent
    `codeAt base bs`. -/
theorem step_mem_write_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc ea : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dqDit : Dfrac} {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        memCredits newBs.length ∗ regsOwn rb ∗ ptsTo ea .full oldBs)
      nextPc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
        ditOwn dqDit true ∗ memSpent newBs.length ∗ regsOwn rb' ∗ ptsTo ea .full newBs) :=
  lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_mem_write_ct_spend (onExit := onExit) (dqDit := dqDit) (ct0 := ct0)
      halign hdec hsp heval hlen heff)

/-- `SYS_read` (`63`) on `stdin` over `ptsToUninit` in CT + exact memory-credit mode inside
    persistent `codeAt base codeBs`. -/
theorem step_sys_read_stdin_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {rem : List (BitVec 8)} {ct0 : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗
        memCredits chunk.length ∗ regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (pc + 4#64)
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ ctReadStdinDelta pc rb chunk.length) ∗
        syscallTraceIgnored ∗ memSpent chunk.length ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_read_stdin_ct_spend (onExit := onExit) (rem := rem) (ct0 := ct0)
      halign hnr hfd hmax hzero)

/-- `SYS_read` (`63`) on `stdin` over initialized `ptsTo` in CT + exact memory-credit mode inside
    persistent `codeAt base codeBs`. -/
theorem step_sys_read_stdin_ptsTo_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)} {ct0 : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗
        memCredits chunk.length ∗ regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem)
      (pc + 4#64)
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ ctReadStdinDelta pc rb chunk.length) ∗
        syscallTraceIgnored ∗ memSpent chunk.length ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_read_stdin_ptsTo_ct_spend (onExit := onExit) (oldBs := oldBs) (rem := rem)
      (ct0 := ct0) halign hnr hfd hlen hmax hzero)

/-- `SYS_write` (`64`) on `stdout` in CT + exact memory-credit mode inside persistent
    `codeAt base codeBs`. -/
theorem step_sys_write_stdout_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)} {ct0 : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_WRITE) (hfd : rb.x0.truncate 32 = 1#32) (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗
        memCredits bs.length ∗ regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (pc + 4#64)
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ ctWriteStdoutDelta pc rb bs.length) ∗
        syscallTraceIgnored ∗ memSpent bs.length ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
        ptsTo rb.x1 dq bs ∗ stdoutStream (outBytes ++ bs)) :=
  lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_write_stdout_ct_spend (onExit := onExit) (dq := dq) (outBytes := outBytes)
      (ct0 := ct0) halign hnr hfd hlen hmax hzero)

/-- `SYS_read` (`63`) on `stdin` over `ptsToUninit` in syscall-equivalence mode inside persistent
    `codeAt base codeBs`. -/
theorem step_sys_read_stdin_sysc_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {rem : List (BitVec 8)} {st0 : List SyscallEvent}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ syscOnlyCtx ∗ syscallTraceOwn st0 ∗
        regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (pc + 4#64)
      (codeAt base codeBs ∗ syscOnlyCtx ∗
        syscallTraceOwn (st0 ++ [.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length)]) ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  unfold syscOnlyCtx
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_read_stdin_sysc (onExit := onExit) (rem := rem) (st0 := st0)
      halign hnr hfd hmax hzero)

/-- `SYS_read` (`63`) on `stdin` over initialized `ptsTo` in syscall-equivalence mode inside
    persistent `codeAt base codeBs`. -/
theorem step_sys_read_stdin_ptsTo_sysc_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)} {st0 : List SyscallEvent}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ syscOnlyCtx ∗ syscallTraceOwn st0 ∗
        regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem)
      (pc + 4#64)
      (codeAt base codeBs ∗ syscOnlyCtx ∗
        syscallTraceOwn (st0 ++ [.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length)]) ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  unfold syscOnlyCtx
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_read_stdin_ptsTo_sysc (onExit := onExit) (oldBs := oldBs) (rem := rem)
      (st0 := st0) halign hnr hfd hlen hmax hzero)

/-- `SYS_write` (`64`) on `stdout` in syscall-equivalence mode inside persistent
    `codeAt base codeBs`. -/
theorem step_sys_write_stdout_sysc_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)} {st0 : List SyscallEvent}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_WRITE) (hfd : rb.x0.truncate 32 = 1#32) (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ syscOnlyCtx ∗ syscallTraceOwn st0 ∗
        regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (pc + 4#64)
      (codeAt base codeBs ∗ syscOnlyCtx ∗
        syscallTraceOwn (st0 ++ [.write 1#32 (some bs) (BitVec.ofNat 64 bs.length)]) ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
        ptsTo rb.x1 dq bs ∗ stdoutStream (outBytes ++ bs)) := by
  unfold syscOnlyCtx
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_write_stdout_sysc (onExit := onExit) (dq := dq) (outBytes := outBytes)
      (st0 := st0) halign hnr hfd hlen hmax hzero)

/-- `SYS_exit`/`SYS_exit_group` directly inside persistent `codeAt base bs` using any `EffExitObs`. -/
theorem step_sys_exit_obs_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {Robs : SepProp} {Pobs : List Effect → Prop}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObs Robs Pobs)
    (hexit : ∀ eff (fs : FsState), Pobs eff → fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))])) :
    (codeAt base codeBs ∗ Robs ∗ regsOwn rb ∗ stdoutStream outBytes ∗
      stderrStream errBytes ∗ fsEntries dq entries) ⊢ ExecAtEff onExit pc :=
  execAtEffG_with_codeWord (A := arm64EffHoareArch) arm64CodeSliceArch
    hclen hoff hpc hslice
    (ExecAtEff.step_sys_exit_obs (dq := dq) halign hnr hobs hexit)

/-! ## 2. Pure Evaluator Normalization Tactic (`eff_eval`) -/

theorem eff_shift64_lsl_zero (x : BitVec 64) : shift64 x .LSL 0 = x :=
  BitVec.shiftLeft_zero x

/-- Normalize `evalPureInstr?`, `evalMemReadAddr?`, `evalMemReadFinish?`, `evalMemReadEff?`,
    `evalMemWrite?`, and `evalMemWriteEff?` goals cleanly without unfolding `SepProp`. -/
macro "eff_eval" : tactic =>
  `(tactic| (
    dsimp only [evalPureInstr?, evalAdrPure, evalAddSubImmPure, evalLogicalImmPure,
      evalMoveWidePure, evalLogicalShiftPure, evalAddSubShiftPure, evalAddSubExtPure,
      evalCondSelectPure, evalDataProc1Pure, evalDataProc2Pure, evalDataProc3Pure,
      evalAddSubNoCarry, evalLogicalPure, applyOptPState,
      evalMemReadAddr?, evalMemReadFinish?, evalMemReadEff?,
      evalMemWrite?, evalMemWriteEff?, evalAddrModePure, applyAddrWritebackPure,
      checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure,
      encodeMemSizedPure, encodeSimdSizedPure, pairMemWidth,
      MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg32, MachineRegs.writeReg64,
      MachineRegs.setPState, shiftVal]
    repeat rw [ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    repeat rw [eff_shift64_lsl_zero]))

end AtomSep.Effects

end
