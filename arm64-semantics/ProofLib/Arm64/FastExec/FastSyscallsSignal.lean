/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.State

/-!
# Partial Linux AArch64 Signal & Futex Syscall Evaluators (`ProofLib.Arm64.FastExec.FastSyscallsSignal`)

- **Layer / Role**: AArch64 fast-execution signal & futex syscall library
  (`ProofLibFastExecArm64`, `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Signal & Abort Syscalls (`fastExecTkillPartial`, `fastExecTgkillPartial`,
     `fastExecSigaltstackPartial`, `fastExecRtSigactionPartial`, `fastExecRtSigprocmaskPartial`)**:
     Closure-free partial evaluators over `Arm64PartialFastState` for `SYS_TKILL` (`130`),
     `SYS_TGKILL` (`131`), `SYS_SIGALTSTACK` (`132`), `SYS_RT_SIGACTION` (`134`), and
     `SYS_RT_SIGPROCMASK` (`135`), handling null (`0#64` + `.conc`), static, and relocatable
     `.relPtr` user-space struct pointers while preserving `AtomSep.SigStateInvState`.
  2. **Futex Wake Syscall (`fastExecFutexPartial`)**:
     Closure-free partial evaluator for `SYS_FUTEX` (`98`, `FUTEX_WAKE` / `FUTEX_WAKE_PRIVATE`)
     over both static and relocatable `.relPtr` futex addresses.
  3. **Dispatcher & Soundness (`fastExecSignalSyscallPartial`,
     `fastExecSignalSyscallPartial_sound`)**:
     Unified dispatcher and single-step `Arm64.StepReaches` soundness theorem against
     `Arm64.Syscall.standard`, proving `Agrees` and `KeepsFrozen` preservation.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. Low-Level Tag, Return, & OS Signal-State Helpers -/

/-- Return `true` iff the low 32 bits of a `RegTag` are completely concrete. -/
@[expose] def sigLow32Conc : RegTag → Bool
  | .conc => true
  | .bytes bs => bs.b0.isConc && bs.b1.isConc && bs.b2.isConc && bs.b3.isConc
  | .unknown => false
  | .relPtr _ _ => false
  | .negRelPtr _ _ => false

/-- Return a concrete 64-bit syscall result in `X0` and advance `PC` by 4. -/
@[expose, inline] def sigRetConc (ps : Arm64PartialFastState) (v : BitVec 64) :
    Arm64PartialFastState :=
  (ps.setReg64Conc .x0 v).advancePc

/-- Update the signal disposition table entry for `sig` in `ps`. -/
@[expose, inline] def psSetSigAction (ps : Arm64PartialFastState) (sig : BitVec 32)
    (act : AsmCore.SigAction) : Arm64PartialFastState :=
  { ps with fs := ps.fs.setSigAction sig act }

/-- Update `sigAltStack` in `ps`. -/
@[expose, inline] def psWithSigAltStack (ps : Arm64PartialFastState) (sas : AsmCore.SigAltStack) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withSigAltStack sas }

/-- Update `sigMask` in `ps`. -/
@[expose, inline] def psWithSigMask (ps : Arm64PartialFastState) (m : BitVec 64) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withSigMask m }

/-- Update `sigPending` in `ps`. -/
@[expose, inline] def psWithSigPending (ps : Arm64PartialFastState) (p : BitVec 64) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withSigPending p }

/-! ## 2. Partial Signal & Futex Syscall Evaluators -/

/-- Shared signal-delivery tail for `SYS_tkill` (`130`) and `SYS_tgkill` (`131`) after validating
    the target thread (`tid = 1`, `tgid = 1`). -/
@[expose] def fastExecKillSigPartial (ps : Arm64PartialFastState) (sig : BitVec 32) :
    Option Arm64PartialFastState :=
  if sig.slt 0#32 || decide (sig.toNat > 64) then
    some (sigRetConc ps (-AsmCore.EINVAL))
  else if sig == 0#32 then
    some (sigRetConc ps 0#64)
  else if sig == AsmCore.LINUX_SIGABRT then
    if (ps.fs.sigMask &&& AsmCore.SIGABRT_MASK) != 0#64 then
      some (sigRetConc (psWithSigPending ps (ps.fs.sigPending ||| AsmCore.SIGABRT_MASK)) 0#64)
    else
      let disp := (ps.fs.getSigAction AsmCore.LINUX_SIGABRT).handler
      if disp == AsmCore.SIG_DFL then
        some (ps.setStatus (.Signaled 6#7))
      else if disp == AsmCore.SIG_IGN then
        some (sigRetConc ps 0#64)
      else none
  else none

/-- Partial `SYS_tkill` (`130`) evaluator. -/
@[expose] def fastExecTkillPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !sigLow32Conc (ps.getGprTag .x0) then
    none
  else
    let tid := ps.fs.readReg32 .x0
    if tid.sle 0#32 then
      some (sigRetConc ps (-AsmCore.EINVAL))
    else if tid != 1#32 then
      if decide (tid.toNat > AsmCore.PID_MAX_LIMIT) then
        some (sigRetConc ps (-AsmCore.ESRCH))
      else none
    else if !sigLow32Conc (ps.getGprTag .x1) then
      none
    else
      fastExecKillSigPartial ps (ps.fs.readReg32 .x1)

/-- Partial `SYS_tgkill` (`131`) evaluator. -/
@[expose] def fastExecTgkillPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(sigLow32Conc (ps.getGprTag .x0) && sigLow32Conc (ps.getGprTag .x1)) then
    none
  else
    let tgid := ps.fs.readReg32 .x0
    let tid := ps.fs.readReg32 .x1
    if tid.sle 0#32 || tgid.sle 0#32 then
      some (sigRetConc ps (-AsmCore.EINVAL))
    else if tid != 1#32 then
      if decide (tid.toNat > AsmCore.PID_MAX_LIMIT) then
        some (sigRetConc ps (-AsmCore.ESRCH))
      else none
    else if tgid != 1#32 then
      some (sigRetConc ps (-AsmCore.ESRCH))
    else if !sigLow32Conc (ps.getGprTag .x2) then
      none
    else
      fastExecKillSigPartial ps (ps.fs.readReg32 .x2)

/-- Helper writing the previous 24-byte `stack_t` to `uoss` (null, static, or `.relPtr`) for
    `SYS_sigaltstack` (`132`). -/
@[expose] def fastExecSigaltstackWriteOld (ps1 : Arm64PartialFastState) (uossAddr : BitVec 64)
    (uossTag : RegTag) (oldBytes : List (BitVec 8)) : Option Arm64PartialFastState :=
  if uossTag.isConc && uossAddr == 0#64 then
    some (sigRetConc ps1 0#64)
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (ps1.writeBytesConcrete? uossAddr uossTag oldBytes)
      (if uossTag.isConc && decide (uossAddr.toNat + 24 > Arm64.USER_VA_LIMIT) then
        some (sigRetConc ps1 AsmCore.EFAULT_RET)
       else none)
      fun ps2 => some (sigRetConc ps2 0#64)

/-- Partial `SYS_sigaltstack` (`132`) evaluator supporting null, static, and `.relPtr` `uss`/`uoss`
    buffers and tolerating uninitialized padding bytes at offset `+12..+16` of `stack_t`. -/
@[expose] def fastExecSigaltstackPartial (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  let ussAddr := ps.fs.readReg64 .x0
  let ussTag := ps.getGprTag .x0
  let uossAddr := ps.fs.readReg64 .x1
  let uossTag := ps.getGprTag .x1
  let oldBytes := ps.fs.sigAltStack.toBytes ps.fs.sp
  if ussTag.isConc && ussAddr == 0#64 then
    fastExecSigaltstackWriteOld ps uossAddr uossTag oldBytes
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (ps.resolvePtr ussAddr ussTag 24)
      (if ussTag.isConc && decide (ussAddr.toNat + 24 > Arm64.USER_VA_LIMIT) then
        some (sigRetConc ps AsmCore.EFAULT_RET)
       else none)
      fun ra =>
        let sa := ra.shadowEa
        if !ps.fs.mem.fastCanRead sa 24 then
          none
        else if ps.fs.sigAltStack.onSigStack ps.fs.sp then
          some (sigRetConc ps (-AsmCore.EPERM))
        else if !ps.memTags.isRangeAllConc (sa + 8#64) 4 then
          none
        else
          let ssFlags := ps.fs.mem.read32 (sa + 8#64)
          let ssMode := ssFlags &&& ~~~AsmCore.SS_AUTODISARM
          if ssMode != AsmCore.SS_DISABLE && ssMode != AsmCore.SS_ONSTACK && ssMode != 0#32 then
            some (sigRetConc ps (-AsmCore.EINVAL))
          else if ssMode == AsmCore.SS_DISABLE then
            fastExecSigaltstackWriteOld (psWithSigAltStack ps { ssFlags := ssFlags })
              uossAddr uossTag oldBytes
          else if !(ps.memTags.isRangeAllConc sa 8 &&
                    ps.memTags.isRangeAllConc (sa + 16#64) 8) then
            none
          else
            let ssSp := ps.fs.mem.read64 sa
            let ssSize := ps.fs.mem.read64 (sa + 16#64)
            let newSas : AsmCore.SigAltStack :=
              { sp := ssSp, size := ssSize, ssFlags := ssFlags }
            if decide (ssSize.toNat < Arm64.MINSIGSTKSZ) && ps.fs.sigAltStack != newSas then
              some (sigRetConc ps (-AsmCore.ENOMEM))
            else
              fastExecSigaltstackWriteOld (psWithSigAltStack ps newSas)
                uossAddr uossTag oldBytes

/-- Helper writing the previous 32-byte `struct k_sigaction` to `oldact` (null, static, or
    `.relPtr`) for `SYS_rt_sigaction` (`134`). -/
@[expose] def fastExecRtSigactionWriteOld (ps1 : Arm64PartialFastState) (oldactAddr : BitVec 64)
    (oldactTag : RegTag) (old : AsmCore.SigAction) : Option Arm64PartialFastState :=
  if oldactTag.isConc && oldactAddr == 0#64 then
    some (sigRetConc ps1 0#64)
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (ps1.writeBytesConcrete? oldactAddr oldactTag old.toBytes)
      (if oldactTag.isConc && decide (oldactAddr.toNat + 32 > Arm64.USER_VA_LIMIT) then
        some (sigRetConc ps1 AsmCore.EFAULT_RET)
       else none)
      fun ps2 => some (sigRetConc ps2 0#64)

/-- Partial `SYS_rt_sigaction` (`134`) evaluator supporting null, static, and `.relPtr`
    `act`/`oldact` buffers. -/
@[expose] def fastExecRtSigactionPartial (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  if !(ps.getGprTag .x3).isConc then
    none
  else if ps.fs.readReg64 .x3 != 8#64 then
    some (sigRetConc ps (-AsmCore.EINVAL))
  else
    let actAddr := ps.fs.readReg64 .x1
    let actTag := ps.getGprTag .x1
    let oldactAddr := ps.fs.readReg64 .x2
    let oldactTag := ps.getGprTag .x2
    if actTag.isConc && actAddr == 0#64 then
      if !sigLow32Conc (ps.getGprTag .x0) then
        none
      else
        let signum := ps.fs.readReg32 .x0
        if signum.sle 0#32 || decide (signum.toNat > 64) then
          some (sigRetConc ps (-AsmCore.EINVAL))
        else
          fastExecRtSigactionWriteOld ps oldactAddr oldactTag (ps.fs.getSigAction signum)
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (ps.resolvePtr actAddr actTag 32)
        (if actTag.isConc && decide (actAddr.toNat + 32 > Arm64.USER_VA_LIMIT) then
          some (sigRetConc ps AsmCore.EFAULT_RET)
         else none)
        fun ra =>
          let sa := ra.shadowEa
          if !ps.fs.mem.fastCanRead sa 32 then
            none
          else if !sigLow32Conc (ps.getGprTag .x0) then
            none
          else
            let signum := ps.fs.readReg32 .x0
            if signum.sle 0#32 || decide (signum.toNat > 64) then
              some (sigRetConc ps (-AsmCore.EINVAL))
            else if signum == AsmCore.LINUX_SIGKILL || signum == AsmCore.LINUX_SIGSTOP then
              some (sigRetConc ps (-AsmCore.EINVAL))
            else if !ps.memTags.isRangeAllConc sa 32 then
              none
            else
              let handler := ps.fs.mem.read64 sa
              if handler != AsmCore.SIG_DFL && handler != AsmCore.SIG_IGN &&
                  signum != AsmCore.LINUX_SIGSEGV && signum != AsmCore.LINUX_SIGBUS then
                none
              else
                let old := ps.fs.getSigAction signum
                let newAct : AsmCore.SigAction :=
                  { handler := handler
                    flags := ps.fs.mem.read64 (sa + 8#64) &&& Arm64.UAPI_SA_FLAGS
                    restorer := ps.fs.mem.read64 (sa + 16#64)
                    mask := ps.fs.mem.read64 (sa + 24#64) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK }
                let psAct := psSetSigAction ps signum newAct
                let ps1 :=
                  if signum == AsmCore.LINUX_SIGABRT && handler == AsmCore.SIG_IGN then
                    psWithSigPending psAct (psAct.fs.sigPending &&& ~~~AsmCore.SIGABRT_MASK)
                  else psAct
                fastExecRtSigactionWriteOld ps1 oldactAddr oldactTag old

/-- Helper writing `oldMask` to `oldset` (null, static, or `.relPtr`), installing `newMask`,
    and synchronously delivering any unblocked pending `SIGABRT` for `SYS_rt_sigprocmask` (`135`). -/
@[expose] def fastExecRtSigprocmaskFinish (ps : Arm64PartialFastState) (oldMask newMask : BitVec 64)
    (updateMask : Bool) (oldsetAddr : BitVec 64) (oldsetTag : RegTag) :
    Option Arm64PartialFastState :=
  let step2? : Option (Arm64PartialFastState × BitVec 64) :=
    if oldsetTag.isConc && oldsetAddr == 0#64 then
      some (ps, 0#64)
    else
      Option.casesOn (motive := fun _ => Option (Arm64PartialFastState × BitVec 64))
        (ps.writeBytesConcrete? oldsetAddr oldsetTag (AsmCore.leBytes64 oldMask))
        (if oldsetTag.isConc && decide (oldsetAddr.toNat + 8 > Arm64.USER_VA_LIMIT) then
          some (ps, AsmCore.EFAULT_RET)
         else none)
        fun psW => some (psW, 0#64)
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState) step2? none fun pair =>
    let ps2 := if updateMask then psWithSigMask pair.1 newMask else pair.1
    let ret2 := pair.2
    let deliverable := ps2.fs.sigPending &&& ~~~ps2.fs.sigMask
    if deliverable == 0#64 then
      some (sigRetConc ps2 ret2)
    else if deliverable == AsmCore.SIGABRT_MASK then
      let ps3 := psWithSigPending ps2 (ps2.fs.sigPending &&& ~~~AsmCore.SIGABRT_MASK)
      let disp := (ps3.fs.getSigAction AsmCore.LINUX_SIGABRT).handler
      if disp == AsmCore.SIG_DFL then
        some ((sigRetConc ps3 ret2).setStatus (.Signaled 6#7))
      else if disp == AsmCore.SIG_IGN then
        some (sigRetConc ps3 ret2)
      else none
    else none

/-- Partial `SYS_rt_sigprocmask` (`135`) evaluator supporting null, static, and `.relPtr`
    `set`/`oldset` buffers and synchronous delivery of unblocked pending `SIGABRT`. -/
@[expose] def fastExecRtSigprocmaskPartial (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  if !(ps.getGprTag .x3).isConc then
    none
  else if ps.fs.readReg64 .x3 != 8#64 then
    some (sigRetConc ps (-AsmCore.EINVAL))
  else
    let setAddr := ps.fs.readReg64 .x1
    let setTag := ps.getGprTag .x1
    let oldsetAddr := ps.fs.readReg64 .x2
    let oldsetTag := ps.getGprTag .x2
    let oldMask := ps.fs.sigMask
    if setTag.isConc && setAddr == 0#64 then
      fastExecRtSigprocmaskFinish ps oldMask oldMask false oldsetAddr oldsetTag
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (ps.resolvePtr setAddr setTag 8)
        (if setTag.isConc && decide (setAddr.toNat + 8 > Arm64.USER_VA_LIMIT) then
          some (sigRetConc ps AsmCore.EFAULT_RET)
         else none)
        fun ra =>
          let sa := ra.shadowEa
          if !ps.fs.mem.fastCanRead sa 8 then
            none
          else if !sigLow32Conc (ps.getGprTag .x0) then
            none
          else
            let how := ps.fs.readReg32 .x0
            if how != 0#32 && how != 1#32 && how != 2#32 then
              some (sigRetConc ps (-AsmCore.EINVAL))
            else if !ps.memTags.isRangeAllConc sa 8 then
              none
            else
              let m := ps.fs.mem.read64 sa
              let newMask :=
                (if how == 0#32 then oldMask ||| m
                 else if how == 1#32 then oldMask &&& ~~~m
                 else m) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK
              fastExecRtSigprocmaskFinish ps oldMask newMask true oldsetAddr oldsetTag

/-- Partial `SYS_futex` (`98`) evaluator supporting `FUTEX_WAKE` and `FUTEX_WAKE_PRIVATE` on
    both static and relocatable `.relPtr` futex addresses. -/
@[expose] def fastExecFutexPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !sigLow32Conc (ps.getGprTag .x1) then
    none
  else
    let op := ps.fs.readReg32 .x1
    if (op &&& 0xffffff7f#32) != AsmCore.FUTEX_WAKE then
      none
    else
      let uaddr := ps.fs.readReg64 .x0
      let uaddrTag := ps.getGprTag .x0
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (ps.resolvePtr uaddr uaddrTag 4)
        (if uaddrTag.isConc then
          if uaddr.toNat % 4 != 0 then
            some (sigRetConc ps (-AsmCore.EINVAL))
          else if !decide (uaddr.toNat + 4 ≤ Arm64.USER_VA_LIMIT) then
            some (sigRetConc ps AsmCore.EFAULT_RET)
          else none
         else none)
        fun ra =>
          let sa := ra.shadowEa
          if sa.toNat % 4 != 0 then
            some (sigRetConc ps (-AsmCore.EINVAL))
          else if (op &&& AsmCore.FUTEX_PRIVATE_FLAG) != 0#32 ||
              ps.fs.mem.fastCanWrite sa 4 then
            some (sigRetConc ps 0#64)
          else if !ps.fs.mem.fastAllPerm (·.r) sa 4 &&
              (!ra.isStatic || noActiveMmaps ps.mmaps) then
            some (sigRetConc ps AsmCore.EFAULT_RET)
          else none

/-- Partial Linux AArch64 signal & futex syscall dispatcher covering `SYS_tkill` (`130`),
    `SYS_tgkill` (`131`), `SYS_sigaltstack` (`132`), `SYS_rt_sigaction` (`134`),
    `SYS_rt_sigprocmask` (`135`), and `SYS_futex` (`98`). -/
@[expose] def fastExecSignalSyscallPartial (nr : BitVec 64) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  if nr == Arm64.SYS_TKILL then fastExecTkillPartial ps
  else if nr == Arm64.SYS_TGKILL then fastExecTgkillPartial ps
  else if nr == Arm64.SYS_SIGALTSTACK then fastExecSigaltstackPartial ps
  else if nr == Arm64.SYS_RT_SIGACTION then fastExecRtSigactionPartial ps
  else if nr == Arm64.SYS_RT_SIGPROCMASK then fastExecRtSigprocmaskPartial ps
  else if nr == Arm64.SYS_FUTEX then fastExecFutexPartial ps
  else none

/-! ## 3. Core Bridge, Pointer, Memory, & Signal-Invariant Soundness Lemmas -/

private theorem bv64_add_ofNat_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem bv64_add_add_ofNat (a b : BitVec 64) (k : Nat) :
    (a + b) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (b.toNat + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem regTag_eq_conc_of_isConc {t : RegTag} (hc : t.isConc = true) : t = .conc := by
  cases t with
  | conc => rfl
  | _ => cases hc

private theorem readReg32_eq_of_sigLow32Conc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {r : Arm64.Reg}
    (hc : sigLow32Conc (ps.getGprTag r) = true) :
    s.readReg32 r = ps.fs.readReg32 r := by
  have hag := h.readReg64_agrees r
  unfold Arm64.CpuState.readReg32 Arm64FastState.readReg32
  cases ht : ps.getGprTag r with
  | conc =>
    rw [ht] at hag
    exact congrArg (BitVec.truncate 32) hag
  | bytes bs =>
    rw [ht] at hag hc
    simp only [sigLow32Conc, Bool.and_eq_true, ByteTag.isConc_iff] at hc
    obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hc
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi : bs.get (i / 8) = .conc := by
      have hc4 : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
      rcases hc4 with h0 | h1 | h2 | h3
      · rw [h0]; exact hb0
      · rw [h1]; exact hb1
      · rw [h2]; exact hb2
      · rw [h3]; exact hb3
    have hba := hag (i / 8) (by omega)
    rw [hbi] at hba
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hba
    have hdiv : 8 * (i / 8) + i % 8 = i := by omega
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, hdiv] at hbit ⊢
    exact hbit
  | unknown => rw [ht] at hc; cases hc
  | relPtr _ _ => rw [ht] at hc; cases hc
  | negRelPtr _ _ => rw [ht] at hc; cases hc

private theorem sigRetConc_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (v : BitVec 64) :
    (sigRetConc ps v).Agrees ρ ((s.writeReg64 .x0 v).advancePC) :=
  Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setReg64Conc_agrees h .x0 v)

private theorem allPerm_iff_forall {m : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {a : BitVec 64} :
    ∀ {n : Nat}, m.allPerm p a n = true ↔ ∀ k < n, p (m.perm (a + BitVec.ofNat 64 k)) = true
  | 0 => ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => by
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, allPerm_iff_forall]
    constructor
    · rintro ⟨h0, hrest⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k' =>
        have hstep : a + BitVec.ofNat 64 (k' + 1) = (a + 1#64) + BitVec.ofNat 64 k' := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hstep]; exact hrest k' (Nat.lt_of_succ_lt_succ hk)
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_lt_succ n), fun k hk => ?_⟩
      have hstep : (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hstep]; exact hall (k + 1) (Nat.succ_lt_succ hk)

private theorem allPerm_congr {m1 m2 : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {a1 a2 : BitVec 64} :
    ∀ {n : Nat},
      (∀ k < n, m1.perm (a1 + BitVec.ofNat 64 k) = m2.perm (a2 + BitVec.ofNat 64 k)) →
      m1.allPerm p a1 n = m2.allPerm p a2 n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [AsmCore.Mem.allPerm]
    have h0 : m1.perm a1 = m2.perm a2 := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0]
    congr 1
    apply allPerm_congr
    intro k hk
    have h1 : (a1 + 1#64) + BitVec.ofNat 64 k = a1 + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2 : (a2 + 1#64) + BitVec.ofNat 64 k = a2 + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h1, h2]
    exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem resolvedAddr_realEa_add_le_userVaLimit {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {len : Nat} {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid len ra) :
    (ra.realEa ρ).toNat + len ≤ Arm64.USER_VA_LIMIT := by
  cases ra with
  | static a => exact hval.2
  | rel id off sa =>
    rcases hval with ⟨_, r, hlu, hact, hbound⟩
    obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu
    subst hid
    have hrb := h.placementOk.2.2.2.2.1 r hmem hact
    dsimp only [ResolvedAddr.realEa]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold Arm64.USER_VA_LIMIT at hrb; omega)]
    omega

private theorem resolvedAddr_realEa_ne_zero {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {addr actualAddr : BitVec 64} {tag : RegTag} {len : Nat} {ra : ResolvedAddr}
    (hlen : 0 < len)
    (hnonnull : ¬ (tag.isConc = true ∧ addr = 0#64))
    (hres : ps.resolvePtr addr tag len = some ra)
    (htag : tag.agrees ρ addr actualAddr) :
    actualAddr ≠ 0#64 := by
  obtain ⟨hsh, hre, hval⟩ := ps.resolvePtr_sound hres htag
  cases ra with
  | static a =>
    cases tag with
    | conc =>
      rw [← hre]
      dsimp only [ResolvedAddr.realEa, ResolvedAddr.shadowEa] at hsh ⊢
      rw [hsh]
      intro h0
      exact hnonnull ⟨rfl, h0⟩
    | relPtr id off =>
      simp only [Arm64PartialFastState.resolvePtr, resolveTaggedPtr] at hres
      cases hlu : lookupMmapRegion ps.mmaps id with
      | none => rw [hlu] at hres; cases hres
      | some r =>
        rw [hlu] at hres; simp only [resolveTaggedRelOpt] at hres
        split at hres <;> cases hres
    | unknown | negRelPtr _ _ | bytes _ =>
      simp only [Arm64PartialFastState.resolvePtr, resolveTaggedPtr] at hres; cases hres
  | rel id off sa =>
    rcases hval with ⟨_, r, hlu, hact, hbound⟩
    obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu
    subst hid
    have hrb := h.placementOk.2.2.2.2.1 r hmem hact
    have htn : actualAddr.toNat = (ρ r.id).toNat + off.toNat := by
      rw [← hre]
      dsimp only [ResolvedAddr.realEa]
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold Arm64.USER_VA_LIMIT at hrb; omega)]
    intro h0
    have h0' := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h0'
    unfold AsmCore.MMAP_MIN_ADDR at hrb
    omega

private theorem writeBytesConcrete?_bounds {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {addr actualAddr : BitVec 64} {tag : RegTag}
    {bs : List (BitVec 8)}
    (htag : tag.agrees ρ addr actualAddr)
    (hw : ps.writeBytesConcrete? addr tag bs = some ps') :
    actualAddr.toNat + bs.length ≤ Arm64.USER_VA_LIMIT ∧
    (0 < bs.length → ¬ (tag.isConc = true ∧ addr = 0#64) → actualAddr ≠ 0#64) := by
  unfold Arm64PartialFastState.writeBytesConcrete? at hw
  cases hres : ps.resolvePtr addr tag bs.length with
  | none => rw [hres] at hw; cases hw
  | some ra =>
    obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound hres htag
    refine ⟨by rw [← hre]; exact resolvedAddr_realEa_add_le_userVaLimit h hval,
      fun hpos hnn => resolvedAddr_realEa_ne_zero h hpos hnn hres htag⟩

private theorem not_allPerm_r_of_gt_userVa {m : AsmCore.Memory}
    (hva : AtomSep.UserVaMappedMem m) {addr : BitVec 64} {len : Nat}
    (hlen : 0 < len) (hgt : Arm64.USER_VA_LIMIT < addr.toNat + len)
    (hle64 : addr.toNat + len ≤ 2 ^ 64) :
    m.allPerm (·.r) addr len = false := by
  rw [Bool.eq_false_iff, ne_eq, allPerm_iff_forall]
  intro hall
  have hlast := hall (len - 1) (by omega)
  have hmap : (m.perm (addr + BitVec.ofNat 64 (len - 1))).mapped = true := by
    cases hp : m.perm (addr + BitVec.ofNat 64 (len - 1)) with
    | none => rw [hp] at hlast; cases hlast
    | some _ => rfl
  have hlt := hva _ hmap
  rw [bv64_add_ofNat_toNat (by omega)] at hlt
  omega

private theorem not_canWrite_of_gt_userVa {m : AsmCore.Memory}
    (hva : AtomSep.UserVaMappedMem m) {addr : BitVec 64} {len : Nat}
    (hlen : 0 < len) (hgt : Arm64.USER_VA_LIMIT < addr.toNat + len)
    (hle64 : addr.toNat + len ≤ 2 ^ 64) :
    m.canWrite addr len = false := by
  rw [Bool.eq_false_iff, ne_eq]
  unfold AsmCore.Mem.canWrite
  rw [allPerm_iff_forall]
  intro hall
  have hlast := hall (len - 1) (by omega)
  have hmap : (m.perm (addr + BitVec.ofNat 64 (len - 1))).mapped = true := by
    cases hp : m.perm (addr + BitVec.ofNat 64 (len - 1)) with
    | none => rw [hp] at hlast; cases hlast
    | some _ => rfl
  have hlt := hva _ hmap
  rw [bv64_add_ofNat_toNat (by omega)] at hlt
  omega

private theorem efault_read_cond_of_gt_userVa {m : AsmCore.Memory}
    (hva : AtomSep.UserVaMappedMem m) {addr : BitVec 64} {len : Nat}
    (hlen : 0 < len) (hgt : Arm64.USER_VA_LIMIT < addr.toNat + len) :
    (!decide (addr.toNat + len ≤ 2 ^ 64) || !m.allPerm (·.r) addr len) = true := by
  by_cases hle64 : addr.toNat + len ≤ 2 ^ 64
  · rw [not_allPerm_r_of_gt_userVa hva hlen hgt hle64]; simp
  · simp [hle64]

private theorem efault_write_cond_of_gt_userVa {m : AsmCore.Memory}
    (hva : AtomSep.UserVaMappedMem m) {addr : BitVec 64} {len : Nat}
    (hlen : 0 < len) (hgt : Arm64.USER_VA_LIMIT < addr.toNat + len) :
    (!decide (addr.toNat + len ≤ 2 ^ 64) || !m.canWrite addr len) = true := by
  by_cases hle64 : addr.toNat + len ≤ 2 ^ 64
  · rw [not_canWrite_of_gt_userVa hva hlen hgt hle64]; simp
  · simp [hle64]

private theorem read32_eq_of_resolvedAddr_conc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} {len off : Nat} {ra : ResolvedAddr}
    (hbytes : ∀ k < len,
      (ps.memTags.get (ra.shadowEa + BitVec.ofNat 64 k)).agrees ρ
        (ps.fs.mem.toMem.read8 (ra.shadowEa + BitVec.ofNat 64 k))
        (s.mem.read8 (ra.realEa ρ + BitVec.ofNat 64 k)))
    (hoff : off + 4 ≤ len)
    (hconc : ps.memTags.isRangeAllConc (ra.shadowEa + BitVec.ofNat 64 off) 4 = true) :
    s.mem.read32 (ra.realEa ρ + BitVec.ofNat 64 off) =
      ps.fs.mem.read32 (ra.shadowEa + BitVec.ofNat 64 off) := by
  have hall := PartialMemTags.isRangeAllConc_sound hconc
  have hbyte : ∀ j < 4,
      s.mem.read8 ((ra.realEa ρ + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.read8 ((ra.shadowEa + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
    intro j hj
    have hstep_re : (ra.realEa ρ + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
        ra.realEa ρ + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hstep_sh : (ra.shadowEa + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
        ra.shadowEa + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hbj := hbytes (off + j) (by omega)
    have hcj := hall j hj
    rw [hstep_sh] at hcj
    rw [hcj] at hbj
    rw [hstep_re, hstep_sh]
    exact hbj
  rw [FastMem.read32_eq]
  unfold AsmCore.Mem.read32
  have h0 := hbyte 0 (by omega)
  have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega)
  have h3 := hbyte 3 (by omega)
  rw [h0, h1, h2, h3]

private theorem read64_eq_of_resolvedAddr_forall {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} {len off : Nat} {ra : ResolvedAddr}
    (hbytes : ∀ k < len,
      (ps.memTags.get (ra.shadowEa + BitVec.ofNat 64 k)).agrees ρ
        (ps.fs.mem.toMem.read8 (ra.shadowEa + BitVec.ofNat 64 k))
        (s.mem.read8 (ra.realEa ρ + BitVec.ofNat 64 k)))
    (hoff : off + 8 ≤ len)
    (hconc : ∀ j < 8, ps.memTags.get (ra.shadowEa + BitVec.ofNat 64 (off + j)) = .conc) :
    s.mem.read64 (ra.realEa ρ + BitVec.ofNat 64 off) =
      ps.fs.mem.read64 (ra.shadowEa + BitVec.ofNat 64 off) := by
  have hbyte : ∀ j < 8,
      s.mem.read8 ((ra.realEa ρ + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.read8 ((ra.shadowEa + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
    intro j hj
    have hstep_re : (ra.realEa ρ + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
        ra.realEa ρ + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hstep_sh : (ra.shadowEa + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
        ra.shadowEa + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hbj := hbytes (off + j) (by omega)
    rw [hconc j hj] at hbj
    rw [hstep_re, hstep_sh]
    exact hbj
  rw [FastMem.read64_eq]
  unfold AsmCore.Mem.read64
  have h0 := hbyte 0 (by omega)
  have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega)
  have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega)
  have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega)
  have h7 := hbyte 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem read64_eq_of_resolvedAddr_conc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} {len off : Nat} {ra : ResolvedAddr}
    (hbytes : ∀ k < len,
      (ps.memTags.get (ra.shadowEa + BitVec.ofNat 64 k)).agrees ρ
        (ps.fs.mem.toMem.read8 (ra.shadowEa + BitVec.ofNat 64 k))
        (s.mem.read8 (ra.realEa ρ + BitVec.ofNat 64 k)))
    (hoff : off + 8 ≤ len)
    (hconc : ps.memTags.isRangeAllConc (ra.shadowEa + BitVec.ofNat 64 off) 8 = true) :
    s.mem.read64 (ra.realEa ρ + BitVec.ofNat 64 off) =
      ps.fs.mem.read64 (ra.shadowEa + BitVec.ofNat 64 off) := by
  have hall := PartialMemTags.isRangeAllConc_sound hconc
  refine read64_eq_of_resolvedAddr_forall hbytes hoff fun j hj => ?_
  have hcj := hall j hj
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hcj

private theorem resolvedAddr_mod4_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra) :
    (ra.realEa ρ).toNat % 4 = ra.shadowEa.toNat % 4 := by
  cases ra with
  | static a => rfl
  | rel id off sa =>
    rcases hval with ⟨rfl, r, hlu, hact, hbound⟩
    obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu
    subst hid
    have hrv := h.mmapsWf.1 r hmem
    have hrb := h.placementOk.2.2.2.2.1 r hmem hact
    have hre : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold Arm64.USER_VA_LIMIT at hrb; omega)]
    have hsh : (shadowBaseOfId r.id + off).toNat = (shadowBaseOfId r.id).toNat + off.toNat :=
      shadowBaseOfId_add_bv_toNat hrv.1 (Nat.le_trans (by omega) hrv.2.2.2)
    have hsh0 : (shadowBaseOfId r.id).toNat % 4 = 0 := by
      unfold shadowBaseOfId SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE
      rw [BitVec.toNat_ofNat]
      have hlt : 2 ^ 49 + r.id * 2 ^ 29 < 2 ^ 64 := by
        have hid_lt := hrv.1; unfold MAX_MMAP_REGIONS at hid_lt; omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have hre0 : (ρ r.id).toNat % 4 = 0 := by
      have hpg := hrb.2.2.2.1
      unfold AsmCore.PAGE_SIZE at hpg
      omega
    dsimp only [ResolvedAddr.realEa, ResolvedAddr.shadowEa]
    rw [hre, hsh]
    omega

/-! ### `SigStateInvState` Preservation & Signal OS Field-Update Agreement Lemmas -/

private theorem bv64_and_mask_zero_of_zero {a b c : BitVec 64} (h : a &&& c = 0#64) :
    (a &&& b) &&& c = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_zero, Bool.and_eq_false_iff] at hi' ⊢
  rcases hi' with ha | hc
  · exact Or.inl (by simp [ha])
  · exact Or.inr hc

private theorem bv64_or_sigabrt_and_not_mask {pend mask : BitVec 64}
    (h1 : pend &&& ~~~mask = 0#64) (hblk : mask &&& AsmCore.SIGABRT_MASK ≠ 0#64) :
    (pend ||| AsmCore.SIGABRT_MASK) &&& ~~~mask = 0#64 := by
  have hmaskZero : ∀ j : Fin 64, j.val ≠ 5 → (AsmCore.SIGABRT_MASK : BitVec 64)[j.val] = false := by
    decide
  have hbit5 : mask[5] = true := by
    cases hm : mask[5] with
    | true => rfl
    | false =>
      exfalso
      apply hblk
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_zero]
      by_cases hi5 : i = 5
      · subst hi5; simp [hm]
      · simp [hmaskZero ⟨i, hi⟩ hi5]
  ext i hi
  have hi1 := congrArg (fun x : BitVec 64 => x[i]) h1
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
    BitVec.getElem_zero] at hi1 ⊢
  by_cases hi5 : i = 5
  · subst hi5; simp [hbit5]
  · simpa [hmaskZero ⟨i, hi⟩ hi5] using hi1

private theorem bv64_or_sigabrt_and_not_bit {pend : BitVec 64}
    (h2 : pend &&& ~~~AsmCore.SIGABRT_MASK = 0#64) :
    (pend ||| AsmCore.SIGABRT_MASK) &&& ~~~AsmCore.SIGABRT_MASK = 0#64 := by
  ext i hi
  have hi2 := congrArg (fun x : BitVec 64 => x[i]) h2
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
    BitVec.getElem_zero] at hi2 ⊢
  cases hbit : (AsmCore.SIGABRT_MASK : BitVec 64)[i] <;> simp_all

private theorem sigStateInvState_queue_sigabrt {s : Arm64.State}
    (hsig : AtomSep.SigStateInvState s)
    (hblk : s.os.sigMask &&& AsmCore.SIGABRT_MASK ≠ 0#64) :
    AtomSep.SigStateInvState
      { s with os := s.os.setSigPending (s.os.sigPending ||| AsmCore.SIGABRT_MASK) } :=
  ⟨bv64_or_sigabrt_and_not_mask hsig.1 hblk, bv64_or_sigabrt_and_not_bit hsig.2.1, hsig.2.2⟩

private theorem sigStateInvState_clear_sigabrt {s : Arm64.State}
    (hsig : AtomSep.SigStateInvState s) (newMask : BitVec 64) :
    AtomSep.SigStateInvState
      { s with
        os := (s.os.setSigMask newMask).setSigPending
          (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) } := by
  have hzero : s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK = 0#64 := hsig.2.1
  refine ⟨?_, ?_, hsig.2.2⟩
  · dsimp only [Arm64.CpuState.sigPending, Arm64.CpuState.sigMask,
      AsmCore.LinuxOsState.setSigPending, AsmCore.LinuxOsState.setSigMask]
    rw [hzero]; simp
  · dsimp only [Arm64.CpuState.sigPending, AsmCore.LinuxOsState.setSigPending,
      AsmCore.LinuxOsState.setSigMask]
    rw [hzero]; simp

private theorem psSetSigAction_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (sig : BitVec 32) (act : AsmCore.SigAction) :
    (psSetSigAction ps sig act).Agrees ρ { s with os := s.os.setSigAction sig act } := by
  simp only [psSetSigAction, Arm64FastState.setSigAction, forceListSpine_eq]
  refine { h with sigActions := fun q => ?_ }
  dsimp only [AsmCore.LinuxOsState.setSigAction, Arm64FastState.getSigAction]
  rw [sigActionLookup_set, h.sigActions q]
  rfl

private theorem psWithSigAltStack_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (sas : AsmCore.SigAltStack) :
    (psWithSigAltStack ps sas).Agrees ρ { s with os := s.os.setSigAltStack sas } := by
  simp only [psWithSigAltStack, Arm64FastState.withSigAltStack]
  exact { h with sigAltStack := rfl }

private theorem psWithSigPending_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (p : BitVec 64)
    (hsig : AtomSep.SigStateInvState { s with os := s.os.setSigPending p }) :
    (psWithSigPending ps p).Agrees ρ { s with os := s.os.setSigPending p } := by
  simp only [psWithSigPending, Arm64FastState.withSigPending, forceBv64_eq]
  exact { h with sigPending := rfl, sigInv := hsig }

private theorem psWithSigMask_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (m : BitVec 64)
    (hsig : AtomSep.SigStateInvState { s with os := s.os.setSigMask m }) :
    (psWithSigMask ps m).Agrees ρ { s with os := s.os.setSigMask m } := by
  simp only [psWithSigMask, Arm64FastState.withSigMask, forceBv64_eq]
  exact { h with sigMask := rfl, sigInv := hsig }

private theorem psWithSigMaskPending_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (m p : BitVec 64)
    (hsig : AtomSep.SigStateInvState { s with os := (s.os.setSigMask m).setSigPending p }) :
    (psWithSigPending (psWithSigMask ps m) p).Agrees ρ
      { s with os := (s.os.setSigMask m).setSigPending p } := by
  simp only [psWithSigPending, psWithSigMask, Arm64FastState.withSigPending,
    Arm64FastState.withSigMask, forceBv64_eq]
  exact { h with sigMask := rfl, sigPending := rfl, sigInv := hsig }

@[simp] private theorem sigRetConc_guardedStatic (ps : Arm64PartialFastState) (v : BitVec 64) :
    (sigRetConc ps v).guardedStatic = ps.guardedStatic := by
  simp [sigRetConc]

@[simp] private theorem sigRetConc_fs_mem (ps : Arm64PartialFastState) (v : BitVec 64) :
    (sigRetConc ps v).fs.mem = ps.fs.mem := by
  simp [sigRetConc]

@[simp] private theorem psSetSigAction_guardedStatic (ps : Arm64PartialFastState)
    (sig : BitVec 32) (act : AsmCore.SigAction) :
    (psSetSigAction ps sig act).guardedStatic = ps.guardedStatic := rfl

@[simp] private theorem psSetSigAction_fs_mem (ps : Arm64PartialFastState)
    (sig : BitVec 32) (act : AsmCore.SigAction) :
    (psSetSigAction ps sig act).fs.mem = ps.fs.mem := by
  simp [psSetSigAction, Arm64FastState.setSigAction, forceListSpine_eq]

@[simp] private theorem psWithSigAltStack_guardedStatic (ps : Arm64PartialFastState)
    (sas : AsmCore.SigAltStack) :
    (psWithSigAltStack ps sas).guardedStatic = ps.guardedStatic := rfl

@[simp] private theorem psWithSigAltStack_fs_mem (ps : Arm64PartialFastState)
    (sas : AsmCore.SigAltStack) :
    (psWithSigAltStack ps sas).fs.mem = ps.fs.mem := rfl

@[simp] private theorem psWithSigMask_guardedStatic (ps : Arm64PartialFastState) (m : BitVec 64) :
    (psWithSigMask ps m).guardedStatic = ps.guardedStatic := rfl

@[simp] private theorem psWithSigMask_fs_mem (ps : Arm64PartialFastState) (m : BitVec 64) :
    (psWithSigMask ps m).fs.mem = ps.fs.mem := by
  simp [psWithSigMask, Arm64FastState.withSigMask, forceBv64_eq]

@[simp] private theorem psWithSigPending_guardedStatic (ps : Arm64PartialFastState) (p : BitVec 64) :
    (psWithSigPending ps p).guardedStatic = ps.guardedStatic := rfl

@[simp] private theorem psWithSigPending_fs_mem (ps : Arm64PartialFastState) (p : BitVec 64) :
    (psWithSigPending ps p).fs.mem = ps.fs.mem := by
  simp [psWithSigPending, Arm64FastState.withSigPending, forceBv64_eq]

private theorem sig_guarded_of_same_mem {ps ps' : Arm64PartialFastState} {s s' : Arm64.State}
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hfm : ps'.fs.mem = ps.fs.mem)
    (hmem : s'.mem = s.mem) :
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) :=
  ⟨hgs, fun hgm =>
    ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
     GuardedPreserved.of_eq hmem⟩⟩

private theorem sig_guarded_of_write_post {ps0 ps1 ps' : Arm64PartialFastState}
    {m0 m1 m2 : AsmCore.Memory}
    (hgs1 : ps1.guardedStatic = ps0.guardedStatic)
    (hperm1 : ∀ a, ps1.fs.mem.perm a = ps0.fs.mem.perm a)
    (hgp1 : GuardedStaticMapped ps0 → GuardedPreserved ps0.guardedStatic m0 m1)
    (hgs2 : ps'.guardedStatic = ps1.guardedStatic)
    (hfm2 : ps'.fs.mem = ps1.fs.mem)
    (hmem : m2 = m1) :
    ps'.guardedStatic = ps0.guardedStatic ∧
    (GuardedStaticMapped ps0 →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps0.guardedStatic m0 m2) :=
  ⟨hgs2.trans hgs1, fun hgm =>
    ⟨guardedStaticMapped_of_same_perm (hgs2.trans hgs1)
      (fun a _ hm => by rw [hfm2, hperm1 a]; exact hm) hgm,
     hmem ▸ hgp1 hgm⟩⟩

/-! ### `Step` / `evalSvcRel` / `Arm64.Syscall.standard` Table-Dispatch Helpers -/

private theorem step_pureMem_svc_iff {s s' : Arm64.State}
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16)) :
    Arm64.Step Arm64.Program.pureMem s s' ↔ Arm64.evalSvcRel Arm64.Syscall.standard s s' := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ hf hnot =>
      rw [hfetch] at hf
      injection hf with heq
      exact absurd heq.symm hnot
    | exec_svc _ _ hsvc => exact hsvc
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · exact Arm64.Step.exec_svc hrun hfetch

private theorem wrapSvcState_eq_of_keepsFrozen {s sRaw : Arm64.State}
    (hkf : s.mem.KeepsFrozen sRaw.mem) (htpidr : sRaw.tpidrEl0 = s.tpidrEl0) :
    Arm64.wrapSvcState s sRaw = sRaw := by
  have hmem :
      (⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else sRaw.mem.cells a⟩ : AsmCore.Memory) =
        sRaw.mem := by
    cases hsm : sRaw.mem with
    | mk cells =>
      congr 1; funext a
      by_cases hf : (s.mem.perm a).frozen = true
      · simp only [hf, ↓reduceIte]
        have hfr : s.mem.Frozen a := by
          unfold AsmCore.Mem.Frozen
          unfold AsmCore.Mem.perm at hf ⊢
          cases hc : s.mem.cells a with
          | none => simp [hc] at hf
          | some cb =>
            rcases cb with ⟨_ | ⟨p, v⟩, b⟩
            · simp [hc] at hf
            · simp only [hc] at hf ⊢; exact hf
        have heq := keepsFrozen_cells_eq hkf hfr
        rw [hsm] at heq; exact heq.symm
      · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
  cases sRaw
  dsimp only [Arm64.wrapSvcState] at hmem htpidr ⊢
  simp only [hmem, htpidr]

private theorem step_of_evalSvcRel_det_guarded {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s sRaw : Arm64.State}
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hsvc : ∀ sr, Arm64.Syscall.standard s sr ↔ sr = sRaw)
    (hag' : ps'.Agrees ρ sRaw)
    (hkf : s.mem.KeepsFrozen sRaw.mem)
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0)
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hgm : GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem sRaw.mem) :
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) := by
  have hwrap : Arm64.wrapSvcState s sRaw = sRaw := wrapSvcState_eq_of_keepsFrozen hkf htpidr
  refine ⟨⟨{ sRaw with sve := s.sve }, (step_pureMem_svc_iff hrun hfetch).mpr
      ⟨sRaw, s.sve, (hsvc sRaw).mpr rfl, rfl, by rw [hwrap]⟩⟩,
    fun s' hstep => ?_⟩
  obtain ⟨sr, sve', hsr, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
  have hsr_eq : sr = sRaw := (hsvc sr).mp hsr
  subst hsr_eq
  rw [hwrap]
  exact ⟨ρ, hag'.setSve sve', hkf, hgs, hgm⟩

private theorem standard_dispatch_tkill {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_TKILL) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execTkill s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_tgkill {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_TGKILL) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execTgkill s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_sigaltstack {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_SIGALTSTACK) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execSigaltstack s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_rt_sigaction {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_RT_SIGACTION) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execRtSigaction s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_rt_sigprocmask {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_RT_SIGPROCMASK) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execRtSigprocmask s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    Arm64.SYS_RT_SIGPROCMASK, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_futex {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_FUTEX) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execFutex s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable, Arm64.Syscall.timeTable,
    Arm64.Syscall.randomTable, Arm64.Syscall.miscTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    Arm64.SYS_RT_SIGPROCMASK, Arm64.SYS_CLOCK_GETTIME, Arm64.SYS_GETRANDOM,
    Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_FUTEX, h, Arm64.SvcRel.ofFn]

/-! ## 4. Per-Syscall Soundness Proofs -/

/-! ### 4.1 `SYS_tkill` (`130`) & `SYS_tgkill` (`131`) -/

private theorem fastExecKillSigPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {sig : BitVec 32} {trapMsg : String}
    (h : ps.Agrees ρ s)
    (hstep : fastExecKillSigPartial ps sig = some ps') :
    let res : AsmCore.SyscallResult :=
      if sig.slt 0#32 || decide (sig.toNat > 64) then
        AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL)
      else if sig == 0#32 then
        AsmCore.SyscallResult.retVal s.mem s.os 0#64
      else if sig == AsmCore.LINUX_SIGABRT then
        if (s.os.sigMask &&& AsmCore.SIGABRT_MASK) != 0#64 then
          AsmCore.SyscallResult.retVal s.mem
            (s.os.setSigPending (s.os.sigPending ||| AsmCore.SIGABRT_MASK)) 0#64
        else
          let disp := (s.os.getSigAction AsmCore.LINUX_SIGABRT).handler
          if disp == AsmCore.SIG_DFL then
            AsmCore.SyscallResult.halt s.mem s.os (.Signaled 6#7)
          else if disp == AsmCore.SIG_IGN then
            AsmCore.SyscallResult.retVal s.mem s.os 0#64
          else AsmCore.SyscallResult.trap s.mem s.os trapMsg
      else AsmCore.SyscallResult.trap s.mem s.os trapMsg
    ps'.Agrees ρ (Arm64.applySyscallResult s res) ∧
      s.mem.KeepsFrozen (Arm64.applySyscallResult s res).mem ∧
      (Arm64.applySyscallResult s res).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.applySyscallResult s res).mem) := by
  dsimp only
  unfold fastExecKillSigPartial at hstep
  by_cases hbad : (sig.slt 0#32 || decide (sig.toNat > 64)) = true
  · simp only [hbad, ↓reduceIte] at hstep ⊢; injection hstep with hps'; subst hps'
    exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, trivial,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have hbadF := Bool.eq_false_iff.mpr hbad
  simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
  by_cases hz : (sig == 0#32) = true
  · simp only [hz, ↓reduceIte] at hstep ⊢; injection hstep with hps'; subst hps'
    exact ⟨sigRetConc_agrees h 0#64, keepsFrozen_refl s.mem, trivial,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have hzF := Bool.eq_false_iff.mpr hz
  simp only [hzF, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
  by_cases habrt : (sig == AsmCore.LINUX_SIGABRT) = true
  · simp only [habrt, ↓reduceIte] at hstep ⊢
    rw [h.sigMask]
    by_cases hblk : ((ps.fs.sigMask &&& AsmCore.SIGABRT_MASK) != 0#64) = true
    · simp only [hblk, ↓reduceIte] at hstep ⊢; injection hstep with hps'; subst hps'
      rw [h.sigPending]
      have hblk_ne : s.os.sigMask &&& AsmCore.SIGABRT_MASK ≠ 0#64 := by
        rw [h.sigMask]; exact bne_iff_ne.mp hblk
      have hinv := sigStateInvState_queue_sigabrt h.sigInv hblk_ne
      rw [h.sigPending] at hinv
      exact ⟨sigRetConc_agrees (psWithSigPending_agrees h _ hinv) 0#64,
        keepsFrozen_refl s.mem, trivial, sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · have hblkF := Bool.eq_false_iff.mpr hblk
      simp only [hblkF, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      have hact_eq : (s.os.getSigAction AsmCore.LINUX_SIGABRT).handler =
          (ps.fs.getSigAction AsmCore.LINUX_SIGABRT).handler := by
        simp [AsmCore.LinuxOsState.getSigAction, h.sigActions]
      rw [hact_eq]
      by_cases hdfl : ((ps.fs.getSigAction AsmCore.LINUX_SIGABRT).handler == AsmCore.SIG_DFL) = true
      · simp only [hdfl, ↓reduceIte] at hstep ⊢; injection hstep with hps'; subst hps'
        exact ⟨Arm64PartialFastState.setStatus_agrees h (.Signaled 6#7),
          keepsFrozen_refl s.mem, trivial, sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
      · have hdflF := Bool.eq_false_iff.mpr hdfl
        simp only [hdflF, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        by_cases hign : ((ps.fs.getSigAction AsmCore.LINUX_SIGABRT).handler == AsmCore.SIG_IGN) = true
        · simp only [hign, ↓reduceIte] at hstep ⊢; injection hstep with hps'; subst hps'
          exact ⟨sigRetConc_agrees h 0#64, keepsFrozen_refl s.mem, trivial,
            sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
        · simp only [Bool.eq_false_iff.mpr hign, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hstep
  · simp only [Bool.eq_false_iff.mpr habrt, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hstep

private theorem fastExecTkillPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecTkillPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execTkill s) ∧
      s.mem.KeepsFrozen (Arm64.execTkill s).mem ∧
      (Arm64.execTkill s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execTkill s).mem) := by
  unfold fastExecTkillPartial at hstep
  split at hstep
  · cases hstep
  rename_i ht0_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false (by simpa using ht0_f))
  dsimp only at hstep
  by_cases hle0 : (ps.fs.readReg32 .x0).sle 0#32 = true
  · simp only [hle0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execTkill s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
      unfold Arm64.execTkill AsmCore.execTkill Arm64.arm64Args; dsimp only; rw [hx0_eq, hle0]; rfl
    rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have hle0F := Bool.eq_false_iff.mpr hle0
  simp only [hle0F, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hne1 : (ps.fs.readReg32 .x0 != 1#32) = true
  · simp only [hne1, ↓reduceIte] at hstep
    by_cases hgt : decide ((ps.fs.readReg32 .x0).toNat > AsmCore.PID_MAX_LIMIT) = true
    · simp only [hgt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      have hexec : Arm64.execTkill s = (s.writeReg64 .x0 (-AsmCore.ESRCH)).advancePC := by
        unfold Arm64.execTkill AsmCore.execTkill Arm64.arm64Args; dsimp only
        rw [hx0_eq, hle0F, hne1]; simp only [Bool.false_eq_true, ↓reduceIte, of_decide_eq_true hgt]
        rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.ESRCH), keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · simp only [Bool.eq_false_iff.mpr hgt, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  have hne1F := Bool.eq_false_iff.mpr hne1
  simp only [hne1F, Bool.false_eq_true, ↓reduceIte] at hstep
  split at hstep
  · cases hstep
  rename_i ht1_f
  have hx1_eq : (s.readReg64 .x1).truncate 32 = ps.fs.readReg32 .x1 :=
    readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false (by simpa using ht1_f))
  have htail := fastExecKillSigPartial_sound (trapMsg := "unmodeled tkill") h hstep
  have hexec : Arm64.execTkill s =
      Arm64.applySyscallResult s
        (if (ps.fs.readReg32 .x1).slt 0#32 || decide ((ps.fs.readReg32 .x1).toNat > 64) then
          AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL)
        else if ps.fs.readReg32 .x1 == 0#32 then
          AsmCore.SyscallResult.retVal s.mem s.os 0#64
        else if ps.fs.readReg32 .x1 == AsmCore.LINUX_SIGABRT then
          if (s.os.sigMask &&& AsmCore.SIGABRT_MASK) != 0#64 then
            AsmCore.SyscallResult.retVal s.mem
              (s.os.setSigPending (s.os.sigPending ||| AsmCore.SIGABRT_MASK)) 0#64
          else
            let disp := (s.os.getSigAction AsmCore.LINUX_SIGABRT).handler
            if disp == AsmCore.SIG_DFL then
              AsmCore.SyscallResult.halt s.mem s.os (.Signaled 6#7)
            else if disp == AsmCore.SIG_IGN then
              AsmCore.SyscallResult.retVal s.mem s.os 0#64
            else AsmCore.SyscallResult.trap s.mem s.os "unmodeled tkill"
        else AsmCore.SyscallResult.trap s.mem s.os "unmodeled tkill") := by
    unfold Arm64.execTkill AsmCore.execTkill Arm64.arm64Args; dsimp only
    rw [hx0_eq, hx1_eq, hle0F, hne1F]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hexec]; exact htail

/-- Soundness of `fastExecTkillPartial` against `Arm64.execTkill`. -/
theorem fastExecTkillPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecTkillPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execTkill s) ∧
      s.mem.KeepsFrozen (Arm64.execTkill s).mem ∧
      (Arm64.execTkill s).tpidrEl0 = s.tpidrEl0 := by
  obtain ⟨h1, h2, h3, _, _⟩ := fastExecTkillPartial_guarded_sound h hstep
  exact ⟨h1, h2, h3⟩

private theorem fastExecTgkillPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecTgkillPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execTgkill s) ∧
      s.mem.KeepsFrozen (Arm64.execTgkill s).mem ∧
      (Arm64.execTgkill s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execTgkill s).mem) := by
  unfold fastExecTgkillPartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false htags_f.1)
  have hx1_eq : (s.readReg64 .x1).truncate 32 = ps.fs.readReg32 .x1 :=
    readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false htags_f.2)
  dsimp only at hstep
  by_cases hle0 : ((ps.fs.readReg32 .x1).sle 0#32 || (ps.fs.readReg32 .x0).sle 0#32) = true
  · simp only [hle0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execTgkill s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
      unfold Arm64.execTgkill AsmCore.execTgkill Arm64.arm64Args; dsimp only
      rw [hx0_eq, hx1_eq, hle0]; rfl
    rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have hle0F := Bool.eq_false_iff.mpr hle0
  simp only [hle0F, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases htid1 : (ps.fs.readReg32 .x1 != 1#32) = true
  · simp only [htid1, ↓reduceIte] at hstep
    by_cases hgt : decide ((ps.fs.readReg32 .x1).toNat > AsmCore.PID_MAX_LIMIT) = true
    · simp only [hgt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      have hexec : Arm64.execTgkill s = (s.writeReg64 .x0 (-AsmCore.ESRCH)).advancePC := by
        unfold Arm64.execTgkill AsmCore.execTgkill Arm64.arm64Args; dsimp only
        rw [hx0_eq, hx1_eq, hle0F, htid1]
        simp only [Bool.false_eq_true, ↓reduceIte, of_decide_eq_true hgt]; rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.ESRCH), keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · simp only [Bool.eq_false_iff.mpr hgt, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  have htid1F := Bool.eq_false_iff.mpr htid1
  simp only [htid1F, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases htgid1 : (ps.fs.readReg32 .x0 != 1#32) = true
  · simp only [htgid1, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execTgkill s = (s.writeReg64 .x0 (-AsmCore.ESRCH)).advancePC := by
      unfold Arm64.execTgkill AsmCore.execTgkill Arm64.arm64Args; dsimp only
      rw [hx0_eq, hx1_eq, hle0F, htid1F, htgid1]
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.ESRCH), keepsFrozen_refl s.mem, rfl,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have htgid1F := Bool.eq_false_iff.mpr htgid1
  simp only [htgid1F, Bool.false_eq_true, ↓reduceIte] at hstep
  split at hstep
  · cases hstep
  rename_i ht2_f
  have hx2_eq : (s.readReg64 .x2).truncate 32 = ps.fs.readReg32 .x2 :=
    readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false (by simpa using ht2_f))
  have htail := fastExecKillSigPartial_sound (trapMsg := "unmodeled tgkill") h hstep
  have hexec : Arm64.execTgkill s =
      Arm64.applySyscallResult s
        (if (ps.fs.readReg32 .x2).slt 0#32 || decide ((ps.fs.readReg32 .x2).toNat > 64) then
          AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL)
        else if ps.fs.readReg32 .x2 == 0#32 then
          AsmCore.SyscallResult.retVal s.mem s.os 0#64
        else if ps.fs.readReg32 .x2 == AsmCore.LINUX_SIGABRT then
          if (s.os.sigMask &&& AsmCore.SIGABRT_MASK) != 0#64 then
            AsmCore.SyscallResult.retVal s.mem
              (s.os.setSigPending (s.os.sigPending ||| AsmCore.SIGABRT_MASK)) 0#64
          else
            let disp := (s.os.getSigAction AsmCore.LINUX_SIGABRT).handler
            if disp == AsmCore.SIG_DFL then
              AsmCore.SyscallResult.halt s.mem s.os (.Signaled 6#7)
            else if disp == AsmCore.SIG_IGN then
              AsmCore.SyscallResult.retVal s.mem s.os 0#64
            else AsmCore.SyscallResult.trap s.mem s.os "unmodeled tgkill"
        else AsmCore.SyscallResult.trap s.mem s.os "unmodeled tgkill") := by
    unfold Arm64.execTgkill AsmCore.execTgkill Arm64.arm64Args; dsimp only
    rw [hx0_eq, hx1_eq, hx2_eq, hle0F, htid1F, htgid1F]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hexec]; exact htail

/-- Soundness of `fastExecTgkillPartial` against `Arm64.execTgkill`. -/
theorem fastExecTgkillPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecTgkillPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execTgkill s) ∧
      s.mem.KeepsFrozen (Arm64.execTgkill s).mem ∧
      (Arm64.execTgkill s).tpidrEl0 = s.tpidrEl0 := by
  obtain ⟨h1, h2, h3, _, _⟩ := fastExecTgkillPartial_guarded_sound h hstep
  exact ⟨h1, h2, h3⟩

/-! ### 4.2 `SYS_sigaltstack` (`132`) -/

private theorem fastExecSigaltstackWriteOld_sound {ρ : Nat → BitVec 64}
    {ps1 ps' : Arm64PartialFastState} {s1 : Arm64.State}
    {uossAddr actualUoss : BitVec 64} {uossTag : RegTag} {oldBytes : List (BitVec 8)}
    (h1 : ps1.Agrees ρ s1)
    (huoss_ag : uossTag.agrees ρ uossAddr actualUoss)
    (hlen24 : oldBytes.length = 24)
    (hw : fastExecSigaltstackWriteOld ps1 uossAddr uossTag oldBytes = some ps') :
    let res : AsmCore.SyscallResult :=
      if actualUoss == 0#64 then AsmCore.SyscallResult.retVal s1.mem s1.os 0#64
      else if !decide (actualUoss.toNat + 24 ≤ 2 ^ 64) || !s1.mem.canWrite actualUoss 24 then
        AsmCore.SyscallResult.retVal s1.mem s1.os AsmCore.EFAULT_RET
      else AsmCore.SyscallResult.retVal (s1.mem.writeBytes actualUoss oldBytes) s1.os 0#64
    ps'.Agrees ρ (Arm64.applySyscallResult s1 res) ∧
      s1.mem.KeepsFrozen (Arm64.applySyscallResult s1 res).mem ∧
      (Arm64.applySyscallResult s1 res).tpidrEl0 = s1.tpidrEl0 ∧
      ps'.guardedStatic = ps1.guardedStatic ∧
      (GuardedStaticMapped ps1 →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps1.guardedStatic s1.mem (Arm64.applySyscallResult s1 res).mem) := by
  dsimp only
  unfold fastExecSigaltstackWriteOld at hw
  by_cases hnull : (uossTag.isConc && uossAddr == 0#64) = true
  · simp only [hnull, ↓reduceIte] at hw; injection hw with hps'; subst hps'
    simp only [Bool.and_eq_true, beq_iff_eq] at hnull
    have htagc := regTag_eq_conc_of_isConc hnull.1
    rw [htagc, hnull.2] at huoss_ag
    rw [huoss_ag]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨sigRetConc_agrees h1 0#64, keepsFrozen_refl s1.mem, trivial,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have hnullF := Bool.eq_false_iff.mpr hnull
  simp only [hnullF, Bool.false_eq_true, ↓reduceIte] at hw
  have hnn : ¬ (uossTag.isConc = true ∧ uossAddr = 0#64) := by
    intro ⟨hc, hz⟩; exact hnull (by simp [hc, hz])
  cases hwb : ps1.writeBytesConcrete? uossAddr uossTag oldBytes with
  | some ps2 =>
    rw [hwb] at hw; dsimp only at hw; injection hw with hps'; subst hps'
    obtain ⟨hcw, hkf, hag2⟩ := ps1.writeBytesConcrete?_sound h1 huoss_ag hwb
    obtain ⟨hgs2, hperm2, hgp2⟩ := ps1.writeBytesConcrete?_guarded h1 huoss_ag hwb
    obtain ⟨hlim, hne0⟩ := writeBytesConcrete?_bounds h1 huoss_ag hwb
    rw [hlen24] at hcw hlim
    have hne : actualUoss ≠ 0#64 := hne0 (by omega) hnn
    have hbeqF : (actualUoss == 0#64) = false := beq_eq_false_iff_ne.mpr hne
    have hwrap : decide (actualUoss.toNat + 24 ≤ 2 ^ 64) = true :=
      decide_eq_true (by unfold Arm64.USER_VA_LIMIT at hlim; omega)
    simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, hwrap, hcw, Bool.not_true, Bool.or_self]
    exact ⟨sigRetConc_agrees hag2 0#64, hkf, trivial,
      sig_guarded_of_write_post hgs2 hperm2 hgp2
        (sigRetConc_guardedStatic ps2 0#64) (sigRetConc_fs_mem ps2 0#64) rfl⟩
  | none =>
    rw [hwb] at hw; dsimp only at hw
    by_cases hef : (uossTag.isConc && decide (uossAddr.toNat + 24 > Arm64.USER_VA_LIMIT)) = true
    · simp only [hef, ↓reduceIte] at hw; injection hw with hps'; subst hps'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hef
      have htagc := regTag_eq_conc_of_isConc hef.1
      rw [htagc] at huoss_ag; rw [huoss_ag]
      have hne : uossAddr ≠ 0#64 := fun h0 => hnn ⟨hef.1, h0⟩
      have hbeqF : (uossAddr == 0#64) = false := beq_eq_false_iff_ne.mpr hne
      have hefCond := efault_write_cond_of_gt_userVa h1.userVa (by decide) hef.2
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, hefCond]
      exact ⟨sigRetConc_agrees h1 AsmCore.EFAULT_RET, keepsFrozen_refl s1.mem, trivial,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · simp only [Bool.eq_false_iff.mpr hef, Bool.false_eq_true, ↓reduceIte] at hw; cases hw

private theorem fastExecSigaltstackPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecSigaltstackPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execSigaltstack s) ∧
      s.mem.KeepsFrozen (Arm64.execSigaltstack s).mem ∧
      (Arm64.execSigaltstack s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execSigaltstack s).mem) := by
  unfold fastExecSigaltstackPartial at hstep
  dsimp only at hstep
  have holdLen : (ps.fs.sigAltStack.toBytes ps.fs.sp).length = 24 := by
    simp [AsmCore.SigAltStack.toBytes, AsmCore.leBytes64, AsmCore.leBytes32]
  by_cases hnull : ((ps.getGprTag .x0).isConc && ps.fs.readReg64 .x0 == 0#64) = true
  · simp only [hnull, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, beq_iff_eq] at hnull
    have ht0 := regTag_eq_conc_of_isConc hnull.1
    have hx0_eq : s.readReg64 .x0 = 0#64 := by
      have := h.readReg64_agrees .x0; rw [ht0, hnull.2] at this; exact this
    have htail := fastExecSigaltstackWriteOld_sound h (h.readReg64_agrees .x1) holdLen hstep
    have hexec : Arm64.execSigaltstack s =
        Arm64.applySyscallResult s
          (if s.readReg64 .x1 == 0#64 then AsmCore.SyscallResult.retVal s.mem s.os 0#64
           else if !decide ((s.readReg64 .x1).toNat + 24 ≤ 2 ^ 64) ||
               !s.mem.canWrite (s.readReg64 .x1) 24 then
             AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET
           else
             AsmCore.SyscallResult.retVal
               (s.mem.writeBytes (s.readReg64 .x1) (ps.fs.sigAltStack.toBytes ps.fs.sp)) s.os 0#64) := by
      unfold Arm64.execSigaltstack AsmCore.execSigaltstack Arm64.arm64Args; dsimp only
      rw [hx0_eq, h.sigAltStack, h.sp]
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [hexec]; exact htail
  have hnullF := Bool.eq_false_iff.mpr hnull
  simp only [hnullF, Bool.false_eq_true, ↓reduceIte] at hstep
  have hnn : ¬ ((ps.getGprTag .x0).isConc = true ∧ ps.fs.readReg64 .x0 = 0#64) := by
    intro ⟨hc, hz⟩; exact hnull (by simp [hc, hz])
  cases hres : ps.resolvePtr (ps.fs.readReg64 .x0) (ps.getGprTag .x0) 24 with
  | none =>
    rw [hres] at hstep; dsimp only at hstep
    by_cases hef : ((ps.getGprTag .x0).isConc &&
        decide ((ps.fs.readReg64 .x0).toNat + 24 > Arm64.USER_VA_LIMIT)) = true
    · simp only [hef, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hef
      have ht0 := regTag_eq_conc_of_isConc hef.1
      have hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0 := by
        have := h.readReg64_agrees .x0; rwa [ht0] at this
      have hne0 : ps.fs.readReg64 .x0 ≠ 0#64 := fun h0 => hnn ⟨hef.1, h0⟩
      have hbne : (ps.fs.readReg64 .x0 != 0#64) = true := bne_iff_ne.mpr hne0
      have hefCond := efault_read_cond_of_gt_userVa h.userVa (by decide) hef.2
      have hexec : Arm64.execSigaltstack s = (s.writeReg64 .x0 AsmCore.EFAULT_RET).advancePC := by
        unfold Arm64.execSigaltstack AsmCore.execSigaltstack Arm64.arm64Args; dsimp only
        rw [hx0_eq, hbne, hefCond]; rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · simp only [Bool.eq_false_iff.mpr hef, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  | some ra =>
    rw [hres] at hstep; dsimp only at hstep
    obtain ⟨hsh, hre, hval⟩ := ps.resolvePtr_sound hres (h.readReg64_agrees .x0)
    have hlim := resolvedAddr_realEa_add_le_userVaLimit h hval
    have hne0 : s.readReg64 .x0 ≠ 0#64 :=
      resolvedAddr_realEa_ne_zero h (by decide) hnn hres (h.readReg64_agrees .x0)
    have hbeqF : (s.readReg64 .x0 == 0#64) = false := beq_eq_false_iff_ne.mpr hne0
    have hbneT : (s.readReg64 .x0 != 0#64) = true := bne_iff_ne.mpr hne0
    have hwrap : decide ((s.readReg64 .x0).toNat + 24 ≤ 2 ^ 64) = true :=
      decide_eq_true (by rw [← hre]; unfold Arm64.USER_VA_LIMIT at hlim; omega)
    by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa 24 = true
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcr
      rw [hre] at hscr
      have hallR : s.mem.allPerm (·.r) (s.readReg64 .x0) 24 = true :=
        ((Bool.and_eq_true _ _).mp (by simpa [AsmCore.Mem.canRead] using hscr)).1
      by_cases hon : ps.fs.sigAltStack.onSigStack ps.fs.sp = true
      · simp only [hon, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execSigaltstack s = (s.writeReg64 .x0 (-AsmCore.EPERM)).advancePC := by
          unfold Arm64.execSigaltstack AsmCore.execSigaltstack Arm64.arm64Args; dsimp only
          rw [hbneT, hwrap, hallR, hscr, h.sigAltStack, h.sp, hon]
          simp only [Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true,
            Bool.and_true, ↓reduceIte]; rfl
        rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EPERM), keepsFrozen_refl s.mem, rfl,
          sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
      have honF := Bool.eq_false_iff.mpr hon
      simp only [honF, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hflc : ps.memTags.isRangeAllConc (ra.shadowEa + 8#64) 4 = true
      · simp only [hflc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        have hfl_eq : s.mem.read32 (s.readReg64 .x0 + 8#64) = ps.fs.mem.read32 (ra.shadowEa + 8#64) := by
          rw [← hre]; exact read32_eq_of_resolvedAddr_conc hbytes (by omega) hflc
        generalize hfl_def : ps.fs.mem.read32 (ra.shadowEa + 8#64) = ssFlags at hstep hfl_eq
        generalize hmd_def : (ssFlags &&& ~~~AsmCore.SS_AUTODISARM) = ssMode at hstep
        by_cases hbadm : (ssMode != AsmCore.SS_DISABLE && ssMode != AsmCore.SS_ONSTACK &&
            ssMode != 0#32) = true
        · simp only [hbadm, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execSigaltstack s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
            unfold Arm64.execSigaltstack AsmCore.execSigaltstack Arm64.arm64Args; dsimp only
            rw [hbneT, hwrap, hallR, hscr, h.sigAltStack, h.sp, honF, hfl_eq, hmd_def]
            simp only [Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true,
              Bool.true_and, ↓reduceIte] at hbadm ⊢
            simp only [Bool.and_eq_true] at hbadm
            simp only [hbadm.1.1, hbadm.1.2, hbadm.2, Bool.and_self, ↓reduceIte]; rfl
          rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
            sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
        have hbadmF := Bool.eq_false_iff.mpr hbadm
        simp only [hbadmF, Bool.false_eq_true, ↓reduceIte] at hstep
        have hbadm_arg : (true && ssMode != AsmCore.SS_DISABLE && ssMode != AsmCore.SS_ONSTACK &&
            ssMode != 0#32) = false := by
          simpa [Bool.true_and] using hbadmF
        by_cases hdis : (ssMode == AsmCore.SS_DISABLE) = true
        · simp only [hdis, ↓reduceIte] at hstep
          let s1 : Arm64.State := { s with os := s.os.setSigAltStack { ssFlags := ssFlags } }
          have h1 : (psWithSigAltStack ps { ssFlags := ssFlags }).Agrees ρ s1 :=
            psWithSigAltStack_agrees h { ssFlags := ssFlags }
          have htail := fastExecSigaltstackWriteOld_sound h1 (h1.readReg64_agrees .x1) holdLen hstep
          have hdis_bne : (ssMode != AsmCore.SS_DISABLE) = false := by
            rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp hdis
          have hsp_on : s.os.sigAltStack.onSigStack s.sp = false := by
            rw [h.sigAltStack, h.sp]; exact honF
          have htoB : s.os.sigAltStack.toBytes s.sp = ps.fs.sigAltStack.toBytes ps.fs.sp := by
            rw [h.sigAltStack, h.sp]
          have hexec : Arm64.execSigaltstack s =
              Arm64.applySyscallResult s1
                (if s1.readReg64 .x1 == 0#64 then AsmCore.SyscallResult.retVal s1.mem s1.os 0#64
                 else if !decide ((s1.readReg64 .x1).toNat + 24 ≤ 2 ^ 64) ||
                     !s1.mem.canWrite (s1.readReg64 .x1) 24 then
                   AsmCore.SyscallResult.retVal s1.mem s1.os AsmCore.EFAULT_RET
                 else
                   AsmCore.SyscallResult.retVal
                     (s1.mem.writeBytes (s1.readReg64 .x1) (ps.fs.sigAltStack.toBytes ps.fs.sp))
                     s1.os 0#64) := by
            unfold Arm64.execSigaltstack AsmCore.execSigaltstack Arm64.arm64Args; dsimp only [s1]
            rw [hbneT, hbeqF, hwrap, hallR, hscr, hsp_on, htoB, hfl_eq, hmd_def,
              hbadm_arg, hdis_bne, hdis]
            simp only [Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hexec]; exact htail
        · have hdisF := Bool.eq_false_iff.mpr hdis
          simp only [hdisF, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hsp_sz : (ps.memTags.isRangeAllConc ra.shadowEa 8 &&
              ps.memTags.isRangeAllConc (ra.shadowEa + 16#64) 8) = true
          · simp only [hsp_sz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            simp only [Bool.and_eq_true] at hsp_sz
            have hsp_eq : s.mem.read64 (s.readReg64 .x0) = ps.fs.mem.read64 ra.shadowEa := by
              rw [← hre]
              simpa [BitVec.add_zero] using
                read64_eq_of_resolvedAddr_conc hbytes (off := 0) (by omega)
                  (by simpa [BitVec.add_zero] using hsp_sz.1)
            have hsz_eq : s.mem.read64 (s.readReg64 .x0 + 16#64) =
                ps.fs.mem.read64 (ra.shadowEa + 16#64) := by
              rw [← hre]; exact read64_eq_of_resolvedAddr_conc hbytes (by omega) hsp_sz.2
            have hmin_eq : Arm64.arm64Abi.minSigStkSz.toNat = Arm64.MINSIGSTKSZ := by
              unfold Arm64.arm64Abi Arm64.MINSIGSTKSZ; decide
            have hdis_bne : (ssMode != AsmCore.SS_DISABLE) = true := by
              rw [bne_iff_ne]; exact beq_eq_false_iff_ne.mp hdisF
            generalize hsp_def : ps.fs.mem.read64 ra.shadowEa = ssSp at hstep hsp_eq
            generalize hsz_def : ps.fs.mem.read64 (ra.shadowEa + 16#64) = ssSize at hstep hsz_eq
            by_cases hnomem : (decide (ssSize.toNat < Arm64.MINSIGSTKSZ) &&
                ps.fs.sigAltStack != { sp := ssSp, size := ssSize, ssFlags := ssFlags }) = true
            · simp only [hnomem, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
              have hnomem' : (true && true && decide (ssSize.toNat < Arm64.MINSIGSTKSZ) &&
                  ps.fs.sigAltStack != { sp := ssSp, size := ssSize, ssFlags := ssFlags }) = true := by
                simpa [Bool.true_and] using hnomem
              have hexec : Arm64.execSigaltstack s = (s.writeReg64 .x0 (-AsmCore.ENOMEM)).advancePC := by
                unfold Arm64.execSigaltstack AsmCore.execSigaltstack Arm64.arm64Args; dsimp only
                rw [hbneT, hwrap, hallR, hscr, h.sigAltStack, h.sp, honF, hfl_eq, hsp_eq, hsz_eq,
                  hmd_def, hbadm_arg, hdis_bne, hmin_eq, hnomem']
                simp only [Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rfl
              rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.ENOMEM), keepsFrozen_refl s.mem, rfl,
                sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
            · have hnomemF := Bool.eq_false_iff.mpr hnomem
              simp only [hnomemF, Bool.false_eq_true, ↓reduceIte] at hstep
              have hnomemF' : (true && true && decide (ssSize.toNat < Arm64.MINSIGSTKSZ) &&
                  ps.fs.sigAltStack != { sp := ssSp, size := ssSize, ssFlags := ssFlags }) = false := by
                simpa [Bool.true_and] using hnomemF
              let newSas : AsmCore.SigAltStack :=
                { sp := ssSp, size := ssSize, ssFlags := ssFlags }
              let s1 : Arm64.State := { s with os := s.os.setSigAltStack newSas }
              have h1 : (psWithSigAltStack ps newSas).Agrees ρ s1 :=
                psWithSigAltStack_agrees h newSas
              have htail := fastExecSigaltstackWriteOld_sound h1 (h1.readReg64_agrees .x1) holdLen hstep
              have hsp_on : s.os.sigAltStack.onSigStack s.sp = false := by
                rw [h.sigAltStack, h.sp]; exact honF
              have htoB : s.os.sigAltStack.toBytes s.sp = ps.fs.sigAltStack.toBytes ps.fs.sp := by
                rw [h.sigAltStack, h.sp]
              have hexec : Arm64.execSigaltstack s =
                  Arm64.applySyscallResult s1
                    (if s1.readReg64 .x1 == 0#64 then AsmCore.SyscallResult.retVal s1.mem s1.os 0#64
                     else if !decide ((s1.readReg64 .x1).toNat + 24 ≤ 2 ^ 64) ||
                         !s1.mem.canWrite (s1.readReg64 .x1) 24 then
                       AsmCore.SyscallResult.retVal s1.mem s1.os AsmCore.EFAULT_RET
                     else
                       AsmCore.SyscallResult.retVal
                         (s1.mem.writeBytes (s1.readReg64 .x1) (ps.fs.sigAltStack.toBytes ps.fs.sp))
                         s1.os 0#64) := by
                unfold Arm64.execSigaltstack AsmCore.execSigaltstack Arm64.arm64Args; dsimp only [s1]
                rw [hbneT, hbeqF, hwrap, hallR, hscr, hsp_on, htoB, h.sigAltStack, hfl_eq, hsp_eq,
                  hsz_eq, hmd_def, hbadm_arg, hdis_bne, hmin_eq, hnomemF', hdisF]
                simp only [Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rfl
              rw [hexec]; exact htail
          · simp only [Bool.eq_false_iff.mpr hsp_sz, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [Bool.eq_false_iff.mpr hflc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
    · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep

/-- Soundness of `fastExecSigaltstackPartial` against `Arm64.execSigaltstack`. -/
theorem fastExecSigaltstackPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecSigaltstackPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execSigaltstack s) ∧
      s.mem.KeepsFrozen (Arm64.execSigaltstack s).mem ∧
      (Arm64.execSigaltstack s).tpidrEl0 = s.tpidrEl0 := by
  obtain ⟨h1, h2, h3, _, _⟩ := fastExecSigaltstackPartial_guarded_sound h hstep
  exact ⟨h1, h2, h3⟩

/-! ### 4.3 `SYS_rt_sigaction` (`134`) -/

private theorem fastExecRtSigactionWriteOld_sound {ρ : Nat → BitVec 64}
    {ps1 ps' : Arm64PartialFastState} {s1 : Arm64.State}
    {oldactAddr actualOldact : BitVec 64} {oldactTag : RegTag} {old : AsmCore.SigAction}
    (h1 : ps1.Agrees ρ s1)
    (hold_ag : oldactTag.agrees ρ oldactAddr actualOldact)
    (hw : fastExecRtSigactionWriteOld ps1 oldactAddr oldactTag old = some ps') :
    let res : AsmCore.SyscallResult :=
      if actualOldact == 0#64 then AsmCore.SyscallResult.retVal s1.mem s1.os 0#64
      else if !decide (actualOldact.toNat + 32 ≤ 2 ^ 64) || !s1.mem.canWrite actualOldact 32 then
        AsmCore.SyscallResult.retVal s1.mem s1.os AsmCore.EFAULT_RET
      else AsmCore.SyscallResult.retVal (s1.mem.writeBytes actualOldact old.toBytes) s1.os 0#64
    ps'.Agrees ρ (Arm64.applySyscallResult s1 res) ∧
      s1.mem.KeepsFrozen (Arm64.applySyscallResult s1 res).mem ∧
      (Arm64.applySyscallResult s1 res).tpidrEl0 = s1.tpidrEl0 ∧
      ps'.guardedStatic = ps1.guardedStatic ∧
      (GuardedStaticMapped ps1 →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps1.guardedStatic s1.mem (Arm64.applySyscallResult s1 res).mem) := by
  dsimp only
  unfold fastExecRtSigactionWriteOld at hw
  have hlen32 : old.toBytes.length = 32 := by
    simp [AsmCore.SigAction.toBytes, AsmCore.leBytes64]
  by_cases hnull : (oldactTag.isConc && oldactAddr == 0#64) = true
  · simp only [hnull, ↓reduceIte] at hw; injection hw with hps'; subst hps'
    simp only [Bool.and_eq_true, beq_iff_eq] at hnull
    have htagc := regTag_eq_conc_of_isConc hnull.1
    rw [htagc, hnull.2] at hold_ag
    rw [hold_ag]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨sigRetConc_agrees h1 0#64, keepsFrozen_refl s1.mem, trivial,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have hnullF := Bool.eq_false_iff.mpr hnull
  simp only [hnullF, Bool.false_eq_true, ↓reduceIte] at hw
  have hnn : ¬ (oldactTag.isConc = true ∧ oldactAddr = 0#64) := by
    intro ⟨hc, hz⟩; exact hnull (by simp [hc, hz])
  cases hwb : ps1.writeBytesConcrete? oldactAddr oldactTag old.toBytes with
  | some ps2 =>
    rw [hwb] at hw; dsimp only at hw; injection hw with hps'; subst hps'
    obtain ⟨hcw, hkf, hag2⟩ := ps1.writeBytesConcrete?_sound h1 hold_ag hwb
    obtain ⟨hgs2, hperm2, hgp2⟩ := ps1.writeBytesConcrete?_guarded h1 hold_ag hwb
    obtain ⟨hlim, hne0⟩ := writeBytesConcrete?_bounds h1 hold_ag hwb
    rw [hlen32] at hcw hlim
    have hne : actualOldact ≠ 0#64 := hne0 (by omega) hnn
    have hbeqF : (actualOldact == 0#64) = false := beq_eq_false_iff_ne.mpr hne
    have hwrap : decide (actualOldact.toNat + 32 ≤ 2 ^ 64) = true :=
      decide_eq_true (by unfold Arm64.USER_VA_LIMIT at hlim; omega)
    simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, hwrap, hcw, Bool.not_true, Bool.or_self]
    exact ⟨sigRetConc_agrees hag2 0#64, hkf, trivial,
      sig_guarded_of_write_post hgs2 hperm2 hgp2
        (sigRetConc_guardedStatic ps2 0#64) (sigRetConc_fs_mem ps2 0#64) rfl⟩
  | none =>
    rw [hwb] at hw; dsimp only at hw
    by_cases hef : (oldactTag.isConc && decide (oldactAddr.toNat + 32 > Arm64.USER_VA_LIMIT)) = true
    · simp only [hef, ↓reduceIte] at hw; injection hw with hps'; subst hps'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hef
      have htagc := regTag_eq_conc_of_isConc hef.1
      rw [htagc] at hold_ag; rw [hold_ag]
      have hne : oldactAddr ≠ 0#64 := fun h0 => hnn ⟨hef.1, h0⟩
      have hbeqF : (oldactAddr == 0#64) = false := beq_eq_false_iff_ne.mpr hne
      have hefCond := efault_write_cond_of_gt_userVa h1.userVa (by decide) hef.2
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, hefCond]
      exact ⟨sigRetConc_agrees h1 AsmCore.EFAULT_RET, keepsFrozen_refl s1.mem, trivial,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · simp only [Bool.eq_false_iff.mpr hef, Bool.false_eq_true, ↓reduceIte] at hw; cases hw

private theorem fastExecRtSigactionPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecRtSigactionPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execRtSigaction s) ∧
      s.mem.KeepsFrozen (Arm64.execRtSigaction s).mem ∧
      (Arm64.execRtSigaction s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execRtSigaction s).mem) := by
  unfold fastExecRtSigactionPartial at hstep
  by_cases ht3 : (ps.getGprTag .x3).isConc = false
  · simp only [ht3, Bool.not_false, ↓reduceIte] at hstep; cases hstep
  have ht3T : (ps.getGprTag .x3).isConc = true := Bool.eq_true_of_ne_false ht3
  simp only [ht3T, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  have hx3_eq : s.readReg64 .x3 = ps.fs.readReg64 .x3 := by
    have := h.readReg64_agrees .x3; rwa [regTag_eq_conc_of_isConc ht3T] at this
  by_cases hsz : (ps.fs.readReg64 .x3 != 8#64) = true
  · simp only [hsz, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execRtSigaction s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
      unfold Arm64.execRtSigaction AsmCore.execRtSigaction Arm64.arm64Args; dsimp only
      rw [hx3_eq, hsz]; rfl
    rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have hszF := Bool.eq_false_iff.mpr hsz
  simp only [hszF, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hnull : ((ps.getGprTag .x1).isConc && ps.fs.readReg64 .x1 == 0#64) = true
  · simp only [hnull, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, beq_iff_eq] at hnull
    have ht1 := regTag_eq_conc_of_isConc hnull.1
    have hx1_eq : s.readReg64 .x1 = 0#64 := by
      have := h.readReg64_agrees .x1; rw [ht1, hnull.2] at this; exact this
    split at hstep
    · cases hstep
    rename_i ht0_f
    have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
      readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false (by simpa using ht0_f))
    by_cases hbadsig : ((ps.fs.readReg32 .x0).sle 0#32 ||
        decide ((ps.fs.readReg32 .x0).toNat > 64)) = true
    · simp only [hbadsig, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      have hexec : Arm64.execRtSigaction s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
        unfold Arm64.execRtSigaction AsmCore.execRtSigaction Arm64.arm64Args; dsimp only
        rw [hx3_eq, hszF, hx1_eq, hx0_eq, hbadsig]
        simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    have hbadsigF := Bool.eq_false_iff.mpr hbadsig
    simp only [hbadsigF, Bool.false_eq_true, ↓reduceIte] at hstep
    have htail := fastExecRtSigactionWriteOld_sound h (h.readReg64_agrees .x2) hstep
    have hget_eq : s.os.getSigAction (ps.fs.readReg32 .x0) =
        ps.fs.getSigAction (ps.fs.readReg32 .x0) := by
      simp [AsmCore.LinuxOsState.getSigAction, h.sigActions]
    have hexec : Arm64.execRtSigaction s =
        Arm64.applySyscallResult s
          (if s.readReg64 .x2 == 0#64 then AsmCore.SyscallResult.retVal s.mem s.os 0#64
           else if !decide ((s.readReg64 .x2).toNat + 32 ≤ 2 ^ 64) ||
               !s.mem.canWrite (s.readReg64 .x2) 32 then
             AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET
           else
             AsmCore.SyscallResult.retVal
               (s.mem.writeBytes (s.readReg64 .x2)
                 (ps.fs.getSigAction (ps.fs.readReg32 .x0)).toBytes) s.os 0#64) := by
      unfold Arm64.execRtSigaction AsmCore.execRtSigaction Arm64.arm64Args; dsimp only
      rw [hx3_eq, hszF, hx1_eq, hx0_eq, hbadsigF, hget_eq]
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [hexec]; exact htail
  have hnullF := Bool.eq_false_iff.mpr hnull
  simp only [hnullF, Bool.false_eq_true, ↓reduceIte] at hstep
  have hnn : ¬ ((ps.getGprTag .x1).isConc = true ∧ ps.fs.readReg64 .x1 = 0#64) := by
    intro ⟨hc, hz⟩; exact hnull (by simp [hc, hz])
  cases hres : ps.resolvePtr (ps.fs.readReg64 .x1) (ps.getGprTag .x1) 32 with
  | none =>
    rw [hres] at hstep; dsimp only at hstep
    by_cases hef : ((ps.getGprTag .x1).isConc &&
        decide ((ps.fs.readReg64 .x1).toNat + 32 > Arm64.USER_VA_LIMIT)) = true
    · simp only [hef, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hef
      have ht1 := regTag_eq_conc_of_isConc hef.1
      have hx1_eq : s.readReg64 .x1 = ps.fs.readReg64 .x1 := by
        have := h.readReg64_agrees .x1; rwa [ht1] at this
      have hne0 : ps.fs.readReg64 .x1 ≠ 0#64 := fun h0 => hnn ⟨hef.1, h0⟩
      have hbne : (ps.fs.readReg64 .x1 != 0#64) = true := bne_iff_ne.mpr hne0
      have hefCond := efault_read_cond_of_gt_userVa h.userVa (by decide) hef.2
      have hexec : Arm64.execRtSigaction s = (s.writeReg64 .x0 AsmCore.EFAULT_RET).advancePC := by
        unfold Arm64.execRtSigaction AsmCore.execRtSigaction Arm64.arm64Args; dsimp only
        rw [hx3_eq, hszF, hx1_eq, hbne, hefCond]
        simp only [Bool.false_eq_true, Bool.and_self, ↓reduceIte]; rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · simp only [Bool.eq_false_iff.mpr hef, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  | some ra =>
    rw [hres] at hstep; dsimp only at hstep
    obtain ⟨hsh, hre, hval⟩ := ps.resolvePtr_sound hres (h.readReg64_agrees .x1)
    have hlim := resolvedAddr_realEa_add_le_userVaLimit h hval
    have hne0 : s.readReg64 .x1 ≠ 0#64 :=
      resolvedAddr_realEa_ne_zero h (by decide) hnn hres (h.readReg64_agrees .x1)
    have hbeqF : (s.readReg64 .x1 == 0#64) = false := beq_eq_false_iff_ne.mpr hne0
    have hbneT : (s.readReg64 .x1 != 0#64) = true := bne_iff_ne.mpr hne0
    have hwrap : decide ((s.readReg64 .x1).toNat + 32 ≤ 2 ^ 64) = true :=
      decide_eq_true (by rw [← hre]; unfold Arm64.USER_VA_LIMIT at hlim; omega)
    by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa 32 = true
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcr
      rw [hre] at hscr
      have hallR : s.mem.allPerm (·.r) (s.readReg64 .x1) 32 = true :=
        ((Bool.and_eq_true _ _).mp (by simpa [AsmCore.Mem.canRead] using hscr)).1
      split at hstep
      · cases hstep
      rename_i ht0_f
      have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
        readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false (by simpa using ht0_f))
      by_cases hbadsig : ((ps.fs.readReg32 .x0).sle 0#32 ||
          decide ((ps.fs.readReg32 .x0).toNat > 64)) = true
      · simp only [hbadsig, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execRtSigaction s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
          unfold Arm64.execRtSigaction AsmCore.execRtSigaction Arm64.arm64Args; dsimp only
          rw [hx3_eq, hszF, hbneT, hwrap, hallR, hscr, hx0_eq, hbadsig]
          simp only [Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
          sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
      have hbadsigF := Bool.eq_false_iff.mpr hbadsig
      simp only [hbadsigF, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hks : (ps.fs.readReg32 .x0 == AsmCore.LINUX_SIGKILL ||
          ps.fs.readReg32 .x0 == AsmCore.LINUX_SIGSTOP) = true
      · simp only [hks, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execRtSigaction s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
          unfold Arm64.execRtSigaction AsmCore.execRtSigaction Arm64.arm64Args; dsimp only
          rw [hx3_eq, hszF, hbneT, hwrap, hallR, hscr, hx0_eq, hbadsigF, hks]
          simp only [Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true,
            Bool.true_and, ↓reduceIte]; rfl
        rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
          sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
      have hksF := Bool.eq_false_iff.mpr hks
      simp only [hksF, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hconc32 : ps.memTags.isRangeAllConc ra.shadowEa 32 = true
      · simp only [hconc32, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        have hall32 := PartialMemTags.isRangeAllConc_sound hconc32
        have hr0 : s.mem.read64 (s.readReg64 .x1) = ps.fs.mem.read64 ra.shadowEa := by
          rw [← hre]
          simpa [BitVec.add_zero] using
            read64_eq_of_resolvedAddr_forall hbytes (off := 0) (by omega)
              (fun j hj => by simpa using hall32 j (by omega))
        have hr8 : s.mem.read64 (s.readReg64 .x1 + 8#64) = ps.fs.mem.read64 (ra.shadowEa + 8#64) := by
          rw [← hre]
          exact read64_eq_of_resolvedAddr_forall hbytes (by omega)
            (fun j hj => hall32 (8 + j) (by omega))
        have hr16 : s.mem.read64 (s.readReg64 .x1 + 16#64) =
            ps.fs.mem.read64 (ra.shadowEa + 16#64) := by
          rw [← hre]
          exact read64_eq_of_resolvedAddr_forall hbytes (by omega)
            (fun j hj => hall32 (16 + j) (by omega))
        have hr24 : s.mem.read64 (s.readReg64 .x1 + 24#64) =
            ps.fs.mem.read64 (ra.shadowEa + 24#64) := by
          rw [← hre]
          exact read64_eq_of_resolvedAddr_forall hbytes (by omega)
            (fun j hj => hall32 (24 + j) (by omega))
        generalize hh_def : ps.fs.mem.read64 ra.shadowEa = handler at hstep hr0
        by_cases hunmod : (handler != AsmCore.SIG_DFL && handler != AsmCore.SIG_IGN &&
            ps.fs.readReg32 .x0 != AsmCore.LINUX_SIGSEGV &&
            ps.fs.readReg32 .x0 != AsmCore.LINUX_SIGBUS) = true
        · simp only [hunmod, ↓reduceIte] at hstep; cases hstep
        have hunmodF := Bool.eq_false_iff.mpr hunmod
        simp only [hunmodF, Bool.false_eq_true, ↓reduceIte] at hstep
        have hunmodF' : (true && handler != AsmCore.SIG_DFL && handler != AsmCore.SIG_IGN &&
            ps.fs.readReg32 .x0 != AsmCore.LINUX_SIGSEGV &&
            ps.fs.readReg32 .x0 != AsmCore.LINUX_SIGBUS) = false := by
          simpa [Bool.true_and] using hunmodF
        let signum := ps.fs.readReg32 .x0
        let newAct : AsmCore.SigAction :=
          { handler := handler
            flags := ps.fs.mem.read64 (ra.shadowEa + 8#64) &&& Arm64.UAPI_SA_FLAGS
            restorer := ps.fs.mem.read64 (ra.shadowEa + 16#64)
            mask := ps.fs.mem.read64 (ra.shadowEa + 24#64) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK }
        have hget_eq : s.os.getSigAction signum = ps.fs.getSigAction signum := by
          simp [AsmCore.LinuxOsState.getSigAction, h.sigActions]
        let sAct : Arm64.State := { s with os := s.os.setSigAction signum newAct }
        have hAct : (psSetSigAction ps signum newAct).Agrees ρ sAct :=
          psSetSigAction_agrees h signum newAct
        by_cases hflush : (ps.fs.readReg32 .x0 == AsmCore.LINUX_SIGABRT && handler == AsmCore.SIG_IGN) = true
        · simp only [hflush, ↓reduceIte] at hstep
          have hinv1 : AtomSep.SigStateInvState
              { sAct with
                os := sAct.os.setSigPending
                  (sAct.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) } :=
            ⟨bv64_and_mask_zero_of_zero h.sigInv.1, bv64_and_mask_zero_of_zero h.sigInv.2.1, h.sigInv.2.2⟩
          let s1 : Arm64.State :=
            { sAct with
              os := sAct.os.setSigPending
                (sAct.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) }
          have h1 : (psWithSigPending (psSetSigAction ps signum newAct)
              ((psSetSigAction ps signum newAct).fs.sigPending &&& ~~~AsmCore.SIGABRT_MASK)).Agrees
              ρ s1 := by
            have := psWithSigPending_agrees hAct
              (sAct.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) hinv1
            simpa [s1, hAct.sigPending] using this
          have htail := fastExecRtSigactionWriteOld_sound h1 (h.readReg64_agrees .x2) hstep
          have hexec : Arm64.execRtSigaction s =
              Arm64.applySyscallResult s1
                (if s1.readReg64 .x2 == 0#64 then AsmCore.SyscallResult.retVal s1.mem s1.os 0#64
                 else if !decide ((s1.readReg64 .x2).toNat + 32 ≤ 2 ^ 64) ||
                     !s1.mem.canWrite (s1.readReg64 .x2) 32 then
                   AsmCore.SyscallResult.retVal s1.mem s1.os AsmCore.EFAULT_RET
                 else
                   AsmCore.SyscallResult.retVal
                     (s1.mem.writeBytes (s1.readReg64 .x2) (ps.fs.getSigAction signum).toBytes)
                     s1.os 0#64) := by
            unfold Arm64.execRtSigaction AsmCore.execRtSigaction Arm64.arm64Args Arm64.arm64Abi
            dsimp only [s1, sAct, signum, newAct]
            rw [hx3_eq, hszF, hbneT, hbeqF, hwrap, hallR, hscr, hx0_eq, hbadsigF, hksF,
              hr0, hr8, hr16, hr24, hunmodF', hget_eq, hflush]
            simp only [Bool.not_true, Bool.or_self, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hexec]
          obtain ⟨h1, h2, h3, hgs, hgm⟩ := htail
          refine ⟨h1, h2, h3, hgs, fun hm => hgm (guardedStaticMapped_of_same_perm (ps1 := ps) rfl ?_ hm)⟩
          intro a _ hpm
          rw [psWithSigPending_fs_mem, psSetSigAction_fs_mem]
          exact hpm
        · have hflushF := Bool.eq_false_iff.mpr hflush
          simp only [hflushF, Bool.false_eq_true, ↓reduceIte] at hstep
          have htail := fastExecRtSigactionWriteOld_sound hAct (h.readReg64_agrees .x2) hstep
          have hexec : Arm64.execRtSigaction s =
              Arm64.applySyscallResult sAct
                (if sAct.readReg64 .x2 == 0#64 then AsmCore.SyscallResult.retVal sAct.mem sAct.os 0#64
                 else if !decide ((sAct.readReg64 .x2).toNat + 32 ≤ 2 ^ 64) ||
                     !sAct.mem.canWrite (sAct.readReg64 .x2) 32 then
                   AsmCore.SyscallResult.retVal sAct.mem sAct.os AsmCore.EFAULT_RET
                 else
                   AsmCore.SyscallResult.retVal
                     (sAct.mem.writeBytes (sAct.readReg64 .x2) (ps.fs.getSigAction signum).toBytes)
                     sAct.os 0#64) := by
            unfold Arm64.execRtSigaction AsmCore.execRtSigaction Arm64.arm64Args Arm64.arm64Abi
            dsimp only [sAct, signum, newAct]
            rw [hx3_eq, hszF, hbneT, hbeqF, hwrap, hallR, hscr, hx0_eq, hbadsigF, hksF,
              hr0, hr8, hr16, hr24, hunmodF', hget_eq, hflushF]
            simp only [Bool.not_true, Bool.or_self, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hexec]
          obtain ⟨h1, h2, h3, hgs, hgm⟩ := htail
          refine ⟨h1, h2, h3, hgs, fun hm => hgm (guardedStaticMapped_of_same_perm (ps1 := ps) rfl ?_ hm)⟩
          intro a _ hpm
          rw [psSetSigAction_fs_mem]
          exact hpm
      · simp only [Bool.eq_false_iff.mpr hconc32, Bool.not_false, ↓reduceIte] at hstep; cases hstep
    · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep

/-- Soundness of `fastExecRtSigactionPartial` against `Arm64.execRtSigaction`. -/
theorem fastExecRtSigactionPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecRtSigactionPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execRtSigaction s) ∧
      s.mem.KeepsFrozen (Arm64.execRtSigaction s).mem ∧
      (Arm64.execRtSigaction s).tpidrEl0 = s.tpidrEl0 := by
  obtain ⟨h1, h2, h3, _, _⟩ := fastExecRtSigactionPartial_guarded_sound h hstep
  exact ⟨h1, h2, h3⟩

/-! ### 4.4 `SYS_rt_sigprocmask` (`135`) -/

private theorem fastExecRtSigprocmaskFinish_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {oldMask newMask : BitVec 64} {updateMask : Bool}
    {oldsetAddr actualOldset : BitVec 64} {oldsetTag : RegTag}
    (h : ps.Agrees ρ s)
    (hold_ag : oldsetTag.agrees ρ oldsetAddr actualOldset)
    (hfin : fastExecRtSigprocmaskFinish ps oldMask newMask updateMask oldsetAddr oldsetTag =
      some ps') :
    let os1 : AsmCore.LinuxOsState := if updateMask then s.os.setSigMask newMask else s.os
    let res : AsmCore.SyscallResult :=
      match
        if actualOldset == 0#64 then (s.mem, 0#64)
        else if !decide (actualOldset.toNat + 8 ≤ 2 ^ 64) || !s.mem.canWrite actualOldset 8 then
          (s.mem, AsmCore.EFAULT_RET)
        else (s.mem.writeBytes actualOldset (AsmCore.leBytes64 oldMask), 0#64) with
      | (mem2, ret2) =>
        let deliverable := os1.sigPending &&& ~~~os1.sigMask
        if deliverable == 0#64 then AsmCore.SyscallResult.retVal mem2 os1 ret2
        else if deliverable == AsmCore.SIGABRT_MASK then
          let os2 := os1.setSigPending (os1.sigPending &&& ~~~AsmCore.SIGABRT_MASK)
          let disp := (os2.getSigAction AsmCore.LINUX_SIGABRT).handler
          if disp == AsmCore.SIG_DFL then
            { mem := mem2, os := os2, status := .Signaled 6#7, ret := ret2 }
          else if disp == AsmCore.SIG_IGN then AsmCore.SyscallResult.retVal mem2 os2 ret2
          else
            { mem := mem2, os := os2,
              status := .Exception "unmodeled signal handler delivery", ret := ret2 }
        else
          { mem := mem2, os := os1,
            status := .Exception "unmodeled pending signal delivery", ret := ret2 }
    ps'.Agrees ρ (Arm64.applySyscallResult s res) ∧
      s.mem.KeepsFrozen (Arm64.applySyscallResult s res).mem ∧
      (Arm64.applySyscallResult s res).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.applySyscallResult s res).mem) := by
  dsimp only
  unfold fastExecRtSigprocmaskFinish at hfin
  dsimp only at hfin
  have hlen8 : (AsmCore.leBytes64 oldMask).length = 8 := by simp [AsmCore.leBytes64]
  have hstep2 :
      ∃ psW mem2 ret2,
        (if oldsetTag.isConc && oldsetAddr == 0#64 then some (ps, 0#64)
         else
           Option.casesOn (motive := fun _ => Option (Arm64PartialFastState × BitVec 64))
             (ps.writeBytesConcrete? oldsetAddr oldsetTag (AsmCore.leBytes64 oldMask))
             (if oldsetTag.isConc && decide (oldsetAddr.toNat + 8 > Arm64.USER_VA_LIMIT) then
               some (ps, AsmCore.EFAULT_RET)
              else none)
             fun psW => some (psW, 0#64)) = some (psW, ret2) ∧
        (if actualOldset == 0#64 then (s.mem, 0#64)
         else if !decide (actualOldset.toNat + 8 ≤ 2 ^ 64) || !s.mem.canWrite actualOldset 8 then
           (s.mem, AsmCore.EFAULT_RET)
         else (s.mem.writeBytes actualOldset (AsmCore.leBytes64 oldMask), 0#64)) = (mem2, ret2) ∧
        psW.Agrees ρ (s.setMem mem2) ∧
        s.mem.KeepsFrozen mem2 ∧
        psW.guardedStatic = ps.guardedStatic ∧
        (∀ a, psW.fs.mem.perm a = ps.fs.mem.perm a) ∧
        (GuardedStaticMapped ps → GuardedPreserved ps.guardedStatic s.mem mem2) := by
    by_cases hnull : (oldsetTag.isConc && oldsetAddr == 0#64) = true
    · simp only [hnull, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hnull
      have htagc := regTag_eq_conc_of_isConc hnull.1
      rw [htagc, hnull.2] at hold_ag; rw [hold_ag]
      exact ⟨ps, s.mem, 0#64, rfl, by simp, h, keepsFrozen_refl s.mem,
        rfl, fun _ => rfl, fun _ => GuardedPreserved.refl _ _⟩
    · have hnullF := Bool.eq_false_iff.mpr hnull
      simp only [hnullF, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
      have hnn : ¬ (oldsetTag.isConc = true ∧ oldsetAddr = 0#64) := by
        intro ⟨hc, hz⟩; exact hnull (by simp [hc, hz])
      cases hwb : ps.writeBytesConcrete? oldsetAddr oldsetTag (AsmCore.leBytes64 oldMask) with
      | some psW =>
        obtain ⟨hcw, hkf, hagW⟩ := ps.writeBytesConcrete?_sound h hold_ag hwb
        obtain ⟨hgsW, hpermW, hgpW⟩ := ps.writeBytesConcrete?_guarded h hold_ag hwb
        obtain ⟨hlim, hne0⟩ := writeBytesConcrete?_bounds h hold_ag hwb
        rw [hlen8] at hcw hlim
        have hne : actualOldset ≠ 0#64 := hne0 (by omega) hnn
        have hbeqF : (actualOldset == 0#64) = false := beq_eq_false_iff_ne.mpr hne
        have hwrap : decide (actualOldset.toNat + 8 ≤ 2 ^ 64) = true :=
          decide_eq_true (by unfold Arm64.USER_VA_LIMIT at hlim; omega)
        refine ⟨psW, s.mem.writeBytes actualOldset (AsmCore.leBytes64 oldMask), 0#64, rfl, ?_,
          hagW, hkf, hgsW, hpermW, hgpW⟩
        simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, hwrap, hcw, Bool.not_true, Bool.or_self]
      | none =>
        rw [hwb] at hfin
        dsimp only at hfin ⊢
        by_cases hef : (oldsetTag.isConc &&
            decide (oldsetAddr.toNat + 8 > Arm64.USER_VA_LIMIT)) = true
        · simp only [hef, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hef
          have htagc := regTag_eq_conc_of_isConc hef.1
          rw [htagc] at hold_ag; rw [hold_ag]
          have hne : oldsetAddr ≠ 0#64 := fun h0 => hnn ⟨hef.1, h0⟩
          have hbeqF : (oldsetAddr == 0#64) = false := beq_eq_false_iff_ne.mpr hne
          have hefCond := efault_write_cond_of_gt_userVa h.userVa (by decide) hef.2
          refine ⟨ps, s.mem, AsmCore.EFAULT_RET, rfl, ?_, h, keepsFrozen_refl s.mem,
            rfl, fun _ => rfl, fun _ => GuardedPreserved.refl _ _⟩
          simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, hefCond]
        · simp only [Bool.eq_false_iff.mpr hef, Bool.false_eq_true, ↓reduceIte] at hfin
          cases hfin
  obtain ⟨psW, mem2, ret2, hstep2_ps, hstep2_s, hagW, hkf, hgsW, hpermW, hgpW⟩ := hstep2
  rw [hstep2_ps] at hfin
  rw [hstep2_s]
  dsimp only at hfin ⊢
  let sW : Arm64.State := s.setMem mem2
  let os1 : AsmCore.LinuxOsState := if updateMask then s.os.setSigMask newMask else s.os
  let ps2 : Arm64PartialFastState := if updateMask then psWithSigMask psW newMask else psW
  have hps2_gs : ps2.guardedStatic = psW.guardedStatic := by
    dsimp only [ps2]; cases updateMask <;> simp
  have hps2_fm : ps2.fs.mem = psW.fs.mem := by
    dsimp only [ps2]; cases updateMask <;> simp
  have hpend_eq : os1.sigPending = ps2.fs.sigPending := by
    cases updateMask with
    | false => exact hagW.sigPending
    | true =>
      dsimp only [os1, ps2, psWithSigMask, Arm64FastState.withSigMask,
        AsmCore.LinuxOsState.setSigMask]
      simp only [↓reduceIte, forceBv64_eq]
      exact hagW.sigPending
  have hmask_eq : os1.sigMask = ps2.fs.sigMask := by
    cases updateMask with
    | false => exact hagW.sigMask
    | true =>
      dsimp only [os1, ps2, psWithSigMask, Arm64FastState.withSigMask,
        AsmCore.LinuxOsState.setSigMask]
      simp only [↓reduceIte, forceBv64_eq]
  have hdeliv_eq : os1.sigPending &&& ~~~os1.sigMask = ps2.fs.sigPending &&& ~~~ps2.fs.sigMask := by
    rw [hpend_eq, hmask_eq]
  change (let deliverable := ps2.fs.sigPending &&& ~~~ps2.fs.sigMask
    if deliverable == 0#64 then some (sigRetConc ps2 ret2)
    else if deliverable == AsmCore.SIGABRT_MASK then
      let ps3 := psWithSigPending ps2 (ps2.fs.sigPending &&& ~~~AsmCore.SIGABRT_MASK)
      let disp := (ps3.fs.getSigAction AsmCore.LINUX_SIGABRT).handler
      if disp == AsmCore.SIG_DFL then some ((sigRetConc ps3 ret2).setStatus (.Signaled 6#7))
      else if disp == AsmCore.SIG_IGN then some (sigRetConc ps3 ret2)
      else none
    else none) = some ps' at hfin
  dsimp only at hfin
  rw [hdeliv_eq]
  by_cases hdel0 : ((ps2.fs.sigPending &&& ~~~ps2.fs.sigMask) == 0#64) = true
  · simp only [hdel0, ↓reduceIte] at hfin ⊢; injection hfin with hps'; subst hps'
    have hinv1 : AtomSep.SigStateInvState { sW with os := os1 } := by
      refine ⟨?_, ?_, ?_⟩
      · change os1.sigPending &&& ~~~os1.sigMask = 0#64
        rw [hdeliv_eq]; exact beq_iff_eq.mp hdel0
      · change os1.sigPending &&& ~~~Arm64.SIGABRT_BIT = 0#64
        cases updateMask <;> exact hagW.sigInv.2.1
      · change os1.rlimits = {}
        cases updateMask <;> exact hagW.sigInv.2.2
    have hag2 : ps2.Agrees ρ { sW with os := os1 } := by
      cases updateMask with
      | false => exact hagW
      | true => exact psWithSigMask_agrees hagW newMask hinv1
    exact ⟨sigRetConc_agrees hag2 ret2, hkf, trivial,
      sig_guarded_of_write_post hgsW hpermW hgpW
        ((sigRetConc_guardedStatic ps2 ret2).trans hps2_gs)
        ((sigRetConc_fs_mem ps2 ret2).trans hps2_fm) rfl⟩
  have hdel0F := Bool.eq_false_iff.mpr hdel0
  simp only [hdel0F, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
  by_cases hdelA : ((ps2.fs.sigPending &&& ~~~ps2.fs.sigMask) == AsmCore.SIGABRT_MASK) = true
  · simp only [hdelA, ↓reduceIte] at hfin ⊢
    let os2 := os1.setSigPending (os1.sigPending &&& ~~~AsmCore.SIGABRT_MASK)
    let ps3 := psWithSigPending ps2 (ps2.fs.sigPending &&& ~~~AsmCore.SIGABRT_MASK)
    have hinv2 : AtomSep.SigStateInvState { sW with os := os2 } := by
      cases updateMask with
      | false =>
        have hzero : s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK = 0#64 := hagW.sigInv.2.1
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [os2, os1, Arm64.CpuState.sigPending, Arm64.CpuState.sigMask,
            AsmCore.LinuxOsState.setSigPending]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hzero]; simp
        · dsimp only [os2, os1, Arm64.CpuState.sigPending, AsmCore.LinuxOsState.setSigPending]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hzero]; simp
        · exact hagW.sigInv.2.2
      | true =>
        exact sigStateInvState_clear_sigabrt hagW.sigInv newMask
    have hag3 : ps3.Agrees ρ { sW with os := os2 } := by
      cases updateMask with
      | false =>
        have hpendF : psW.fs.sigPending = s.os.sigPending := hagW.sigPending.symm
        have hstep3 := psWithSigPending_agrees hagW (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) hinv2
        simpa [ps3, ps2, os2, os1, sW, hpendF] using hstep3
      | true =>
        have hpendT : (psWithSigMask psW newMask).fs.sigPending = s.os.sigPending := by
          simp only [psWithSigMask, Arm64FastState.withSigMask, forceBv64_eq]
          exact hagW.sigPending.symm
        have hstep3 := psWithSigMaskPending_agrees hagW newMask
          (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) hinv2
        simpa [ps3, ps2, os2, os1, sW, hpendT, AsmCore.LinuxOsState.setSigMask] using hstep3
    have hdisp_eq : (os2.getSigAction AsmCore.LINUX_SIGABRT).handler =
        (ps3.fs.getSigAction AsmCore.LINUX_SIGABRT).handler := by
      have := hag3.sigActions AsmCore.LINUX_SIGABRT
      simpa [AsmCore.LinuxOsState.getSigAction] using congrArg AsmCore.SigAction.handler this
    dsimp only [os2] at hdisp_eq ⊢
    rw [hdisp_eq]
    by_cases hdfl : ((ps3.fs.getSigAction AsmCore.LINUX_SIGABRT).handler == AsmCore.SIG_DFL) = true
    · simp only [ps3, hdfl, ↓reduceIte] at hfin ⊢; injection hfin with hps'; subst hps'
      have hag_ret := sigRetConc_agrees hag3 ret2
      have hag_sig := Arm64PartialFastState.setStatus_agrees hag_ret (.Signaled 6#7)
      exact ⟨hag_sig, hkf, trivial,
        sig_guarded_of_write_post hgsW hpermW hgpW
          ((Arm64PartialFastState.setStatus_guardedStatic (sigRetConc ps3 ret2) (.Signaled 6#7)).trans
            ((sigRetConc_guardedStatic ps3 ret2).trans
              ((psWithSigPending_guardedStatic ps2 _).trans hps2_gs)))
          ((Arm64PartialFastState.setStatus_fs_mem (sigRetConc ps3 ret2) (.Signaled 6#7)).trans
            ((sigRetConc_fs_mem ps3 ret2).trans
              ((psWithSigPending_fs_mem ps2 _).trans hps2_fm))) rfl⟩
    · have hdflF := Bool.eq_false_iff.mpr hdfl
      simp only [ps3, hdflF, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
      by_cases hign : ((ps3.fs.getSigAction AsmCore.LINUX_SIGABRT).handler == AsmCore.SIG_IGN) = true
      · simp only [ps3, hign, ↓reduceIte] at hfin ⊢; injection hfin with hps'; subst hps'
        exact ⟨sigRetConc_agrees hag3 ret2, hkf, trivial,
          sig_guarded_of_write_post hgsW hpermW hgpW
            ((sigRetConc_guardedStatic ps3 ret2).trans
              ((psWithSigPending_guardedStatic ps2 _).trans hps2_gs))
            ((sigRetConc_fs_mem ps3 ret2).trans
              ((psWithSigPending_fs_mem ps2 _).trans hps2_fm)) rfl⟩
      · simp only [ps3, Bool.eq_false_iff.mpr hign, Bool.false_eq_true, ↓reduceIte] at hfin
        cases hfin
  · simp only [Bool.eq_false_iff.mpr hdelA, Bool.false_eq_true, ↓reduceIte] at hfin
    cases hfin

private theorem fastExecRtSigprocmaskPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecRtSigprocmaskPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execRtSigprocmask s) ∧
      s.mem.KeepsFrozen (Arm64.execRtSigprocmask s).mem ∧
      (Arm64.execRtSigprocmask s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execRtSigprocmask s).mem) := by
  unfold fastExecRtSigprocmaskPartial at hstep
  by_cases ht3 : (ps.getGprTag .x3).isConc = false
  · simp only [ht3, Bool.not_false, ↓reduceIte] at hstep; cases hstep
  have ht3T : (ps.getGprTag .x3).isConc = true := Bool.eq_true_of_ne_false ht3
  simp only [ht3T, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  have hx3_eq : s.readReg64 .x3 = ps.fs.readReg64 .x3 := by
    have := h.readReg64_agrees .x3; rwa [regTag_eq_conc_of_isConc ht3T] at this
  by_cases hsz : (ps.fs.readReg64 .x3 != 8#64) = true
  · simp only [hsz, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execRtSigprocmask s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
      unfold Arm64.execRtSigprocmask AsmCore.execRtSigprocmask Arm64.arm64Args; dsimp only
      rw [hx3_eq, hsz]; rfl
    rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
      sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
  have hszF := Bool.eq_false_iff.mpr hsz
  simp only [hszF, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hnull : ((ps.getGprTag .x1).isConc && ps.fs.readReg64 .x1 == 0#64) = true
  · simp only [hnull, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, beq_iff_eq] at hnull
    have ht1 := regTag_eq_conc_of_isConc hnull.1
    have hx1_eq : s.readReg64 .x1 = 0#64 := by
      have := h.readReg64_agrees .x1; rw [ht1, hnull.2] at this; exact this
    have htail := fastExecRtSigprocmaskFinish_sound h (h.readReg64_agrees .x2) hstep
    have hexec : Arm64.execRtSigprocmask s =
        Arm64.applySyscallResult s
          (match
            if s.readReg64 .x2 == 0#64 then (s.mem, 0#64)
            else if !decide ((s.readReg64 .x2).toNat + 8 ≤ 2 ^ 64) ||
                !s.mem.canWrite (s.readReg64 .x2) 8 then
              (s.mem, AsmCore.EFAULT_RET)
            else (s.mem.writeBytes (s.readReg64 .x2) (AsmCore.leBytes64 ps.fs.sigMask), 0#64) with
          | (mem2, ret2) =>
            let deliverable := s.os.sigPending &&& ~~~s.os.sigMask
            if deliverable == 0#64 then AsmCore.SyscallResult.retVal mem2 s.os ret2
            else if deliverable == AsmCore.SIGABRT_MASK then
              let os2 := s.os.setSigPending (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK)
              let disp := (os2.getSigAction AsmCore.LINUX_SIGABRT).handler
              if disp == AsmCore.SIG_DFL then
                { mem := mem2, os := os2, status := .Signaled 6#7, ret := ret2 }
              else if disp == AsmCore.SIG_IGN then AsmCore.SyscallResult.retVal mem2 os2 ret2
              else
                { mem := mem2, os := os2,
                  status := .Exception "unmodeled signal handler delivery", ret := ret2 }
            else
              { mem := mem2, os := s.os,
                status := .Exception "unmodeled pending signal delivery", ret := ret2 }) := by
      unfold Arm64.execRtSigprocmask AsmCore.execRtSigprocmask Arm64.arm64Args; dsimp only
      have hle : AsmCore.leBytes64 s.os.sigMask = AsmCore.leBytes64 ps.fs.sigMask :=
        congrArg AsmCore.leBytes64 h.sigMask
      rw [hx3_eq, hszF, hx1_eq, hle]
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [hexec]; exact htail
  have hnullF := Bool.eq_false_iff.mpr hnull
  simp only [hnullF, Bool.false_eq_true, ↓reduceIte] at hstep
  have hnn : ¬ ((ps.getGprTag .x1).isConc = true ∧ ps.fs.readReg64 .x1 = 0#64) := by
    intro ⟨hc, hz⟩; exact hnull (by simp [hc, hz])
  cases hres : ps.resolvePtr (ps.fs.readReg64 .x1) (ps.getGprTag .x1) 8 with
  | none =>
    rw [hres] at hstep; dsimp only at hstep
    by_cases hef : ((ps.getGprTag .x1).isConc &&
        decide ((ps.fs.readReg64 .x1).toNat + 8 > Arm64.USER_VA_LIMIT)) = true
    · simp only [hef, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hef
      have ht1 := regTag_eq_conc_of_isConc hef.1
      have hx1_eq : s.readReg64 .x1 = ps.fs.readReg64 .x1 := by
        have := h.readReg64_agrees .x1; rwa [ht1] at this
      have hne0 : ps.fs.readReg64 .x1 ≠ 0#64 := fun h0 => hnn ⟨hef.1, h0⟩
      have hbne : (ps.fs.readReg64 .x1 != 0#64) = true := bne_iff_ne.mpr hne0
      have hexec : Arm64.execRtSigprocmask s = (s.writeReg64 .x0 AsmCore.EFAULT_RET).advancePC := by
        unfold Arm64.execRtSigprocmask AsmCore.execRtSigprocmask Arm64.arm64Args; dsimp only
        rw [hx3_eq, hszF, hx1_eq, hbne]
        by_cases hle64 : (ps.fs.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
        · have hallR := not_allPerm_r_of_gt_userVa h.userVa (by decide) hef.2 hle64
          simp only [hle64, decide_true, Bool.not_true, Bool.and_false, hallR, Bool.not_false,
            Bool.and_true, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [hle64, decide_false, Bool.not_false, Bool.and_true, Bool.false_eq_true,
            ↓reduceIte]; rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · simp only [Bool.eq_false_iff.mpr hef, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  | some ra =>
    rw [hres] at hstep; dsimp only at hstep
    obtain ⟨hsh, hre, hval⟩ := ps.resolvePtr_sound hres (h.readReg64_agrees .x1)
    have hlim := resolvedAddr_realEa_add_le_userVaLimit h hval
    have hne0 : s.readReg64 .x1 ≠ 0#64 :=
      resolvedAddr_realEa_ne_zero h (by decide) hnn hres (h.readReg64_agrees .x1)
    have hbeqF : (s.readReg64 .x1 == 0#64) = false := beq_eq_false_iff_ne.mpr hne0
    have hbneT : (s.readReg64 .x1 != 0#64) = true := bne_iff_ne.mpr hne0
    have hwrap : decide ((s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64) = true :=
      decide_eq_true (by rw [← hre]; unfold Arm64.USER_VA_LIMIT at hlim; omega)
    by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa 8 = true
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcr
      rw [hre] at hscr
      have hallR : s.mem.allPerm (·.r) (s.readReg64 .x1) 8 = true :=
        ((Bool.and_eq_true _ _).mp (by simpa [AsmCore.Mem.canRead] using hscr)).1
      split at hstep
      · cases hstep
      rename_i ht0_f
      have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
        readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false (by simpa using ht0_f))
      by_cases hbadhow : (ps.fs.readReg32 .x0 != 0#32 && ps.fs.readReg32 .x0 != 1#32 &&
          ps.fs.readReg32 .x0 != 2#32) = true
      · simp only [hbadhow, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hbadhow' : (true && ps.fs.readReg32 .x0 != 0#32 && ps.fs.readReg32 .x0 != 1#32 &&
            ps.fs.readReg32 .x0 != 2#32) = true := by simpa [Bool.true_and] using hbadhow
        have hexec : Arm64.execRtSigprocmask s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
          unfold Arm64.execRtSigprocmask AsmCore.execRtSigprocmask Arm64.arm64Args; dsimp only
          rw [hx3_eq, hszF, hbneT, hwrap, hallR, hscr, hx0_eq, hbadhow']
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
          sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
      have hbadhowF := Bool.eq_false_iff.mpr hbadhow
      simp only [hbadhowF, Bool.false_eq_true, ↓reduceIte] at hstep
      have hbadhowF' : (true && ps.fs.readReg32 .x0 != 0#32 && ps.fs.readReg32 .x0 != 1#32 &&
          ps.fs.readReg32 .x0 != 2#32) = false := by simpa [Bool.true_and] using hbadhowF
      by_cases hconc8 : ps.memTags.isRangeAllConc ra.shadowEa 8 = true
      · simp only [hconc8, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        have hr64 : s.mem.read64 (s.readReg64 .x1) = ps.fs.mem.read64 ra.shadowEa := by
          rw [← hre]
          simpa [BitVec.add_zero] using
            read64_eq_of_resolvedAddr_conc hbytes (off := 0) (by omega)
              (by simpa [BitVec.add_zero] using hconc8)
        let newMask : BitVec 64 :=
          (if ps.fs.readReg32 .x0 == 0#32 then ps.fs.sigMask ||| ps.fs.mem.read64 ra.shadowEa
           else if ps.fs.readReg32 .x0 == 1#32 then
             ps.fs.sigMask &&& ~~~ps.fs.mem.read64 ra.shadowEa
           else ps.fs.mem.read64 ra.shadowEa) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK
        have htail := fastExecRtSigprocmaskFinish_sound h
          (h.readReg64_agrees .x2) (newMask := newMask) (updateMask := true) hstep
        have hexec : Arm64.execRtSigprocmask s =
            Arm64.applySyscallResult s
              (let os1 := s.os.setSigMask newMask
               match
                 if s.readReg64 .x2 == 0#64 then (s.mem, 0#64)
                 else if !decide ((s.readReg64 .x2).toNat + 8 ≤ 2 ^ 64) ||
                     !s.mem.canWrite (s.readReg64 .x2) 8 then
                   (s.mem, AsmCore.EFAULT_RET)
                 else (s.mem.writeBytes (s.readReg64 .x2) (AsmCore.leBytes64 ps.fs.sigMask), 0#64) with
               | (mem2, ret2) =>
                 let deliverable := os1.sigPending &&& ~~~os1.sigMask
                 if deliverable == 0#64 then AsmCore.SyscallResult.retVal mem2 os1 ret2
                 else if deliverable == AsmCore.SIGABRT_MASK then
                   let os2 := os1.setSigPending (os1.sigPending &&& ~~~AsmCore.SIGABRT_MASK)
                   let disp := (os2.getSigAction AsmCore.LINUX_SIGABRT).handler
                   if disp == AsmCore.SIG_DFL then
                     { mem := mem2, os := os2, status := .Signaled 6#7, ret := ret2 }
                   else if disp == AsmCore.SIG_IGN then AsmCore.SyscallResult.retVal mem2 os2 ret2
                   else
                     { mem := mem2, os := os2,
                       status := .Exception "unmodeled signal handler delivery", ret := ret2 }
                 else
                   { mem := mem2, os := os1,
                     status := .Exception "unmodeled pending signal delivery", ret := ret2 }) := by
          unfold Arm64.execRtSigprocmask AsmCore.execRtSigprocmask Arm64.arm64Args
          dsimp only [newMask]
          rw [hx3_eq, hszF, hbneT, hbeqF, hwrap, hallR, hscr, hx0_eq, hbadhowF', h.sigMask, hr64]
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hexec]; exact htail
      · simp only [Bool.eq_false_iff.mpr hconc8, Bool.not_false, ↓reduceIte] at hstep; cases hstep
    · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep

/-- Soundness of `fastExecRtSigprocmaskPartial` against `Arm64.execRtSigprocmask`. -/
theorem fastExecRtSigprocmaskPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecRtSigprocmaskPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execRtSigprocmask s) ∧
      s.mem.KeepsFrozen (Arm64.execRtSigprocmask s).mem ∧
      (Arm64.execRtSigprocmask s).tpidrEl0 = s.tpidrEl0 := by
  obtain ⟨h1, h2, h3, _, _⟩ := fastExecRtSigprocmaskPartial_guarded_sound h hstep
  exact ⟨h1, h2, h3⟩

/-! ### 4.5 `SYS_futex` (`98`) -/

private theorem fastExecFutexPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecFutexPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execFutex s) ∧
      s.mem.KeepsFrozen (Arm64.execFutex s).mem ∧
      (Arm64.execFutex s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execFutex s).mem) := by
  unfold fastExecFutexPartial at hstep
  split at hstep
  · cases hstep
  rename_i ht1_f
  have hx1_eq : (s.readReg64 .x1).truncate 32 = ps.fs.readReg32 .x1 :=
    readReg32_eq_of_sigLow32Conc h (Bool.eq_true_of_ne_false (by simpa using ht1_f))
  dsimp only at hstep
  by_cases hnwake : ((ps.fs.readReg32 .x1 &&& 0xffffff7f#32) != AsmCore.FUTEX_WAKE) = true
  · simp only [hnwake, ↓reduceIte] at hstep; cases hstep
  have hnwakeF := Bool.eq_false_iff.mpr hnwake
  simp only [hnwakeF, Bool.false_eq_true, ↓reduceIte] at hstep
  have hvalim : Arm64.arm64Abi.userVaLimit.toNat = Arm64.USER_VA_LIMIT := by
    unfold Arm64.arm64Abi Arm64.USER_VA_LIMIT; decide
  cases hres : ps.resolvePtr (ps.fs.readReg64 .x0) (ps.getGprTag .x0) 4 with
  | none =>
    rw [hres] at hstep; dsimp only at hstep
    by_cases ht0 : (ps.getGprTag .x0).isConc = true
    · simp only [ht0, ↓reduceIte] at hstep
      have hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0 := by
        have := h.readReg64_agrees .x0; rwa [regTag_eq_conc_of_isConc ht0] at this
      by_cases hmis : ((ps.fs.readReg64 .x0).toNat % 4 != 0) = true
      · simp only [hmis, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execFutex s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
          unfold Arm64.execFutex AsmCore.execFutex Arm64.arm64Args; dsimp only
          rw [hx0_eq, hx1_eq, hnwakeF, hmis]
          simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
          sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
      have hmisF := Bool.eq_false_iff.mpr hmis
      simp only [hmisF, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hoob : (!decide ((ps.fs.readReg64 .x0).toNat + 4 ≤ Arm64.USER_VA_LIMIT)) = true
      · simp only [hoob, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execFutex s = (s.writeReg64 .x0 AsmCore.EFAULT_RET).advancePC := by
          unfold Arm64.execFutex AsmCore.execFutex Arm64.arm64Args; dsimp only
          rw [hx0_eq, hx1_eq, hnwakeF, hmisF, hvalim, hoob]
          simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hexec]; exact ⟨sigRetConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
          sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
      · simp only [Bool.eq_false_iff.mpr hoob, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
    · simp only [Bool.eq_false_iff.mpr ht0, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  | some ra =>
    rw [hres] at hstep; dsimp only at hstep
    obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound hres (h.readReg64_agrees .x0)
    have hlim := resolvedAddr_realEa_add_le_userVaLimit h hval
    have hmod := resolvedAddr_mod4_eq h hval
    rw [hre] at hlim hmod
    have hle_va : decide ((s.readReg64 .x0).toNat + 4 ≤ Arm64.USER_VA_LIMIT) = true :=
      decide_eq_true hlim
    by_cases hmis : (ra.shadowEa.toNat % 4 != 0) = true
    · simp only [hmis, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      have hexec : Arm64.execFutex s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
        unfold Arm64.execFutex AsmCore.execFutex Arm64.arm64Args; dsimp only
        rw [hx1_eq, hnwakeF, hmod, hmis]
        simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    have hmisF := Bool.eq_false_iff.mpr hmis
    simp only [hmisF, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hok : ((ps.fs.readReg32 .x1 &&& AsmCore.FUTEX_PRIVATE_FLAG) != 0#32 ||
        ps.fs.mem.fastCanWrite ra.shadowEa 4) = true
    · simp only [hok, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      have hok_s : ((ps.fs.readReg32 .x1 &&& AsmCore.FUTEX_PRIVATE_FLAG) != 0#32 ||
          s.mem.canWrite (s.readReg64 .x0) 4) = true := by
        simp only [Bool.or_eq_true] at hok ⊢
        rcases hok with hpriv | hcw
        · exact Or.inl hpriv
        · right; rw [← hre]; exact h.resolvedAddr_canWrite hval hcw
      have hexec : Arm64.execFutex s = (s.writeReg64 .x0 0#64).advancePC := by
        unfold Arm64.execFutex AsmCore.execFutex Arm64.arm64Args; dsimp only
        rw [hx1_eq, hnwakeF, hmod, hmisF, hvalim, hle_va, hok_s]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    have hokF := Bool.eq_false_iff.mpr hok
    simp only [hokF, Bool.false_eq_true, ↓reduceIte] at hstep
    simp only [Bool.or_eq_false_iff] at hokF
    by_cases hef : (!ps.fs.mem.fastAllPerm (·.r) ra.shadowEa 4 &&
        (!ra.isStatic || noActiveMmaps ps.mmaps)) = true
    · simp only [hef, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hef
      have hperm_eq : ∀ k < 4,
          s.mem.perm (ra.realEa ρ + BitVec.ofNat 64 k) =
            ps.fs.mem.toMem.perm (ra.shadowEa + BitVec.ofNat 64 k) := by
        cases ra with
        | static a =>
          have hnoA : noActiveMmaps ps.mmaps = true := by simpa [ResolvedAddr.isStatic] using hef.2
          intro k hk
          have hlt64 : a.toNat + k < 2 ^ 64 := by
            have := hval.2; unfold Arm64.USER_VA_LIMIT at this; omega
          have hva_k : (a + BitVec.ofNat 64 k).toNat < Arm64.USER_VA_LIMIT := by
            rw [bv64_add_ofNat_toNat hlt64]; have := hval.2; omega
          have hno : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r (a + BitVec.ofNat 64 k) := by
            intro r hr hin
            exact Bool.noConfusion (((noActiveMmaps_iff ps.mmaps).mp hnoA r hr).symm.trans hin.1)
          rw [← FastMem.perm_eq]
          exact (h.staticMem (a + BitVec.ofNat 64 k) hva_k hno).1
        | rel id off sa =>
          rcases hval with ⟨rfl, r, hlu, hact, hbound⟩
          obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu
          subst hid
          intro k hk
          have hpt := (h.mmapMem r hmem hact (off.toNat + k) (by omega)).1
          rw [← FastMem.perm_eq]
          simpa only [ResolvedAddr.realEa, ResolvedAddr.shadowEa, MmapRegion.shadowBase,
            bv64_add_add_ofNat] using hpt
      have hallR_s : s.mem.allPerm (·.r) (s.readReg64 .x0) 4 = false := by
        rw [← hre, allPerm_congr hperm_eq, ← FastMem.fastAllPerm_eq h.permSound]
        exact hef.1
      have hcw_s : s.mem.canWrite (s.readReg64 .x0) 4 = false := by
        rw [Bool.eq_false_iff, ne_eq]
        intro hcw
        have hbad : s.mem.allPerm (·.r) (s.readReg64 .x0) 4 = true := by
          unfold AsmCore.Mem.canWrite at hcw
          rw [allPerm_iff_forall] at hcw ⊢
          intro k hk
          have hwk := hcw k hk
          cases hp : s.mem.perm (s.readReg64 .x0 + BitVec.ofNat 64 k) with
          | none => rw [hp] at hwk; cases hwk
          | some p =>
            have hpm : ps.fs.mem.toMem.perm (ra.shadowEa + BitVec.ofNat 64 k) = some p := by
              rw [← hperm_eq k hk, hre, hp]
            have hcw_sh : ps.fs.mem.fastCanWrite ra.shadowEa 4 = true := by
              rw [FastMem.fastCanWrite_eq h.permSound]
              unfold AsmCore.Mem.canWrite
              rw [allPerm_iff_forall]
              intro j hj
              rw [← hperm_eq j hj, hre]
              exact hcw j hj
            exact absurd hcw_sh (by simp [hokF.2])
        rw [hallR_s] at hbad; cases hbad
      have hexec : Arm64.execFutex s = (s.writeReg64 .x0 AsmCore.EFAULT_RET).advancePC := by
        unfold Arm64.execFutex AsmCore.execFutex Arm64.arm64Args; dsimp only
        rw [hx1_eq, hnwakeF, hmod, hmisF, hvalim, hle_va, hokF.1, hcw_s, hallR_s]
        simp only [Bool.not_true, Bool.not_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hexec]; exact ⟨sigRetConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
        sig_guarded_of_same_mem (by simp) (by simp) rfl⟩
    · simp only [Bool.eq_false_iff.mpr hef, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep

/-- Soundness of `fastExecFutexPartial` against `Arm64.execFutex`. -/
theorem fastExecFutexPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecFutexPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execFutex s) ∧
      s.mem.KeepsFrozen (Arm64.execFutex s).mem ∧
      (Arm64.execFutex s).tpidrEl0 = s.tpidrEl0 := by
  obtain ⟨h1, h2, h3, _, _⟩ := fastExecFutexPartial_guarded_sound h hstep
  exact ⟨h1, h2, h3⟩

/-! ## 5. Top-Level Signal & Futex Dispatcher Soundness -/

/-- Guarded single-step soundness theorem for `fastExecSignalSyscallPartial`: extends
    `fastExecSignalSyscallPartial_step_sound` with `guardedStatic`, `GuardedStaticMapped`,
    and `GuardedPreserved` preservation across all 6 signal/futex syscalls. -/
theorem fastExecSignalSyscallPartial_guarded_step_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (ht8 : ps.getGprTag .x8 = .conc)
    (hstep : fastExecSignalSyscallPartial (ps.fs.readReg64 .x8) ps = some ps') :
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) := by
  have hx8_eq : s.readReg64 .x8 = ps.fs.readReg64 .x8 := by
    have := hag.readReg64_agrees .x8; rwa [ht8] at this
  unfold fastExecSignalSyscallPartial at hstep
  by_cases h1 : (ps.fs.readReg64 .x8 == Arm64.SYS_TKILL) = true
  · simp only [h1, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecTkillPartial_guarded_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_tkill (hx8_eq.trans (beq_iff_eq.mp h1))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h2 : (ps.fs.readReg64 .x8 == Arm64.SYS_TGKILL) = true
  · simp only [h2, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecTgkillPartial_guarded_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_tgkill (hx8_eq.trans (beq_iff_eq.mp h2))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h3 : (ps.fs.readReg64 .x8 == Arm64.SYS_SIGALTSTACK) = true
  · simp only [h3, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecSigaltstackPartial_guarded_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_sigaltstack (hx8_eq.trans (beq_iff_eq.mp h3))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h4 : (ps.fs.readReg64 .x8 == Arm64.SYS_RT_SIGACTION) = true
  · simp only [h4, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecRtSigactionPartial_guarded_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_rt_sigaction (hx8_eq.trans (beq_iff_eq.mp h4))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h5 : (ps.fs.readReg64 .x8 == Arm64.SYS_RT_SIGPROCMASK) = true
  · simp only [h5, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecRtSigprocmaskPartial_guarded_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_rt_sigprocmask (hx8_eq.trans (beq_iff_eq.mp h5))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h6 : (ps.fs.readReg64 .x8 == Arm64.SYS_FUTEX) = true
  · simp only [h6, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecFutexPartial_guarded_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_futex (hx8_eq.trans (beq_iff_eq.mp h6))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hstep

/-- Single-step soundness theorem for `fastExecSignalSyscallPartial`: whenever `ps.Agrees ρ s`,
    `s.status = .Running`, the current instruction is `SVC #0` (`.system false 0#16`),
    `X8` has tag `.conc`, and `fastExecSignalSyscallPartial (ps.fs.readReg64 .x8) ps = some ps'`,
    at least one `Arm64.Step` exists under `Arm64.Syscall.standard` and every successor preserves
    frozen memory and admits `ps'.Agrees ρ' s'`. -/
theorem fastExecSignalSyscallPartial_step_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (ht8 : ps.getGprTag .x8 = .conc)
    (hstep : fastExecSignalSyscallPartial (ps.fs.readReg64 .x8) ps = some ps') :
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) := by
  obtain ⟨hex, hfor⟩ := fastExecSignalSyscallPartial_guarded_step_sound hag hrun hfetch ht8 hstep
  exact ⟨hex, fun s' hs =>
    let ⟨ρ', hag', hkf, _, _⟩ := hfor s' hs
    ⟨ρ', hag', hkf⟩⟩

/-- Master `StepReaches` soundness theorem for `fastExecSignalSyscallPartial`, derived directly
    from `fastExecSignalSyscallPartial_step_sound`. -/
theorem fastExecSignalSyscallPartial_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (ht8 : ps.getGprTag .x8 = .conc)
    (hstep : fastExecSignalSyscallPartial (ps.fs.readReg64 .x8) ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  let ⟨h1, h2⟩ := fastExecSignalSyscallPartial_step_sound hag hrun hfetch ht8 hstep
  Arm64.StepReaches.step hrun h1 (fun s' hs' => Arm64.StepReaches.here (h2 s' hs'))

end ProofLib.Arm64.FastExec

end
