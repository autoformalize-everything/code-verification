/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Kernel.Signal
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallDefsCore
import ProofLib.Core.LinuxMemHelpers

/-!
# Architecture-Neutral Signal Syscall Step Proofs (`ProofLib.Core.ModelSignalSyscallsCore`)

- **Layer / Role**: Internal engine syscall proof library (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**: Proves ISA-agnostic `LinuxSyscallStep` theorems over `AsmCore.Syscalls.Kernel.Signal`
  (`execRtSigaction`, `execSigaltstack`, `execRtSigprocmask`, `execTkill`, `execTgkill`) and
  `LinuxMemFrag` / `LinuxMemRel`, shared across ISA separation-logic models.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

private local instance : Std.Associative (α := LinuxMemFrag) (· • ·) where
  assoc a b c := (Iris.ORA.assoc (x := a) (y := b) (z := c)).symm

private local instance : Std.Commutative (α := LinuxMemFrag) (· • ·) where
  comm a b := Iris.ORA.comm (x := a) (y := b)

/-! ## 0. Private Memory, Invariant, & Output-Buffer Helpers -/

private theorem linuxMemRel_perm {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {f1 f2 : LinuxMemFrag} (heq : f1 = f2) (h : LinuxMemRel cfg m os f1) :
    LinuxMemRel cfg m os f2 := heq ▸ h

private theorem read8_getD_of_bytes {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi)
    {k : Nat} (hk : k < bs.length) :
    m.read8 (addr + BitVec.ofNat 64 k) = bs.getD k 0#8 := by
  rw [h k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem read32_eq_word32OfBytesLE {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} (hb : off + 4 ≤ bs.length)
    (h : ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.read32 (addr + BitVec.ofNat 64 off) = word32OfBytesLE bs off := by
  have hstep : ∀ d : Nat, (addr + BitVec.ofNat 64 off) + BitVec.ofNat 64 d =
      addr + BitVec.ofNat 64 (off + d) := fun d => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Mem.read32 word32OfBytesLE
  have h0 : m.read8 (addr + BitVec.ofNat 64 off + 0#64) = bs.getD off 0#8 := by
    simpa [hstep 0] using read8_getD_of_bytes h (by omega : off < bs.length)
  have h1 : m.read8 (addr + BitVec.ofNat 64 off + 1#64) = bs.getD (off + 1) 0#8 := by
    simpa [hstep 1] using read8_getD_of_bytes h (by omega : off + 1 < bs.length)
  have h2 : m.read8 (addr + BitVec.ofNat 64 off + 2#64) = bs.getD (off + 2) 0#8 := by
    simpa [hstep 2] using read8_getD_of_bytes h (by omega : off + 2 < bs.length)
  have h3 : m.read8 (addr + BitVec.ofNat 64 off + 3#64) = bs.getD (off + 3) 0#8 := by
    simpa [hstep 3] using read8_getD_of_bytes h (by omega : off + 3 < bs.length)
  rw [h0, h1, h2, h3]

private theorem append32_4x8_eq (hi32 : BitVec 32) (b3 b2 b1 b0 : BitVec 8) :
    (hi32 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64) =
      (hi32 ++ (b3 ++ b2 ++ b1 ++ b0 : BitVec 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · by_cases h0 : i < 8
    · simp [h0, h32]
    · by_cases h1 : i < 16
      · simp [h0, h32, show i - 8 < 8 by omega]
      · by_cases h2 : i < 24
        · simp [h0, h32, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega]
        · simp [h0, h32, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
            show i - 8 - 8 - 8 < 8 by omega]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, h32, show i - 8 - 8 - 8 - 8 = i - 32 by omega]

private theorem read64_eq_word64OfBytesLE {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} (hb : off + 8 ≤ bs.length)
    (h : ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.read64 (addr + BitVec.ofNat 64 off) = word64OfBytesLE bs off := by
  have hstep : ∀ d : Nat, (addr + BitVec.ofNat 64 off) + BitVec.ofNat 64 d =
      addr + BitVec.ofNat 64 (off + d) := fun d => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Mem.read64 word64OfBytesLE word32OfBytesLE
  have h0 : m.read8 (addr + BitVec.ofNat 64 off + 0#64) = bs.getD off 0#8 := by
    simpa [hstep 0] using read8_getD_of_bytes h (by omega : off < bs.length)
  have h1 : m.read8 (addr + BitVec.ofNat 64 off + 1#64) = bs.getD (off + 1) 0#8 := by
    simpa [hstep 1] using read8_getD_of_bytes h (by omega : off + 1 < bs.length)
  have h2 : m.read8 (addr + BitVec.ofNat 64 off + 2#64) = bs.getD (off + 2) 0#8 := by
    simpa [hstep 2] using read8_getD_of_bytes h (by omega : off + 2 < bs.length)
  have h3 : m.read8 (addr + BitVec.ofNat 64 off + 3#64) = bs.getD (off + 3) 0#8 := by
    simpa [hstep 3] using read8_getD_of_bytes h (by omega : off + 3 < bs.length)
  have h4 : m.read8 (addr + BitVec.ofNat 64 off + 4#64) = bs.getD (off + 4) 0#8 := by
    simpa [hstep 4] using read8_getD_of_bytes h (by omega : off + 4 < bs.length)
  have h5 : m.read8 (addr + BitVec.ofNat 64 off + 5#64) = bs.getD (off + 5) 0#8 := by
    simpa [hstep 5] using read8_getD_of_bytes h (by omega : off + 5 < bs.length)
  have h6 : m.read8 (addr + BitVec.ofNat 64 off + 6#64) = bs.getD (off + 6) 0#8 := by
    simpa [hstep 6] using read8_getD_of_bytes h (by omega : off + 6 < bs.length)
  have h7 : m.read8 (addr + BitVec.ofNat 64 off + 7#64) = bs.getD (off + 7) 0#8 := by
    simpa [hstep 7] using read8_getD_of_bytes h (by omega : off + 7 < bs.length)
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [Nat.add_assoc]
  exact append32_4x8_eq _ _ _ _ _

private theorem canRead_and_bound {env : LinuxSyscallEnv} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)} {n : Nat}
    (hva : UserVaMappedCore env.cfg.vaLimit m) (hn_pos : 0 < n) (hn_le : n ≤ 2 ^ 64)
    (hlen : bs.length = n) (hrel : LinuxMemRel env.cfg m os (LinuxMemFrag.fragPtsTo addr dq bs)) :
    m.canRead addr n = true ∧ m.allPerm (·.r) addr n = true ∧ decide (addr.toNat + n ≤ 2 ^ 64) = true := by
  have hcr : m.canRead addr n = true := hlen ▸ linuxMemRel_ptsTo_canRead hrel
  have hallR : m.allPerm (·.r) addr n = true :=
    ((Bool.and_eq_true _ _).mp (by simpa [Mem.canRead] using hcr)).1
  have hbound : addr.toNat + n ≤ env.cfg.vaLimit :=
    va_bound_of_canReadCore env.cfg.vaLimit_le hva hn_pos hn_le hcr
  have hlim : env.cfg.vaLimit ≤ 2 ^ 64 := Nat.le_trans env.cfg.vaLimit_le (by decide)
  exact ⟨hcr, hallR, decide_eq_true (Nat.le_trans hbound hlim)⟩

private theorem canWrite_and_bound {env : LinuxSyscallEnv} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {n : Nat}
    (hva : UserVaMappedCore env.cfg.vaLimit m) (hn_pos : 0 < n) (hn_le : n ≤ 2 ^ 64)
    (hrel : LinuxMemRel env.cfg m os (LinuxMemFrag.fragPtsToUninit addr n)) :
    m.canWrite addr n = true ∧ decide (addr.toNat + n ≤ 2 ^ 64) = true := by
  have hcw : m.canWrite addr n = true := (linuxMemRel_ptsToUninit_canWrite hrel).2
  have hbound : addr.toNat + n ≤ env.cfg.vaLimit :=
    va_bound_of_canWriteCore env.cfg.vaLimit_le hva hn_pos hn_le hcw
  have hlim : env.cfg.vaLimit ≤ 2 ^ 64 := Nat.le_trans env.cfg.vaLimit_le (by decide)
  exact ⟨hcw, decide_eq_true (Nat.le_trans hbound hlim)⟩

private theorem bv64_and_mask_zero_of_zero {a b c : BitVec 64} (h : a &&& c = 0#64) :
    (a &&& b) &&& c = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_zero, Bool.and_eq_false_iff] at hi' ⊢
  rcases hi' with ha | hc
  · exact Or.inl (by simp [ha])
  · exact Or.inr hc

private theorem bv64_or_sigabrt_and_not_mask {pend mask : BitVec 64}
    (h1 : pend &&& ~~~mask = 0#64) (hblk : mask &&& SIGABRT_MASK ≠ 0#64) :
    (pend ||| SIGABRT_MASK) &&& ~~~mask = 0#64 := by
  have hmaskZero : ∀ j : Fin 64, j.val ≠ 5 → (SIGABRT_MASK : BitVec 64)[j.val] = false := by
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
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi1 ⊢
  by_cases hi5 : i = 5
  · subst hi5; simp [hbit5]
  · simpa [hmaskZero ⟨i, hi⟩ hi5] using hi1

private theorem bv64_or_sigabrt_and_not_bit {pend : BitVec 64}
    (h2 : pend &&& ~~~SIGABRT_MASK = 0#64) :
    (pend ||| SIGABRT_MASK) &&& ~~~SIGABRT_MASK = 0#64 := by
  ext i hi
  have hi2 := congrArg (fun x : BitVec 64 => x[i]) h2
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi2 ⊢
  cases hbit : (SIGABRT_MASK : BitVec 64)[i] <;> simp_all

private theorem sigStateInvCore_evalRtSigactionPending {os : LinuxOsState}
    (hsig : SigStateInvCore os) {signum : BitVec 32} {acts' : BitVec 32 → SigAction}
    {actBs : List (BitVec 8)} :
    SigStateInvCore { os with
      sigActions := acts'
      sigPending := evalRtSigactionPending signum os.sigPending actBs } := by
  refine ⟨?_, ?_, hsig.2.2⟩ <;>
    (dsimp only [evalRtSigactionPending]; split
     · first | exact bv64_and_mask_zero_of_zero hsig.1 | exact bv64_and_mask_zero_of_zero hsig.2.1
     · first | exact hsig.1 | exact hsig.2.1)

private theorem sigStateInvCore_queue_sigabrt {os : LinuxOsState}
    (hsig : SigStateInvCore os) (hblk : (os.sigMask &&& SIGABRT_MASK) ≠ 0#64) :
    SigStateInvCore (os.setSigPending (os.sigPending ||| SIGABRT_MASK)) :=
  ⟨bv64_or_sigabrt_and_not_mask hsig.1 hblk, bv64_or_sigabrt_and_not_bit hsig.2.1, hsig.2.2⟩

private theorem sigAltStack_bne_self (x : SigAltStack) : (x != x) = false := by
  cases x with | mk sp sz fl => simp [bne, BEq.beq, instBEqSigAltStack.beq]

private theorem sigabrt_mask_bit_5 : SIGABRT_MASK[5] = true := by decide

private theorem sig_unblockable_bit_5 : SIG_UNBLOCKABLE_MASK[5] = false := by decide

private theorem linuxMemRel_ptsTo_to_uninit {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {oldBs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs • frame)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr oldBs.length • frame) := by
  have hpre := linuxMemRel_mono_left hrel
  have hlen := linuxMemRel_ptsTo_len_le hpre
  have hbytes := linuxMemRel_ptsTo_bytes hpre
  obtain ⟨hpermRw, _⟩ := linuxMemRel_ptsTo_canWrite_full hpre
  refine linuxMemRel_of_mem_same_perm (fun _ => rfl) (fun _ => rfl) (keepsFrozen_refl m)
    (by simp [LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit])
    (by simp [LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit]) ?_ hrel
  intro a c hc
  by_cases hIdx : (a - addr).toNat < oldBs.length
  · have hfrNone : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hbad := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = _
          rw [hfa]; simp only [LinuxMemFrag.fragPtsTo, hlen, hIdx, ↓reduceIte, ↓reduceDIte]; rfl)
        rcases cf with _ | ⟨dq2, _⟩ | _ <;> first
          | exact False.elim hbad
          | exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hbad.1.validN)
    change (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a • frame.dataMem a = some c at hc
    rw [hfrNone] at hc
    simp only [LinuxMemFrag.fragPtsToUninit, hlen, hIdx, ↓reduceIte] at hc
    injection hc with hcEq
    subst hcEq
    have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
      rw [(BitVec.ofNat_toNat 64 (a - addr)).trans (BitVec.setWidth_eq _), BitVec.add_comm addr,
        BitVec.sub_add_cancel]
    have hnlf : m.isLazyFree a = false := ha_eq ▸ (hbytes (a - addr).toNat hIdx).1
    exact ⟨hpermRw a hIdx, hnlf⟩
  · have hnewNone : (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen, hIdx, ↓reduceIte]
    have holdNone : (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hlen, hIdx, ↓reduceIte, ↓reduceDIte]
    change (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a • frame.dataMem a = some c at hc
    rw [hnewNone] at hc
    exact hrel.1 a c (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = some c
      rw [holdNone]; exact hc)

/-- Weaken a writable `fragPtsToUninit addr len` precondition in a `LinuxSyscallStep` to a full
    initialized `fragPtsTo addr (.own 1) oldBs` (`oldBs.length = len`). -/
theorem linuxSyscallStep_ptsTo_of_uninit {env : LinuxSyscallEnv} {h : SyscallHandlerRel}
    {args : SyscallArgs} {fRest : LinuxMemFrag} {addr : BitVec 64} {oldBs : List (BitVec 8)}
    {len : Nat} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hlen : oldBs.length = len)
    (hs : LinuxSyscallStep env h args (fRest • LinuxMemFrag.fragPtsToUninit addr len)
      onExit onOom post) :
    LinuxSyscallStep env h args (fRest • LinuxMemFrag.fragPtsTo addr (.own 1) oldBs)
      onExit onOom post := by
  intro m os hva hsig hrel
  have hrelU : LinuxMemRel env.cfg m os (fRest • LinuxMemFrag.fragPtsToUninit addr len) := by
    rw [← hlen]
    exact linuxMemRel_perm (by ac_rfl)
      (linuxMemRel_ptsTo_to_uninit (linuxMemRel_perm (by ac_rfl) hrel))
  obtain ⟨htot, hstep⟩ := hs m os hva hsig hrelU
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with hex | hoom | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl hex
  · exact Or.inr (Or.inl hoom)
  · refine Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, fun frame hfr => ?_, hp⟩)
    apply hupd frame
    rw [← hlen]
    exact linuxMemRel_perm (by ac_rfl)
      (linuxMemRel_ptsTo_to_uninit (frame := fRest • frame) (linuxMemRel_perm (by ac_rfl) hfr))

/-- Variant of `linuxSyscallStep_ptsTo_of_uninit` when `fragPtsToUninit addr len` is the entire
    precondition. -/
theorem linuxSyscallStep_ptsTo_of_uninit_sole {env : LinuxSyscallEnv} {h : SyscallHandlerRel}
    {args : SyscallArgs} {addr : BitVec 64} {oldBs : List (BitVec 8)} {len : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hlen : oldBs.length = len)
    (hs : LinuxSyscallStep env h args (LinuxMemFrag.fragPtsToUninit addr len)
      onExit onOom post) :
    LinuxSyscallStep env h args (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs)
      onExit onOom post := by
  have h0 : LinuxSyscallStep env h args (({} : LinuxMemFrag) • LinuxMemFrag.fragPtsToUninit addr len)
      onExit onOom post := by simpa using hs
  simpa using linuxSyscallStep_ptsTo_of_uninit hlen h0

private theorem linuxSyscallStep_ptsTo_of_uninit_perm {env : LinuxSyscallEnv}
    {h : SyscallHandlerRel} {args : SyscallArgs} {fPreU fPreP : LinuxMemFrag}
    (fRest : LinuxMemFrag) {addr : BitVec 64} {oldBs : List (BitVec 8)} {len : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hlen : oldBs.length = len)
    (hs : LinuxSyscallStep env h args fPreU onExit onOom post)
    (heqU : fPreU = fRest • LinuxMemFrag.fragPtsToUninit addr len)
    (heqP : fRest • LinuxMemFrag.fragPtsTo addr (.own 1) oldBs = fPreP) :
    LinuxSyscallStep env h args fPreP onExit onOom post :=
  heqP ▸ linuxSyscallStep_ptsTo_of_uninit hlen (heqU ▸ hs)

private theorem ofDetSignaled6 {env : LinuxSyscallEnv} {h : SyscallHandler} {args : SyscallArgs}
    {fPre : LinuxMemFrag} {outBs errBs : List (BitVec 8)}
    {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hpre_io : ∀ m os, LinuxMemRel env.cfg m os fPre →
      ProcessOutcome.traceStreamBytes .stdout os.trace = outBs ∧
      ProcessOutcome.traceStreamBytes .stderr os.trace = errBs ∧
      os.fs.entries = entries)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs })
    (hok : ∀ (m : Memory) (os : LinuxOsState),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      LinuxMemRel env.cfg m os fPre →
      let r := h env.abi args m os
      KeepsFrozen m r.mem ∧
      r.status = .Signaled 6#7 ∧
      r.os.trace = os.trace ∧
      r.os.fs = os.fs) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn h) args fPre onExit onOom post := by
  refine LinuxSyscallStep.ofDet fun m os hva hsig hrel => ?_
  obtain ⟨hout, herr, hent⟩ := hpre_io m os hrel
  obtain ⟨hfr, hstat, htr, hfs⟩ := hok m os hva hsig hrel
  let out : ProcessOutcome :=
    { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := os.fs }
  refine ⟨hfr, Or.inl ⟨out, ?_, hexit os.fs hent⟩⟩
  refine Or.inr ⟨6#7, hstat, ?_⟩
  unfold ProcessOutcome.ofOsSignal
  rw [htr, hfs, hout, herr]
  rfl

/-! ## 1. `rt_sigaction` (`AsmCore.execRtSigaction`) -/

/-- `rt_sigaction(signum, NULL, NULL, 8)` no-op query for valid `1 ≤ signum ≤ 64`. -/
theorem linuxStep_rt_sigaction_query_null {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hsig_pos : (args.a0.truncate 32).sle 0#32 = false)
    (hsig_le : (args.a0.truncate 32).toNat ≤ 64)
    (hact : args.a1 = 0#64)
    (hold : args.a2 = 0#64)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args {} onExit onOom
      (fun r f => r = 0#64 ∧ f = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold execRtSigaction
  have hnle : ¬ ((args.a0.truncate 32).toNat > 64) := by omega
  simp only [hact, hold, hsz, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hsig_pos, hnle, decide_false, Bool.or_false, beq_self_eq_true]

/-- `rt_sigaction(signum, NULL, oldact, 8)` query writing the 32-byte `struct k_sigaction` into
    `fragPtsToUninit oldact 32` without requiring `fragSigActions`. -/
theorem linuxStep_rt_sigaction_query_old {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hsig_pos : (args.a0.truncate 32).sle 0#32 = false)
    (hsig_le : (args.a0.truncate 32).toNat ≤ 64)
    (hact : args.a1 = 0#64)
    (hold_ne : args.a2 ≠ 0#64)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragPtsToUninit args.a2 32) onExit onOom
      (fun r f => r = 0#64 ∧ ∃ oldSa : SigAction,
        f = LinuxMemFrag.fragPtsTo args.a2 (.own 1) (SigAction.toBytes oldSa)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hcw, hbound⟩ := canWrite_and_bound hva (by decide) (by decide) hrel
  let oldSa := os.getSigAction (args.a0.truncate 32)
  have heval : execRtSigaction env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 (SigAction.toBytes oldSa)) os 0#64 := by
    unfold execRtSigaction
    have hnle : ¬ ((args.a0.truncate 32).toNat > 64) := by omega
    have hold_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    simp only [hact, hsz, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hsig_pos, hnle, decide_false, Bool.or_false, beq_self_eq_true, hold_beq, hbound,
      Bool.not_true, hcw]
    rfl
  rw [heval]
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by rw [length_sigAction_toBytes]; exact hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    LinuxMemFrag.fragPtsTo args.a2 (.own 1) (SigAction.toBytes oldSa),
    fun frame hfr => ?_, rfl, oldSa, rfl⟩
  exact linuxMemRel_upd_uninit_writeBytes (by rwa [length_sigAction_toBytes])

/-- `rt_sigaction(signum, NULL, oldact, 8)` query writing into initialized `fragPtsTo oldact`. -/
theorem linuxStep_rt_sigaction_query_old_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hsig_pos : (args.a0.truncate 32).sle 0#32 = false)
    (hsig_le : (args.a0.truncate 32).toNat ≤ 64)
    (hact : args.a1 = 0#64)
    (hold_ne : args.a2 ≠ 0#64)
    (hold_len : oldBs.length = 32)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBs) onExit onOom
      (fun r f => r = 0#64 ∧ ∃ oldSa : SigAction,
        f = LinuxMemFrag.fragPtsTo args.a2 (.own 1) (SigAction.toBytes oldSa)) :=
  linuxSyscallStep_ptsTo_of_uninit_sole hold_len
    (linuxStep_rt_sigaction_query_old hsig_pos hsig_le hact hold_ne hsz)

/-- `rt_sigaction(signum, NULL, oldact, 8)` query owning `fragSigActions acts`, yielding the exact
    recorded `acts (args.a0.truncate 32)`. -/
theorem linuxStep_rt_sigaction_query_old_own {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hsig_pos : (args.a0.truncate 32).sle 0#32 = false)
    (hsig_le : (args.a0.truncate 32).toNat ≤ 64)
    (hact : args.a1 = 0#64)
    (hold_ne : args.a2 ≠ 0#64)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragPtsToUninit args.a2 32) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions acts •
          LinuxMemFrag.fragPtsTo args.a2 (.own 1) (SigAction.toBytes (acts (args.a0.truncate 32)))) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
  obtain ⟨hcw, hbound⟩ := canWrite_and_bound hva (by decide) (by decide) (linuxMemRel_mono_right hrel)
  let oldSa := acts (args.a0.truncate 32)
  have heval : execRtSigaction env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 (SigAction.toBytes oldSa)) os 0#64 := by
    unfold execRtSigaction
    have hnle : ¬ ((args.a0.truncate 32).toNat > 64) := by omega
    have hold_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    have hget : os.getSigAction (args.a0.truncate 32) = oldSa := by
      simp [LinuxOsState.getSigAction, hacts, oldSa]
    simp only [hact, hsz, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hsig_pos, hnle, decide_false, Bool.or_false, beq_self_eq_true, hold_beq, hbound,
      Bool.not_true, hcw, hget]
  rw [heval]
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by rw [length_sigAction_toBytes]; exact hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragPtsTo args.a2 (.own 1) (SigAction.toBytes oldSa),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a2 (SigAction.toBytes oldSa).length •
        (LinuxMemFrag.fragSigActions acts • frame)) := by
    rw [length_sigAction_toBytes]; exact linuxMemRel_perm (by ac_rfl) hfr
  exact linuxMemRel_perm (by ac_rfl) (linuxMemRel_upd_uninit_writeBytes h1)

/-- `rt_sigaction(signum, NULL, oldact, 8)` query owning `fragSigActions acts` with initialized
    `fragPtsTo oldact`. -/
theorem linuxStep_rt_sigaction_query_old_own_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hsig_pos : (args.a0.truncate 32).sle 0#32 = false)
    (hsig_le : (args.a0.truncate 32).toNat ≤ 64)
    (hact : args.a1 = 0#64)
    (hold_ne : args.a2 ≠ 0#64)
    (hold_len : oldBs.length = 32)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBs) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions acts •
          LinuxMemFrag.fragPtsTo args.a2 (.own 1) (SigAction.toBytes (acts (args.a0.truncate 32)))) :=
  linuxSyscallStep_ptsTo_of_uninit hold_len
    (linuxStep_rt_sigaction_query_old_own hsig_pos hsig_le hact hold_ne hsz)

private theorem execRtSigaction_set_os1_eq (abi : SyscallAbi) (args : SyscallArgs)
    (m : Memory) (os : LinuxOsState) {acts : BitVec 32 → SigAction} {actBs : List (BitVec 8)}
    (hacts : os.sigActions = acts)
    (hr0 : m.read64 args.a1 = word64OfBytesLE actBs 0)
    (hr8 : m.read64 (args.a1 + 8#64) = word64OfBytesLE actBs 8)
    (hr16 : m.read64 (args.a1 + 16#64) = word64OfBytesLE actBs 16)
    (hr24 : m.read64 (args.a1 + 24#64) = word64OfBytesLE actBs 24) :
    let signum := args.a0.truncate 32
    let osAct := os.setSigAction signum
      { handler  := m.read64 args.a1
        flags    := m.read64 (args.a1 + 8#64) &&& abi.uapiSaFlags
        restorer := m.read64 (args.a1 + 16#64)
        mask     := m.read64 (args.a1 + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }
    (if (signum == LINUX_SIGABRT && m.read64 args.a1 == SIG_IGN) = true then
      osAct.setSigPending (osAct.sigPending &&& ~~~SIGABRT_MASK)
     else osAct) =
    { os with
      sigActions := updateSigActions acts signum (evalRtSigactionUpdateAbi abi.uapiSaFlags actBs)
      sigPending := evalRtSigactionPending signum os.sigPending actBs } := by
  dsimp only [LinuxOsState.setSigAction, LinuxOsState.setSigPending, evalRtSigactionPending,
    evalRtSigactionUpdateAbi, updateSigActions]
  rw [hr0, hr8, hr16, hr24, hacts]
  split <;> rfl

private theorem execRtSigaction_set_eval {env : LinuxSyscallEnv} {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {acts : BitVec 32 → SigAction} {dq : Iris.DFrac}
    {actBs : List (BitVec 8)}
    (hva : UserVaMappedCore env.cfg.vaLimit m)
    (hacts : os.sigActions = acts)
    (hactRel : LinuxMemRel env.cfg m os (LinuxMemFrag.fragPtsTo args.a1 dq actBs))
    (hact_ne : args.a1 ≠ 0#64)
    (hvalid : ValidRtSigactionSet (args.a0.truncate 32) actBs)
    (hsz : args.a3 = 8#64) :
    let signum := args.a0.truncate 32
    let os1 : LinuxOsState :=
      { os with
        sigActions := updateSigActions acts signum (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)
        sigPending := evalRtSigactionPending signum os.sigPending actBs }
    execRtSigaction env.abi args m os =
      if args.a2 == 0#64 then SyscallResult.retVal m os1 0#64
      else if !decide (args.a2.toNat + 32 ≤ 2 ^ 64) || !m.canWrite args.a2 32 then
        SyscallResult.retVal m os1 EFAULT_RET
      else
        SyscallResult.retVal (m.writeBytes args.a2 (SigAction.toBytes (acts signum))) os1 0#64 := by
  obtain ⟨hlen32, hsig_pos, hsig_le, hne_kill, hne_stop, hdisp⟩ := hvalid
  obtain ⟨hcr32, hallR, hbound1⟩ := canRead_and_bound hva (by decide) (by decide) hlen32 hactRel
  have hbytes := linuxMemRel_ptsTo_bytes hactRel
  have hr0 : m.read64 args.a1 = word64OfBytesLE actBs 0 := by
    simpa [BitVec.add_zero] using read64_eq_word64OfBytesLE (off := 0) (by omega) (fun i hi => (hbytes i hi).2.1)
  have hr8 : m.read64 (args.a1 + 8#64) = word64OfBytesLE actBs 8 :=
    read64_eq_word64OfBytesLE (off := 8) (by omega) (fun i hi => (hbytes i hi).2.1)
  have hr16 : m.read64 (args.a1 + 16#64) = word64OfBytesLE actBs 16 :=
    read64_eq_word64OfBytesLE (off := 16) (by omega) (fun i hi => (hbytes i hi).2.1)
  have hr24 : m.read64 (args.a1 + 24#64) = word64OfBytesLE actBs 24 :=
    read64_eq_word64OfBytesLE (off := 24) (by omega) (fun i hi => (hbytes i hi).2.1)
  unfold execRtSigaction
  have hnle : ¬ ((args.a0.truncate 32).toNat > 64) := by omega
  have hact_beq : (args.a1 == 0#64) = false := beq_eq_false_iff_ne.mpr hact_ne
  have hact_bne : (args.a1 != 0#64) = true := bne_iff_ne.mpr hact_ne
  have hkill_f : (args.a0.truncate 32 == LINUX_SIGKILL) = false := beq_eq_false_iff_ne.mpr hne_kill
  have hstop_f : (args.a0.truncate 32 == LINUX_SIGSTOP) = false := beq_eq_false_iff_ne.mpr hne_stop
  have hguard_f :
      (args.a1 != 0#64 && m.read64 args.a1 != SIG_DFL && m.read64 args.a1 != SIG_IGN &&
        args.a0.truncate 32 != LINUX_SIGSEGV && args.a0.truncate 32 != LINUX_SIGBUS) = false := by
    rw [hr0]; rcases hdisp with hh | hh | hh | hh <;> simp [hh]
  have hget : os.getSigAction (args.a0.truncate 32) = acts (args.a0.truncate 32) := by
    simp [LinuxOsState.getSigAction, hacts]
  have hos1 := execRtSigaction_set_os1_eq env.abi args m os hacts hr0 hr8 hr16 hr24
  dsimp only at hos1 ⊢
  rw [hguard_f]
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hact_bne, hbound1,
    Bool.not_true, hallR, Bool.or_false, Bool.and_false, hcr32, hsig_pos, hnle, decide_false,
    hkill_f, hstop_f, hact_beq, hget]
  rw [hos1]

/-- `rt_sigaction(signum, act, NULL, 8)` updating `fragSigActions` without requiring
    `fragSigPending` when `signum ≠ SIGABRT ∨ handler ≠ SIG_IGN`. -/
theorem linuxStep_rt_sigaction_set_null {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hact_ne : args.a1 ≠ 0#64)
    (hvalid : ValidRtSigactionSet (args.a0.truncate 32) actBs)
    (hold : args.a2 = 0#64)
    (hsz : args.a3 = 8#64)
    (hnoflush : args.a0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragPtsTo args.a1 dq actBs) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions
              (updateSigActions acts (args.a0.truncate 32)
                (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)) •
            LinuxMemFrag.fragPtsTo args.a1 dq actBs) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
  have hactRel := linuxMemRel_mono_right hrel
  have heval := execRtSigaction_set_eval hva hacts hactRel hact_ne hvalid hsz
  have hpend_eq : evalRtSigactionPending (args.a0.truncate 32) os.sigPending actBs = os.sigPending :=
    evalRtSigactionPending_eq_of_no_abrt_ign hvalid.2.1 hvalid.2.2.1 hsig.2.1 hnoflush
  let acts' := updateSigActions acts (args.a0.truncate 32)
    (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)
  have heval' : execRtSigaction env.abi args m os =
      SyscallResult.retVal m { os with sigActions := acts' } 0#64 := by
    rw [heval]; simp only [hold, beq_self_eq_true, ↓reduceIte, hpend_eq]; rfl
  rw [heval']
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragSigActions acts' • LinuxMemFrag.fragPtsTo args.a1 dq actBs,
    fun frame hfr => ?_, rfl, rfl⟩
  exact linuxMemRel_perm (by ac_rfl)
    (linuxMemRel_upd_sigActions (acts' := acts') (frame := LinuxMemFrag.fragPtsTo args.a1 dq actBs • frame)
      (linuxMemRel_perm (by ac_rfl) hfr))

/-- `rt_sigaction(signum, act, oldact, 8)` updating `fragSigActions` and writing the previous
    32-byte `struct k_sigaction` into `fragPtsToUninit oldact 32`, without requiring
    `fragSigPending` when `signum ≠ SIGABRT ∨ handler ≠ SIG_IGN`. -/
theorem linuxStep_rt_sigaction_set_old {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hact_ne : args.a1 ≠ 0#64)
    (hvalid : ValidRtSigactionSet (args.a0.truncate 32) actBs)
    (hold_ne : args.a2 ≠ 0#64)
    (hsz : args.a3 = 8#64)
    (hnoflush : args.a0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragPtsTo args.a1 dq actBs •
        LinuxMemFrag.fragPtsToUninit args.a2 32)) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions
              (updateSigActions acts (args.a0.truncate 32)
                (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)) •
            (LinuxMemFrag.fragPtsTo args.a1 dq actBs •
             LinuxMemFrag.fragPtsTo args.a2 (.own 1)
               (SigAction.toBytes (acts (args.a0.truncate 32))))) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
  have hrest := linuxMemRel_mono_right hrel
  have hactRel := linuxMemRel_mono_left hrest
  obtain ⟨hcw, hbound2⟩ := canWrite_and_bound hva (by decide) (by decide) (linuxMemRel_mono_right hrest)
  have heval := execRtSigaction_set_eval hva hacts hactRel hact_ne hvalid hsz
  have hpend_eq : evalRtSigactionPending (args.a0.truncate 32) os.sigPending actBs = os.sigPending :=
    evalRtSigactionPending_eq_of_no_abrt_ign hvalid.2.1 hvalid.2.2.1 hsig.2.1 hnoflush
  let oldBytes := SigAction.toBytes (acts (args.a0.truncate 32))
  let acts' := updateSigActions acts (args.a0.truncate 32)
    (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)
  have heval' : execRtSigaction env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 oldBytes) { os with sigActions := acts' } 0#64 := by
    rw [heval]
    have hold_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    simp only [hold_beq, Bool.false_eq_true, ↓reduceIte, hbound2, Bool.not_true, hcw,
      Bool.or_false, hpend_eq]
    rfl
  rw [heval']
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by rw [length_sigAction_toBytes]; exact hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    LinuxMemFrag.fragSigActions acts' • (LinuxMemFrag.fragPtsTo args.a1 dq actBs •
      LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBytes),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 := linuxMemRel_upd_sigActions (acts' := acts')
    (frame := LinuxMemFrag.fragPtsTo args.a1 dq actBs • (LinuxMemFrag.fragPtsToUninit args.a2 32 • frame))
    (linuxMemRel_perm (by ac_rfl) hfr)
  have h2 : LinuxMemRel env.cfg m { os with sigActions := acts' }
      (LinuxMemFrag.fragPtsToUninit args.a2 oldBytes.length •
        (LinuxMemFrag.fragSigActions acts' • (LinuxMemFrag.fragPtsTo args.a1 dq actBs • frame))) := by
    rw [length_sigAction_toBytes]; exact linuxMemRel_perm (by ac_rfl) h1
  exact linuxMemRel_perm (by ac_rfl) (linuxMemRel_upd_uninit_writeBytes h2)

/-- `rt_sigaction(signum, act, oldact, 8)` without `fragSigPending`, writing into initialized
    `fragPtsTo oldact`. -/
theorem linuxStep_rt_sigaction_set_old_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {dq : Iris.DFrac} {actBs oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hact_ne : args.a1 ≠ 0#64)
    (hvalid : ValidRtSigactionSet (args.a0.truncate 32) actBs)
    (hold_ne : args.a2 ≠ 0#64)
    (hold_len : oldBs.length = 32)
    (hsz : args.a3 = 8#64)
    (hnoflush : args.a0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragPtsTo args.a1 dq actBs •
        LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBs)) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions
              (updateSigActions acts (args.a0.truncate 32)
                (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)) •
            (LinuxMemFrag.fragPtsTo args.a1 dq actBs •
             LinuxMemFrag.fragPtsTo args.a2 (.own 1)
               (SigAction.toBytes (acts (args.a0.truncate 32))))) :=
  linuxSyscallStep_ptsTo_of_uninit_perm
    (LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragPtsTo args.a1 dq actBs)
    hold_len (linuxStep_rt_sigaction_set_old hact_ne hvalid hold_ne hsz hnoflush)
    (by ac_rfl) (by ac_rfl)

/-- `rt_sigaction(signum, act, NULL, 8)` updating `fragSigActions` and `fragSigPending` via
    `evalRtSigactionPending`. -/
theorem linuxStep_rt_sigaction_set_null_pending {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {pend : BitVec 64} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hact_ne : args.a1 ≠ 0#64)
    (hvalid : ValidRtSigactionSet (args.a0.truncate 32) actBs)
    (hold : args.a2 = 0#64)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigPending pend •
        LinuxMemFrag.fragPtsTo args.a1 dq actBs)) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions
              (updateSigActions acts (args.a0.truncate 32)
                (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)) •
            (LinuxMemFrag.fragSigPending (evalRtSigactionPending (args.a0.truncate 32) pend actBs) •
             LinuxMemFrag.fragPtsTo args.a1 dq actBs)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
  have hrest := linuxMemRel_mono_right hrel
  have hpend := linuxMemRel_sigPending_eq (linuxMemRel_mono_left hrest)
  have hactRel := linuxMemRel_mono_right hrest
  have heval := execRtSigaction_set_eval hva hacts hactRel hact_ne hvalid hsz
  let acts' := updateSigActions acts (args.a0.truncate 32)
    (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)
  let pend' := evalRtSigactionPending (args.a0.truncate 32) pend actBs
  have heval' : execRtSigaction env.abi args m os =
      SyscallResult.retVal m { os with sigActions := acts', sigPending := pend' } 0#64 := by
    rw [heval]; simp only [hold, beq_self_eq_true, ↓reduceIte, hpend]; rfl
  rw [heval']
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva,
    by dsimp only [SyscallResult.retVal, pend']; rw [← hpend]; exact sigStateInvCore_evalRtSigactionPending hsig,
    LinuxMemFrag.fragSigActions acts' • (LinuxMemFrag.fragSigPending pend' •
      LinuxMemFrag.fragPtsTo args.a1 dq actBs),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 := linuxMemRel_upd_sigActions (acts' := acts')
    (frame := LinuxMemFrag.fragSigPending pend • (LinuxMemFrag.fragPtsTo args.a1 dq actBs • frame))
    (linuxMemRel_perm (by ac_rfl) hfr)
  have h2 := linuxMemRel_upd_sigPending (pend' := pend')
    (frame := LinuxMemFrag.fragSigActions acts' • (LinuxMemFrag.fragPtsTo args.a1 dq actBs • frame))
    (linuxMemRel_perm (by ac_rfl) h1)
  exact linuxMemRel_perm (by ac_rfl) h2

/-- `rt_sigaction(signum, act, oldact, 8)` updating `fragSigActions` / `fragSigPending` and writing
    the previous 32-byte `struct k_sigaction` into `fragPtsToUninit oldact 32`. -/
theorem linuxStep_rt_sigaction_set_old_pending {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {pend : BitVec 64} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hact_ne : args.a1 ≠ 0#64)
    (hvalid : ValidRtSigactionSet (args.a0.truncate 32) actBs)
    (hold_ne : args.a2 ≠ 0#64)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigPending pend •
        (LinuxMemFrag.fragPtsTo args.a1 dq actBs • LinuxMemFrag.fragPtsToUninit args.a2 32)))
      onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions
              (updateSigActions acts (args.a0.truncate 32)
                (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)) •
            (LinuxMemFrag.fragSigPending (evalRtSigactionPending (args.a0.truncate 32) pend actBs) •
             (LinuxMemFrag.fragPtsTo args.a1 dq actBs •
              LinuxMemFrag.fragPtsTo args.a2 (.own 1)
                (SigAction.toBytes (acts (args.a0.truncate 32)))))) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
  have hr1 := linuxMemRel_mono_right hrel
  have hpend := linuxMemRel_sigPending_eq (linuxMemRel_mono_left hr1)
  have hr2 := linuxMemRel_mono_right hr1
  have hactRel := linuxMemRel_mono_left hr2
  obtain ⟨hcw, hbound2⟩ := canWrite_and_bound hva (by decide) (by decide) (linuxMemRel_mono_right hr2)
  have heval := execRtSigaction_set_eval hva hacts hactRel hact_ne hvalid hsz
  let oldBytes := SigAction.toBytes (acts (args.a0.truncate 32))
  let acts' := updateSigActions acts (args.a0.truncate 32)
    (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)
  let pend' := evalRtSigactionPending (args.a0.truncate 32) pend actBs
  have heval' : execRtSigaction env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 oldBytes)
        { os with sigActions := acts', sigPending := pend' } 0#64 := by
    rw [heval]
    have hold_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    simp only [hold_beq, Bool.false_eq_true, ↓reduceIte, hbound2, Bool.not_true, hcw,
      Bool.or_false, hpend]
    rfl
  rw [heval']
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by rw [length_sigAction_toBytes]; exact hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _,
    by dsimp only [SyscallResult.retVal, pend']; rw [← hpend]; exact sigStateInvCore_evalRtSigactionPending hsig,
    LinuxMemFrag.fragSigActions acts' • (LinuxMemFrag.fragSigPending pend' •
      (LinuxMemFrag.fragPtsTo args.a1 dq actBs • LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBytes)),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 := linuxMemRel_upd_sigActions (acts' := acts')
    (frame := LinuxMemFrag.fragSigPending pend •
      (LinuxMemFrag.fragPtsTo args.a1 dq actBs • (LinuxMemFrag.fragPtsToUninit args.a2 32 • frame)))
    (linuxMemRel_perm (by ac_rfl) hfr)
  have h2 := linuxMemRel_upd_sigPending (pend' := pend')
    (frame := LinuxMemFrag.fragSigActions acts' •
      (LinuxMemFrag.fragPtsTo args.a1 dq actBs • (LinuxMemFrag.fragPtsToUninit args.a2 32 • frame)))
    (linuxMemRel_perm (by ac_rfl) h1)
  have h3 : LinuxMemRel env.cfg m { os with sigActions := acts', sigPending := pend' }
      (LinuxMemFrag.fragPtsToUninit args.a2 oldBytes.length •
        (LinuxMemFrag.fragSigActions acts' • (LinuxMemFrag.fragSigPending pend' •
          (LinuxMemFrag.fragPtsTo args.a1 dq actBs • frame)))) := by
    rw [length_sigAction_toBytes]; exact linuxMemRel_perm (by ac_rfl) h2
  exact linuxMemRel_perm (by ac_rfl) (linuxMemRel_upd_uninit_writeBytes h3)

/-- `rt_sigaction(signum, act, oldact, 8)` with `fragSigPending`, writing into initialized
    `fragPtsTo oldact`. -/
theorem linuxStep_rt_sigaction_set_old_pending_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {pend : BitVec 64} {dq : Iris.DFrac}
    {actBs oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hact_ne : args.a1 ≠ 0#64)
    (hvalid : ValidRtSigactionSet (args.a0.truncate 32) actBs)
    (hold_ne : args.a2 ≠ 0#64)
    (hold_len : oldBs.length = 32)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigaction) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigPending pend •
        (LinuxMemFrag.fragPtsTo args.a1 dq actBs • LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBs)))
      onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions
              (updateSigActions acts (args.a0.truncate 32)
                (evalRtSigactionUpdateAbi env.abi.uapiSaFlags actBs)) •
            (LinuxMemFrag.fragSigPending (evalRtSigactionPending (args.a0.truncate 32) pend actBs) •
             (LinuxMemFrag.fragPtsTo args.a1 dq actBs •
              LinuxMemFrag.fragPtsTo args.a2 (.own 1)
                (SigAction.toBytes (acts (args.a0.truncate 32)))))) :=
  linuxSyscallStep_ptsTo_of_uninit_perm
    (LinuxMemFrag.fragSigActions acts •
      (LinuxMemFrag.fragSigPending pend • LinuxMemFrag.fragPtsTo args.a1 dq actBs))
    hold_len (linuxStep_rt_sigaction_set_old_pending hact_ne hvalid hold_ne hsz)
    (by ac_rfl) (by ac_rfl)

/-! ## 2. `sigaltstack` (`AsmCore.execSigaltstack`) -/

/-- `sigaltstack(NULL, NULL)` no-op query returning `0`. -/
theorem linuxStep_sigaltstack_query_null {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (huss : args.a0 = 0#64)
    (huoss : args.a1 = 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execSigaltstack) args {} onExit onOom
      (fun r f => r = 0#64 ∧ f = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold execSigaltstack
  simp only [huss, huoss, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true]

/-- `sigaltstack(NULL, uoss)` query writing the current 24-byte `stack_t` into
    `fragPtsToUninit uoss 24`. -/
theorem linuxStep_sigaltstack_query_uoss {env : LinuxSyscallEnv} {args : SyscallArgs}
    {sas : SigAltStack}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (huss : args.a0 = 0#64)
    (huoss_ne : args.a1 ≠ 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execSigaltstack) args
      (LinuxMemFrag.fragSigAltStack sas • LinuxMemFrag.fragPtsToUninit args.a1 24) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigAltStack sas •
          LinuxMemFrag.fragPtsTo args.a1 (.own 1) (sas.toBytes args.sp)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsas := linuxMemRel_sigAltStack_eq (linuxMemRel_mono_left hrel)
  obtain ⟨hcw, hbound⟩ := canWrite_and_bound hva (by decide) (by decide) (linuxMemRel_mono_right hrel)
  have heval : execSigaltstack env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 (sas.toBytes args.sp)) os 0#64 := by
    unfold execSigaltstack
    have huoss_beq : (args.a1 == 0#64) = false := beq_eq_false_iff_ne.mpr huoss_ne
    simp only [huss, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hsas, huoss_beq, hbound, Bool.not_true, hcw, Bool.or_false]
  rw [heval]
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by rw [length_sigAltStack_toBytes]; exact hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    LinuxMemFrag.fragSigAltStack sas • LinuxMemFrag.fragPtsTo args.a1 (.own 1) (sas.toBytes args.sp),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a1 (sas.toBytes args.sp).length •
        (LinuxMemFrag.fragSigAltStack sas • frame)) := by
    rw [length_sigAltStack_toBytes]; exact linuxMemRel_perm (by ac_rfl) hfr
  exact linuxMemRel_perm (by ac_rfl) (linuxMemRel_upd_uninit_writeBytes h1)

/-- `sigaltstack(NULL, uoss)` query writing into initialized `fragPtsTo uoss`. -/
theorem linuxStep_sigaltstack_query_uoss_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {sas : SigAltStack} {oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (huss : args.a0 = 0#64)
    (huoss_ne : args.a1 ≠ 0#64)
    (huoss_len : oldBs.length = 24) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execSigaltstack) args
      (LinuxMemFrag.fragSigAltStack sas • LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBs)
      onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigAltStack sas •
          LinuxMemFrag.fragPtsTo args.a1 (.own 1) (sas.toBytes args.sp)) :=
  linuxSyscallStep_ptsTo_of_uninit huoss_len
    (linuxStep_sigaltstack_query_uoss huss huoss_ne)

private theorem execSigaltstack_set_eval {env : LinuxSyscallEnv} {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {sas : SigAltStack} {dq : Iris.DFrac}
    {ussBs : List (BitVec 8)}
    (hva : UserVaMappedCore env.cfg.vaLimit m)
    (hsas : os.sigAltStack = sas)
    (hussRel : LinuxMemRel env.cfg m os (LinuxMemFrag.fragPtsTo args.a0 dq ussBs))
    (huss_ne : args.a0 ≠ 0#64)
    (hvalid : ValidSigAltStackSetAbi env.abi.minSigStkSz.toNat sas args.sp ussBs) :
    let os1 := os.setSigAltStack (evalSigAltStackUpdate ussBs)
    execSigaltstack env.abi args m os =
      if args.a1 == 0#64 then SyscallResult.retVal m os1 0#64
      else if !decide (args.a1.toNat + 24 ≤ 2 ^ 64) || !m.canWrite args.a1 24 then
        SyscallResult.retVal m os1 EFAULT_RET
      else
        SyscallResult.retVal (m.writeBytes args.a1 (sas.toBytes args.sp)) os1 0#64 := by
  obtain ⟨hlen24, honFalse, hmodeOk⟩ := hvalid
  obtain ⟨hcr24, hallR, hbound1⟩ := canRead_and_bound hva (by decide) (by decide) hlen24 hussRel
  have hbytes := linuxMemRel_ptsTo_bytes hussRel
  have hrSp : m.read64 args.a0 = word64OfBytesLE ussBs 0 := by
    simpa [BitVec.add_zero] using read64_eq_word64OfBytesLE (off := 0) (by omega) (fun i hi => (hbytes i hi).2.1)
  have hrFl : m.read32 (args.a0 + 8#64) = word32OfBytesLE ussBs 8 :=
    read32_eq_word32OfBytesLE (off := 8) (by omega) (fun i hi => (hbytes i hi).2.1)
  have hrSz : m.read64 (args.a0 + 16#64) = word64OfBytesLE ussBs 16 :=
    read64_eq_word64OfBytesLE (off := 16) (by omega) (fun i hi => (hbytes i hi).2.1)
  unfold execSigaltstack
  have huss_beq : (args.a0 == 0#64) = false := beq_eq_false_iff_ne.mpr huss_ne
  let ssSp := word64OfBytesLE ussBs 0
  let ssFlags := word32OfBytesLE ussBs 8
  let ssSize := word64OfBytesLE ussBs 16
  let ssMode := ssFlags &&& ~~~SS_AUTODISARM
  have hmodeFalse : ((args.a0 != 0#64) && (ssMode != SS_DISABLE) &&
      (ssMode != SS_ONSTACK) && (ssMode != 0#32)) = false := by
    rcases hmodeOk with hdis | ⟨hon | hz, _⟩
    · simp [ssMode, ssFlags, hdis]
    · simp [ssMode, ssFlags, hon]
    · simp [ssMode, ssFlags, hz]
  have hnomemFalse : ((args.a0 != 0#64) && (ssMode != SS_DISABLE) &&
      decide (ssSize.toNat < env.abi.minSigStkSz.toNat) &&
      (sas != { sp := ssSp, size := ssSize, ssFlags := ssFlags })) = false := by
    rcases hmodeOk with hdis | ⟨_, hsize | heq⟩
    · simp [ssMode, ssFlags, hdis]
    · have hnot : ¬ (ssSize.toNat < env.abi.minSigStkSz.toNat) := Nat.not_lt.mpr hsize
      simp [hnot]
    · simp only [ssSp, ssFlags, ssSize, heq, sigAltStack_bne_self, Bool.and_false]
  have hosEq : (if ssMode == SS_DISABLE then
        os.setSigAltStack { sp := 0#64, size := 0#64, ssFlags := ssFlags }
      else os.setSigAltStack { sp := ssSp, size := ssSize, ssFlags := ssFlags }) =
      os.setSigAltStack (evalSigAltStackUpdate ussBs) := by
    unfold evalSigAltStackUpdate
    dsimp only [ssSp, ssFlags, ssSize, ssMode]
    split <;> rfl
  dsimp only [ssSp, ssFlags, ssSize, ssMode] at hmodeFalse hnomemFalse hosEq
  simp only [hrSp, hrFl, hrSz, hbound1, Bool.not_true, hallR, Bool.or_false, Bool.and_false,
    hcr24, hsas, honFalse, huss_beq, hmodeFalse, hnomemFalse, Bool.false_eq_true, ↓reduceIte, hosEq]

/-- `sigaltstack(uss, NULL)` updating `fragSigAltStack` from a valid 24-byte `stack_t` buffer. -/
theorem linuxStep_sigaltstack_set_null {env : LinuxSyscallEnv} {args : SyscallArgs}
    {sas : SigAltStack} {dq : Iris.DFrac} {ussBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (huss_ne : args.a0 ≠ 0#64)
    (hvalid : ValidSigAltStackSetAbi env.abi.minSigStkSz.toNat sas args.sp ussBs)
    (huoss : args.a1 = 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execSigaltstack) args
      (LinuxMemFrag.fragSigAltStack sas • LinuxMemFrag.fragPtsTo args.a0 dq ussBs) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigAltStack (evalSigAltStackUpdate ussBs) •
          LinuxMemFrag.fragPtsTo args.a0 dq ussBs) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsas := linuxMemRel_sigAltStack_eq (linuxMemRel_mono_left hrel)
  have heval := execSigaltstack_set_eval hva hsas (linuxMemRel_mono_right hrel) huss_ne hvalid
  have heval' : execSigaltstack env.abi args m os =
      SyscallResult.retVal m (os.setSigAltStack (evalSigAltStackUpdate ussBs)) 0#64 := by
    rw [heval]; simp only [huoss, beq_self_eq_true, ↓reduceIte]
  rw [heval']
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragSigAltStack (evalSigAltStackUpdate ussBs) •
      LinuxMemFrag.fragPtsTo args.a0 dq ussBs,
    fun frame hfr => ?_, rfl, rfl⟩
  exact linuxMemRel_perm (by ac_rfl)
    (linuxMemRel_upd_sigAltStack (sas' := evalSigAltStackUpdate ussBs)
      (frame := LinuxMemFrag.fragPtsTo args.a0 dq ussBs • frame)
      (linuxMemRel_perm (by ac_rfl) hfr))

/-- `sigaltstack(uss, uoss)` updating `fragSigAltStack` and writing the previous 24-byte `stack_t`
    into `fragPtsToUninit uoss 24`. -/
theorem linuxStep_sigaltstack_set_uoss {env : LinuxSyscallEnv} {args : SyscallArgs}
    {sas : SigAltStack} {dq : Iris.DFrac} {ussBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (huss_ne : args.a0 ≠ 0#64)
    (hvalid : ValidSigAltStackSetAbi env.abi.minSigStkSz.toNat sas args.sp ussBs)
    (huoss_ne : args.a1 ≠ 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execSigaltstack) args
      (LinuxMemFrag.fragSigAltStack sas • (LinuxMemFrag.fragPtsTo args.a0 dq ussBs •
        LinuxMemFrag.fragPtsToUninit args.a1 24)) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigAltStack (evalSigAltStackUpdate ussBs) •
          (LinuxMemFrag.fragPtsTo args.a0 dq ussBs •
           LinuxMemFrag.fragPtsTo args.a1 (.own 1) (sas.toBytes args.sp))) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsas := linuxMemRel_sigAltStack_eq (linuxMemRel_mono_left hrel)
  have hrest := linuxMemRel_mono_right hrel
  have hussRel := linuxMemRel_mono_left hrest
  obtain ⟨hcw, hbound2⟩ := canWrite_and_bound hva (by decide) (by decide) (linuxMemRel_mono_right hrest)
  have heval := execSigaltstack_set_eval hva hsas hussRel huss_ne hvalid
  let sas' := evalSigAltStackUpdate ussBs
  let oldBytes := sas.toBytes args.sp
  have heval' : execSigaltstack env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 oldBytes) (os.setSigAltStack sas') 0#64 := by
    rw [heval]
    have huoss_beq : (args.a1 == 0#64) = false := beq_eq_false_iff_ne.mpr huoss_ne
    simp only [huoss_beq, Bool.false_eq_true, ↓reduceIte, hbound2, Bool.not_true, hcw, Bool.or_false]
    rfl
  rw [heval']
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by rw [length_sigAltStack_toBytes]; exact hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    LinuxMemFrag.fragSigAltStack sas' • (LinuxMemFrag.fragPtsTo args.a0 dq ussBs •
      LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBytes),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 := linuxMemRel_upd_sigAltStack (sas' := sas')
    (frame := LinuxMemFrag.fragPtsTo args.a0 dq ussBs • (LinuxMemFrag.fragPtsToUninit args.a1 24 • frame))
    (linuxMemRel_perm (by ac_rfl) hfr)
  have h2 : LinuxMemRel env.cfg m (os.setSigAltStack sas')
      (LinuxMemFrag.fragPtsToUninit args.a1 oldBytes.length •
        (LinuxMemFrag.fragSigAltStack sas' • (LinuxMemFrag.fragPtsTo args.a0 dq ussBs • frame))) := by
    rw [length_sigAltStack_toBytes]; exact linuxMemRel_perm (by ac_rfl) h1
  exact linuxMemRel_perm (by ac_rfl) (linuxMemRel_upd_uninit_writeBytes h2)

/-- `sigaltstack(uss, uoss)` writing into initialized `fragPtsTo uoss`. -/
theorem linuxStep_sigaltstack_set_uoss_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {sas : SigAltStack} {dq : Iris.DFrac} {ussBs oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (huss_ne : args.a0 ≠ 0#64)
    (hvalid : ValidSigAltStackSetAbi env.abi.minSigStkSz.toNat sas args.sp ussBs)
    (huoss_ne : args.a1 ≠ 0#64)
    (huoss_len : oldBs.length = 24) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execSigaltstack) args
      (LinuxMemFrag.fragSigAltStack sas • (LinuxMemFrag.fragPtsTo args.a0 dq ussBs •
        LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBs)) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigAltStack (evalSigAltStackUpdate ussBs) •
          (LinuxMemFrag.fragPtsTo args.a0 dq ussBs •
           LinuxMemFrag.fragPtsTo args.a1 (.own 1) (sas.toBytes args.sp))) :=
  linuxSyscallStep_ptsTo_of_uninit_perm
    (LinuxMemFrag.fragSigAltStack sas • LinuxMemFrag.fragPtsTo args.a0 dq ussBs)
    huoss_len (linuxStep_sigaltstack_set_uoss huss_ne hvalid huoss_ne)
    (by ac_rfl) (by ac_rfl)

/-! ## 3. `rt_sigprocmask` (`AsmCore.execRtSigprocmask`) -/

/-- `rt_sigprocmask(how, NULL, NULL, 8)` no-op query returning `0`. -/
theorem linuxStep_rt_sigprocmask_query {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hset : args.a1 = 0#64)
    (hold : args.a2 = 0#64)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args {} onExit onOom
      (fun r f => r = 0#64 ∧ f = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ hsig => ?_
  unfold execRtSigprocmask
  have hdeliv : os.sigPending &&& ~~~os.sigMask = 0#64 := hsig.1
  simp only [hset, hold, hsz, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, hdeliv]

/-- `rt_sigprocmask(how, NULL, oldset, 8)` query writing the current 8-byte mask into
    `fragPtsToUninit oldset 8` without requiring `fragSigMask`. -/
theorem linuxStep_rt_sigprocmask_query_old {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hset : args.a1 = 0#64)
    (hold_ne : args.a2 ≠ 0#64)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragPtsToUninit args.a2 8) onExit onOom
      (fun r f => r = 0#64 ∧ ∃ mask : BitVec 64,
        f = LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 mask)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hcw, hbound⟩ := canWrite_and_bound hva (by decide) (by decide) hrel
  have heval : execRtSigprocmask env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 (leBytes64 os.sigMask)) os 0#64 := by
    unfold execRtSigprocmask
    have hold_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    have hdeliv : os.sigPending &&& ~~~os.sigMask = 0#64 := hsig.1
    simp only [hset, hsz, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hold_beq, hbound, Bool.not_true, hcw, Bool.or_false, hdeliv]
  rw [heval]
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by simpa [leBytes64] using hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 os.sigMask),
    fun frame hfr => ?_, rfl, os.sigMask, rfl⟩
  exact linuxMemRel_upd_uninit_writeBytes (by simpa [SyscallResult.retVal, leBytes64] using hfr)

/-- `rt_sigprocmask(how, NULL, oldset, 8)` query writing into initialized `fragPtsTo oldset`. -/
theorem linuxStep_rt_sigprocmask_query_old_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hset : args.a1 = 0#64)
    (hold_ne : args.a2 ≠ 0#64)
    (hold_len : oldBs.length = 8)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBs) onExit onOom
      (fun r f => r = 0#64 ∧ ∃ mask : BitVec 64,
        f = LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 mask)) :=
  linuxSyscallStep_ptsTo_of_uninit_sole hold_len
    (linuxStep_rt_sigprocmask_query_old hset hold_ne hsz)

/-- `rt_sigprocmask(how, NULL, oldset, 8)` query owning `fragSigMask mask`, writing
    `leBytes64 mask` into `fragPtsToUninit oldset 8`. -/
theorem linuxStep_rt_sigprocmask_query_old_own {env : LinuxSyscallEnv} {args : SyscallArgs}
    {mask : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hset : args.a1 = 0#64)
    (hold_ne : args.a2 ≠ 0#64)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragPtsToUninit args.a2 8) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 mask)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left hrel)
  obtain ⟨hcw, hbound⟩ := canWrite_and_bound hva (by decide) (by decide) (linuxMemRel_mono_right hrel)
  have heval : execRtSigprocmask env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 (leBytes64 mask)) os 0#64 := by
    unfold execRtSigprocmask
    have hold_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    have hdeliv : os.sigPending &&& ~~~mask = 0#64 := hmask ▸ hsig.1
    simp only [hset, hsz, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hold_beq, hbound, Bool.not_true, hcw, Bool.or_false, hmask, hdeliv]
  rw [heval]
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by simpa [leBytes64] using hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 mask),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a2 (leBytes64 mask).length •
        (LinuxMemFrag.fragSigMask mask • frame)) := by
    simp only [leBytes64, List.length_cons, List.length_nil]
    exact linuxMemRel_perm (by ac_rfl) hfr
  exact linuxMemRel_perm (by ac_rfl) (linuxMemRel_upd_uninit_writeBytes h1)

/-- `rt_sigprocmask(how, NULL, oldset, 8)` query owning `fragSigMask mask`, writing into
    initialized `fragPtsTo oldset`. -/
theorem linuxStep_rt_sigprocmask_query_old_own_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {mask : BitVec 64} {oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hset : args.a1 = 0#64)
    (hold_ne : args.a2 ≠ 0#64)
    (hold_len : oldBs.length = 8)
    (hsz : args.a3 = 8#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBs) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 mask)) :=
  linuxSyscallStep_ptsTo_of_uninit hold_len
    (linuxStep_rt_sigprocmask_query_old_own hset hold_ne hsz)

private theorem execRtSigprocmask_set_eval {env : LinuxSyscallEnv} {args : SyscallArgs}
    {m mem2 : Memory} {os : LinuxOsState} {mask ret2 : BitVec 64} {dq : Iris.DFrac}
    {setBs : List (BitVec 8)}
    (hva : UserVaMappedCore env.cfg.vaLimit m)
    (hmask : os.sigMask = mask)
    (hsetRel : LinuxMemRel env.cfg m os (LinuxMemFrag.fragPtsTo args.a1 dq setBs))
    (hhow : ValidRtSigprocmaskHow (args.a0.truncate 32))
    (hset_ne : args.a1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hsz : args.a3 = 8#64)
    (hmem2 : (if args.a2 == 0#64 then (m, 0#64)
      else if !decide (args.a2.toNat + 8 ≤ 2 ^ 64) || !m.canWrite args.a2 8 then (m, EFAULT_RET)
      else (m.writeBytes args.a2 (leBytes64 mask), 0#64)) = (mem2, ret2)) :
    execRtSigprocmask env.abi args m os =
      if (os.sigPending &&& ~~~evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) == 0#64 then
        SyscallResult.retVal mem2 (os.setSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs)) ret2
      else if (os.sigPending &&& ~~~evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) == SIGABRT_MASK then
        let os2 := (os.setSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs)).setSigPending
          (os.sigPending &&& ~~~SIGABRT_MASK)
        let disp := (os2.getSigAction LINUX_SIGABRT).handler
        if disp == SIG_DFL then
          { mem := mem2, os := os2, status := .Signaled 6#7, ret := ret2, writeRet := true, advancePc := true }
        else if disp == SIG_IGN then SyscallResult.retVal mem2 os2 ret2
        else { mem := mem2, os := os2, status := .Exception "unmodeled signal handler delivery",
               ret := ret2, writeRet := true, advancePc := true }
      else
        { mem := mem2, os := os.setSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs),
          status := .Exception "unmodeled pending signal delivery",
          ret := ret2, writeRet := true, advancePc := true } := by
  obtain ⟨hcr8, hallR, hbound1⟩ := canRead_and_bound hva (by decide) (by decide) hset_len hsetRel
  have hbytes := linuxMemRel_ptsTo_bytes hsetRel
  have hr64 : m.read64 args.a1 = word64OfBytesLE setBs 0 := by
    simpa [BitVec.add_zero] using read64_eq_word64OfBytesLE (off := 0) (by omega) (fun i hi => (hbytes i hi).2.1)
  unfold execRtSigprocmask
  dsimp only
  have hset_beq : (args.a1 == 0#64) = false := beq_eq_false_iff_ne.mpr hset_ne
  have hhow_guard' : (args.a1 != 0#64 && args.a0.truncate 32 != 0#32 &&
      args.a0.truncate 32 != 1#32 && args.a0.truncate 32 != 2#32) = false := by
    rcases hhow with hh | hh | hh <;> simp [hh]
  have hnm : ((if args.a0.truncate 32 == 0#32 then mask ||| word64OfBytesLE setBs 0
      else if args.a0.truncate 32 == 1#32 then mask &&& ~~~word64OfBytesLE setBs 0
      else word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK) =
      evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs := rfl
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbound1, Bool.not_true,
    Bool.and_false, hallR, hcr8, hhow_guard', hset_beq, hmask, hr64, hnm, hmem2]
  rfl

/-- `rt_sigprocmask(how, set, NULL, 8)` updating `fragSigMask` when no pending signal becomes
    deliverable (`(pend &&& ~~~newMask) = 0#64`). -/
theorem linuxStep_rt_sigprocmask_set_mask {env : LinuxSyscallEnv} {args : SyscallArgs}
    {mask pend : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hhow : ValidRtSigprocmaskHow (args.a0.truncate 32))
    (hset_ne : args.a1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : args.a2 = 0#64)
    (hsz : args.a3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) = 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigMask mask • (LinuxMemFrag.fragSigPending pend •
        LinuxMemFrag.fragPtsTo args.a1 dq setBs)) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) •
            (LinuxMemFrag.fragSigPending pend • LinuxMemFrag.fragPtsTo args.a1 dq setBs)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left hrel)
  have hrest := linuxMemRel_mono_right hrel
  have hpend := linuxMemRel_sigPending_eq (linuxMemRel_mono_left hrest)
  have hsetRel := linuxMemRel_mono_right hrest
  have heval := execRtSigprocmask_set_eval hva hmask hsetRel hhow hset_ne hset_len hsz
    (mem2 := m) (ret2 := 0#64) (by simp [hold])
  let newMask := evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs
  have heval' : execRtSigprocmask env.abi args m os =
      SyscallResult.retVal m (os.setSigMask newMask) 0#64 := by
    rw [heval]
    simp only [hpend, hnodeliv, beq_self_eq_true, ↓reduceIte]
    rfl
  rw [heval']
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva,
    ⟨by simpa [SyscallResult.retVal, LinuxOsState.setSigMask, hpend] using hnodeliv, hsig.2⟩,
    LinuxMemFrag.fragSigMask newMask • (LinuxMemFrag.fragSigPending pend •
      LinuxMemFrag.fragPtsTo args.a1 dq setBs),
    fun frame hfr => ?_, rfl, rfl⟩
  exact linuxMemRel_perm (by ac_rfl)
    (linuxMemRel_upd_sigMask (mask' := newMask)
      (frame := LinuxMemFrag.fragSigPending pend • (LinuxMemFrag.fragPtsTo args.a1 dq setBs • frame))
      (linuxMemRel_perm (by ac_rfl) hfr))

/-- `rt_sigprocmask(how, set, oldset, 8)` updating `fragSigMask` and writing `leBytes64 mask` into
    `fragPtsToUninit oldset 8` when no pending signal becomes deliverable. -/
theorem linuxStep_rt_sigprocmask_set_mask_old {env : LinuxSyscallEnv} {args : SyscallArgs}
    {mask pend : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hhow : ValidRtSigprocmaskHow (args.a0.truncate 32))
    (hset_ne : args.a1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : args.a2 ≠ 0#64)
    (hsz : args.a3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) = 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigMask mask • (LinuxMemFrag.fragSigPending pend •
        (LinuxMemFrag.fragPtsTo args.a1 dq setBs • LinuxMemFrag.fragPtsToUninit args.a2 8)))
      onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) •
            (LinuxMemFrag.fragSigPending pend • (LinuxMemFrag.fragPtsTo args.a1 dq setBs •
             LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 mask)))) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left hrel)
  have hr1 := linuxMemRel_mono_right hrel
  have hpend := linuxMemRel_sigPending_eq (linuxMemRel_mono_left hr1)
  have hr2 := linuxMemRel_mono_right hr1
  have hsetRel := linuxMemRel_mono_left hr2
  obtain ⟨hcw, hbound2⟩ := canWrite_and_bound hva (by decide) (by decide) (linuxMemRel_mono_right hr2)
  have hold_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
  have heval := execRtSigprocmask_set_eval hva hmask hsetRel hhow hset_ne hset_len hsz
    (mem2 := m.writeBytes args.a2 (leBytes64 mask)) (ret2 := 0#64)
    (by simp only [hold_beq, Bool.false_eq_true, ↓reduceIte, hbound2, Bool.not_true, hcw, Bool.or_false])
  let newMask := evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs
  have heval' : execRtSigprocmask env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 (leBytes64 mask)) (os.setSigMask newMask) 0#64 := by
    rw [heval]
    simp only [hpend, hnodeliv, beq_self_eq_true, ↓reduceIte]
    rfl
  rw [heval']
  refine ⟨LinuxMem.writeBytes_keepsFrozen (by simpa [leBytes64] using hcw),
    rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva _ _,
    ⟨by simpa [SyscallResult.retVal, LinuxOsState.setSigMask, hpend] using hnodeliv, hsig.2⟩,
    LinuxMemFrag.fragSigMask newMask • (LinuxMemFrag.fragSigPending pend •
      (LinuxMemFrag.fragPtsTo args.a1 dq setBs •
       LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 mask))),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 := linuxMemRel_upd_sigMask (mask' := newMask)
    (frame := LinuxMemFrag.fragSigPending pend •
      (LinuxMemFrag.fragPtsTo args.a1 dq setBs • (LinuxMemFrag.fragPtsToUninit args.a2 8 • frame)))
    (linuxMemRel_perm (by ac_rfl) hfr)
  have h2 : LinuxMemRel env.cfg m (os.setSigMask newMask)
      (LinuxMemFrag.fragPtsToUninit args.a2 (leBytes64 mask).length •
        (LinuxMemFrag.fragSigMask newMask • (LinuxMemFrag.fragSigPending pend •
          (LinuxMemFrag.fragPtsTo args.a1 dq setBs • frame)))) := by
    simp only [leBytes64, List.length_cons, List.length_nil]
    exact linuxMemRel_perm (by ac_rfl) h1
  exact linuxMemRel_perm (by ac_rfl) (linuxMemRel_upd_uninit_writeBytes h2)

/-- `rt_sigprocmask(how, set, oldset, 8)` updating `fragSigMask` and writing `leBytes64 mask` into
    initialized `fragPtsTo oldset`. -/
theorem linuxStep_rt_sigprocmask_set_mask_old_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {mask pend : BitVec 64} {dq : Iris.DFrac} {setBs oldBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hhow : ValidRtSigprocmaskHow (args.a0.truncate 32))
    (hset_ne : args.a1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : args.a2 ≠ 0#64)
    (hold_len : oldBs.length = 8)
    (hsz : args.a3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) = 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigMask mask • (LinuxMemFrag.fragSigPending pend •
        (LinuxMemFrag.fragPtsTo args.a1 dq setBs • LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBs)))
      onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) •
            (LinuxMemFrag.fragSigPending pend • (LinuxMemFrag.fragPtsTo args.a1 dq setBs •
             LinuxMemFrag.fragPtsTo args.a2 (.own 1) (leBytes64 mask)))) :=
  linuxSyscallStep_ptsTo_of_uninit_perm
    (LinuxMemFrag.fragSigMask mask •
      (LinuxMemFrag.fragSigPending pend • LinuxMemFrag.fragPtsTo args.a1 dq setBs))
    hold_len (linuxStep_rt_sigprocmask_set_mask_old hhow hset_ne hset_len hold_ne hsz hnodeliv)
    (by ac_rfl) (by ac_rfl)

/-- `rt_sigprocmask(SIG_UNBLOCK, set, NULL, 8)` unblocking signals that do not clear `SIGABRT_MASK`,
    updating `fragSigMask` without requiring `fragSigPending` (via `SigStateInvCore`). -/
theorem linuxStep_rt_sigprocmask_unblock_nonabrt {env : LinuxSyscallEnv} {args : SyscallArgs}
    {mask : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hhow : args.a0.truncate 32 = 1#32)
    (hset_ne : args.a1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : args.a2 = 0#64)
    (hsz : args.a3 = 8#64)
    (hnoabrt : (word64OfBytesLE setBs 0 &&& SIGABRT_MASK) = 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragPtsTo args.a1 dq setBs) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigMask ((mask &&& ~~~word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK) •
            LinuxMemFrag.fragPtsTo args.a1 dq setBs) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left hrel)
  have hsetRel := linuxMemRel_mono_right hrel
  have heval := execRtSigprocmask_set_eval hva hmask hsetRel (Or.inr (Or.inl hhow)) hset_ne hset_len hsz
    (mem2 := m) (ret2 := 0#64) (by simp [hold])
  let newMask := (mask &&& ~~~word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK
  have hnm : evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs = newMask := by
    rw [hhow]; rfl
  have hdeliv0 : os.sigPending &&& ~~~newMask = 0#64 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h1 := congrArg (·[i]) hsig.1
    have h2 := congrArg (·[i]) hsig.2.1
    simp only [hmask, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 ⊢
    by_cases hi5 : i = 5
    · subst hi5
      have hw5 := congrArg (·[5]) hnoabrt
      simp only [BitVec.getElem_and, BitVec.getElem_zero, sigabrt_mask_bit_5, Bool.and_true] at hw5
      simpa [newMask, hw5, sig_unblockable_bit_5] using h1
    · have habrt : SIGABRT_MASK[i] = false := by clear h1 h2; revert i hi hi5; decide
      simp [habrt] at h2
      simp [h2]
  have heval' : execRtSigprocmask env.abi args m os =
      SyscallResult.retVal m (os.setSigMask newMask) 0#64 := by
    rw [heval]
    simp only [hnm, hdeliv0, beq_self_eq_true, ↓reduceIte]
  rw [heval']
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, ⟨hdeliv0, hsig.2⟩,
    LinuxMemFrag.fragSigMask newMask • LinuxMemFrag.fragPtsTo args.a1 dq setBs,
    fun frame hfr => ?_, rfl, rfl⟩
  exact linuxMemRel_perm (by ac_rfl)
    (linuxMemRel_upd_sigMask (mask' := newMask)
      (frame := LinuxMemFrag.fragPtsTo args.a1 dq setBs • frame)
      (linuxMemRel_perm (by ac_rfl) hfr))

/-- `rt_sigprocmask(how, set, NULL, 8)` synchronously delivering pending `SIGABRT` under `SIG_DFL`
    and terminating with `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`). -/
theorem linuxStep_rt_sigprocmask_deliver_sigabrt {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64} {dqSet dqFs : Iris.DFrac}
    {setBs outBs errBs : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hhow : ValidRtSigprocmaskHow (args.a0.truncate 32))
    (hset_ne : args.a1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : args.a2 = 0#64)
    (hsz : args.a3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) = SIGABRT_MASK)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigMask mask •
        (LinuxMemFrag.fragSigPending pend • (LinuxMemFrag.fragPtsTo args.a1 dqSet setBs •
          (LinuxMemFrag.fragStdout outBs • (LinuxMemFrag.fragStderr errBs •
            LinuxMemFrag.fragFsEntries dqFs entries))))))
      onExit onOom post := by
  refine ofDetSignaled6 (fun m os hrel => ?_) hexit fun m os hva _ hrel => ?_
  · have hr1 := linuxMemRel_mono_right hrel
    have hr2 := linuxMemRel_mono_right hr1
    have hr3 := linuxMemRel_mono_right hr2
    have hr4 := linuxMemRel_mono_right hr3
    have hr5 := linuxMemRel_mono_right hr4
    exact ⟨linuxMemRel_stdout_eq (linuxMemRel_mono_left hr4),
      linuxMemRel_stderr_eq (linuxMemRel_mono_left hr5),
      (linuxMemRel_fsEntries_eq (linuxMemRel_mono_right hr5)).2⟩
  · have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
    have hr1 := linuxMemRel_mono_right hrel
    have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left hr1)
    have hr2 := linuxMemRel_mono_right hr1
    have hpend := linuxMemRel_sigPending_eq (linuxMemRel_mono_left hr2)
    have hr3 := linuxMemRel_mono_right hr2
    have hsetRel := linuxMemRel_mono_left hr3
    have heval := execRtSigprocmask_set_eval hva hmask hsetRel hhow hset_ne hset_len hsz
      (mem2 := m) (ret2 := 0#64) (by simp [hold])
    have hne0 : (SIGABRT_MASK == 0#64) = false := by decide
    have hdisp : ((os.setSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs)).setSigPending
        (pend &&& ~~~SIGABRT_MASK)).getSigAction LINUX_SIGABRT = acts LINUX_SIGABRT := by
      simp [LinuxOsState.getSigAction, LinuxOsState.setSigPending, LinuxOsState.setSigMask, hacts]
    have heval' : execRtSigprocmask env.abi args m os =
        { mem := m
          os := (os.setSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs)).setSigPending
            (pend &&& ~~~SIGABRT_MASK)
          status := .Signaled 6#7, ret := 0#64, writeRet := true, advancePc := true } := by
      rw [heval]
      simp only [hpend, hdeliv, hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hdisp, hdfl]
    rw [heval']
    exact ⟨keepsFrozen_refl m, rfl, rfl, rfl⟩

/-- `rt_sigprocmask(how, set, oldset, 8)` with writable `fragPtsToUninit oldset 8` synchronously
    delivering pending `SIGABRT` under `SIG_DFL` and terminating with `.Signaled 6#7`. -/
theorem linuxStep_rt_sigprocmask_deliver_sigabrt_old {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64} {dqSet dqFs : Iris.DFrac}
    {setBs outBs errBs : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hhow : ValidRtSigprocmaskHow (args.a0.truncate 32))
    (hset_ne : args.a1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : args.a2 ≠ 0#64)
    (hsz : args.a3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) = SIGABRT_MASK)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigMask mask •
        (LinuxMemFrag.fragSigPending pend • (LinuxMemFrag.fragPtsTo args.a1 dqSet setBs •
          (LinuxMemFrag.fragStdout outBs • (LinuxMemFrag.fragStderr errBs •
            (LinuxMemFrag.fragFsEntries dqFs entries • LinuxMemFrag.fragPtsToUninit args.a2 8)))))))
      onExit onOom post := by
  refine ofDetSignaled6 (fun m os hrel => ?_) hexit fun m os hva _ hrel => ?_
  · have hr1 := linuxMemRel_mono_right hrel
    have hr2 := linuxMemRel_mono_right hr1
    have hr3 := linuxMemRel_mono_right hr2
    have hr4 := linuxMemRel_mono_right hr3
    have hr5 := linuxMemRel_mono_right hr4
    have hr6 := linuxMemRel_mono_right hr5
    exact ⟨linuxMemRel_stdout_eq (linuxMemRel_mono_left hr4),
      linuxMemRel_stderr_eq (linuxMemRel_mono_left hr5),
      (linuxMemRel_fsEntries_eq (linuxMemRel_mono_left hr6)).2⟩
  · have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
    have hr1 := linuxMemRel_mono_right hrel
    have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left hr1)
    have hr2 := linuxMemRel_mono_right hr1
    have hpend := linuxMemRel_sigPending_eq (linuxMemRel_mono_left hr2)
    have hr3 := linuxMemRel_mono_right hr2
    have hsetRel := linuxMemRel_mono_left hr3
    have hr4 := linuxMemRel_mono_right hr3
    have hr5 := linuxMemRel_mono_right hr4
    have hr6 := linuxMemRel_mono_right hr5
    obtain ⟨hcw, hbound2⟩ := canWrite_and_bound hva (by decide) (by decide) (linuxMemRel_mono_right hr6)
    have hold_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    have heval := execRtSigprocmask_set_eval hva hmask hsetRel hhow hset_ne hset_len hsz
      (mem2 := m.writeBytes args.a2 (leBytes64 mask)) (ret2 := 0#64)
      (by simp only [hold_beq, Bool.false_eq_true, ↓reduceIte, hbound2, Bool.not_true, hcw, Bool.or_false])
    have hne0 : (SIGABRT_MASK == 0#64) = false := by decide
    have hdisp : ((os.setSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs)).setSigPending
        (pend &&& ~~~SIGABRT_MASK)).getSigAction LINUX_SIGABRT = acts LINUX_SIGABRT := by
      simp [LinuxOsState.getSigAction, LinuxOsState.setSigPending, LinuxOsState.setSigMask, hacts]
    have heval' : execRtSigprocmask env.abi args m os =
        { mem := m.writeBytes args.a2 (leBytes64 mask)
          os := (os.setSigMask (evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs)).setSigPending
            (pend &&& ~~~SIGABRT_MASK)
          status := .Signaled 6#7, ret := 0#64, writeRet := true, advancePc := true } := by
      rw [heval]
      simp only [hpend, hdeliv, hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hdisp, hdfl]
    rw [heval']
    exact ⟨LinuxMem.writeBytes_keepsFrozen (by simpa [leBytes64] using hcw), rfl, rfl, rfl⟩

/-- `rt_sigprocmask(how, set, oldset, 8)` with initialized `fragPtsTo oldset`, synchronously
    delivering pending `SIGABRT` under `SIG_DFL`. -/
theorem linuxStep_rt_sigprocmask_deliver_sigabrt_old_ptsTo {env : LinuxSyscallEnv}
    {args : SyscallArgs} {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {dqSet dqFs : Iris.DFrac} {setBs oldBs outBs errBs : List (BitVec 8)}
    {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hhow : ValidRtSigprocmaskHow (args.a0.truncate 32))
    (hset_ne : args.a1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : args.a2 ≠ 0#64)
    (hold_len : oldBs.length = 8)
    (hsz : args.a3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (args.a0.truncate 32) mask setBs) = SIGABRT_MASK)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execRtSigprocmask) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigMask mask •
        (LinuxMemFrag.fragSigPending pend • (LinuxMemFrag.fragPtsTo args.a1 dqSet setBs •
          (LinuxMemFrag.fragStdout outBs • (LinuxMemFrag.fragStderr errBs •
            (LinuxMemFrag.fragFsEntries dqFs entries • LinuxMemFrag.fragPtsTo args.a2 (.own 1) oldBs)))))))
      onExit onOom post :=
  linuxSyscallStep_ptsTo_of_uninit_perm
    (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigMask mask •
      (LinuxMemFrag.fragSigPending pend • (LinuxMemFrag.fragPtsTo args.a1 dqSet setBs •
        (LinuxMemFrag.fragStdout outBs • (LinuxMemFrag.fragStderr errBs •
          LinuxMemFrag.fragFsEntries dqFs entries))))))
    hold_len (linuxStep_rt_sigprocmask_deliver_sigabrt_old hhow hset_ne hset_len hold_ne hsz hdeliv hdfl hexit)
    (by ac_rfl) (by ac_rfl)

/-! ## 4. `tkill` & `tgkill` (`AsmCore.execTkill`, `AsmCore.execTgkill`) -/

/-- `tkill(1, 0)` liveness probe returning `0`. -/
theorem linuxStep_tkill_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (htid : args.a0.truncate 32 = 1#32)
    (hsig : args.a1.truncate 32 = 0#32) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execTkill) args {} onExit onOom
      (fun r f => r = 0#64 ∧ f = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold execTkill
  rw [htid, hsig]; rfl

/-- `tgkill(1, 1, 0)` liveness probe returning `0`. -/
theorem linuxStep_tgkill_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (htgid : args.a0.truncate 32 = 1#32)
    (htid : args.a1.truncate 32 = 1#32)
    (hsig : args.a2.truncate 32 = 0#32) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execTgkill) args {} onExit onOom
      (fun r f => r = 0#64 ∧ f = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold execTgkill
  rw [htgid, htid, hsig]; rfl

/-- `tkill(1, SIGABRT)` when `SIGABRT` is blocked (`(mask &&& SIGABRT_MASK) ≠ 0#64`): queues
    `SIGABRT_MASK` in `fragSigPending` and returns `0`. -/
theorem linuxStep_tkill_sigabrt_blocked {env : LinuxSyscallEnv} {args : SyscallArgs}
    {mask pend : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (htid : args.a0.truncate 32 = 1#32)
    (hsig : args.a1.truncate 32 = LINUX_SIGABRT)
    (hblk : (mask &&& SIGABRT_MASK) ≠ 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execTkill) args
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending pend) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending (pend ||| SIGABRT_MASK)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsigInv hrel => ?_
  have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left hrel)
  have hpend := linuxMemRel_sigPending_eq (linuxMemRel_mono_right hrel)
  have heval : execTkill env.abi args m os =
      SyscallResult.retVal m (os.setSigPending (pend ||| SIGABRT_MASK)) 0#64 := by
    unfold execTkill
    rw [htid, hsig]
    have hblkB : (mask &&& SIGABRT_MASK != 0#64) = true := bne_iff_ne.mpr hblk
    simp only [show (1#32 : BitVec 32).sle 0#32 = false from by decide,
      bne_self_eq_false, show LINUX_SIGABRT.slt 0#32 = false from by decide,
      show ¬ (LINUX_SIGABRT.toNat > 64) from by decide, decide_false, Bool.or_false,
      show (LINUX_SIGABRT == 0#32) = false from by decide, beq_self_eq_true,
      hmask, hpend, hblkB, Bool.false_eq_true, ↓reduceIte]
  rw [heval]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva,
    by dsimp only [SyscallResult.retVal]; rw [← hpend]; exact sigStateInvCore_queue_sigabrt hsigInv (hmask ▸ hblk),
    LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending (pend ||| SIGABRT_MASK),
    fun frame hfr => ?_, rfl, rfl⟩
  exact linuxMemRel_perm (by ac_rfl)
    (linuxMemRel_upd_sigPending (pend' := pend ||| SIGABRT_MASK)
      (frame := LinuxMemFrag.fragSigMask mask • frame)
      (linuxMemRel_perm (by ac_rfl) hfr))

/-- `tgkill(1, 1, SIGABRT)` when `SIGABRT` is blocked (`(mask &&& SIGABRT_MASK) ≠ 0#64`): queues
    `SIGABRT_MASK` in `fragSigPending` and returns `0`. -/
theorem linuxStep_tgkill_sigabrt_blocked {env : LinuxSyscallEnv} {args : SyscallArgs}
    {mask pend : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (htgid : args.a0.truncate 32 = 1#32)
    (htid : args.a1.truncate 32 = 1#32)
    (hsig : args.a2.truncate 32 = LINUX_SIGABRT)
    (hblk : (mask &&& SIGABRT_MASK) ≠ 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execTgkill) args
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending pend) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending (pend ||| SIGABRT_MASK)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsigInv hrel => ?_
  have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left hrel)
  have hpend := linuxMemRel_sigPending_eq (linuxMemRel_mono_right hrel)
  have heval : execTgkill env.abi args m os =
      SyscallResult.retVal m (os.setSigPending (pend ||| SIGABRT_MASK)) 0#64 := by
    unfold execTgkill
    rw [htgid, htid, hsig]
    have hblkB : (mask &&& SIGABRT_MASK != 0#64) = true := bne_iff_ne.mpr hblk
    simp only [show (1#32 : BitVec 32).sle 0#32 = false from by decide,
      bne_self_eq_false, show LINUX_SIGABRT.slt 0#32 = false from by decide,
      show ¬ (LINUX_SIGABRT.toNat > 64) from by decide, decide_false, Bool.or_false,
      show (LINUX_SIGABRT == 0#32) = false from by decide, beq_self_eq_true,
      hmask, hpend, hblkB, Bool.false_eq_true, ↓reduceIte]
  rw [heval]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva,
    by dsimp only [SyscallResult.retVal]; rw [← hpend]; exact sigStateInvCore_queue_sigabrt hsigInv (hmask ▸ hblk),
    LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending (pend ||| SIGABRT_MASK),
    fun frame hfr => ?_, rfl, rfl⟩
  exact linuxMemRel_perm (by ac_rfl)
    (linuxMemRel_upd_sigPending (pend' := pend ||| SIGABRT_MASK)
      (frame := LinuxMemFrag.fragSigMask mask • frame)
      (linuxMemRel_perm (by ac_rfl) hfr))

/-- `tkill(1, SIGABRT)` when `SIGABRT` is unblocked and its disposition is `SIG_IGN`: returns `0`. -/
theorem linuxStep_tkill_ign {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {mask : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (htid : args.a0.truncate 32 = 1#32)
    (hsig : args.a1.truncate 32 = LINUX_SIGABRT)
    (hunblk : (mask &&& SIGABRT_MASK) = 0#64)
    (hign : (acts LINUX_SIGABRT).handler = SIG_IGN) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execTkill) args
      (LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragSigMask mask) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragSigMask mask) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsigInv hrel => ?_
  have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
  have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_right hrel)
  have heval : execTkill env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold execTkill
    rw [htid, hsig]
    simp only [show (1#32 : BitVec 32).sle 0#32 = false from by decide,
      bne_self_eq_false, show LINUX_SIGABRT.slt 0#32 = false from by decide,
      show ¬ (LINUX_SIGABRT.toNat > 64) from by decide, decide_false, Bool.or_false,
      show (LINUX_SIGABRT == 0#32) = false from by decide, beq_self_eq_true,
      hmask, hunblk, LinuxOsState.getSigAction, hacts, hign,
      show (SIG_IGN == SIG_DFL) = false from by decide, Bool.false_eq_true, ↓reduceIte]
  rw [heval]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsigInv,
    LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragSigMask mask,
    fun _ hfr => hfr, rfl, rfl⟩

/-- `tgkill(1, 1, SIGABRT)` when `SIGABRT` is unblocked and its disposition is `SIG_IGN`: returns `0`. -/
theorem linuxStep_tgkill_ign {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {mask : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (htgid : args.a0.truncate 32 = 1#32)
    (htid : args.a1.truncate 32 = 1#32)
    (hsig : args.a2.truncate 32 = LINUX_SIGABRT)
    (hunblk : (mask &&& SIGABRT_MASK) = 0#64)
    (hign : (acts LINUX_SIGABRT).handler = SIG_IGN) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execTgkill) args
      (LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragSigMask mask) onExit onOom
      (fun r f => r = 0#64 ∧
        f = LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragSigMask mask) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsigInv hrel => ?_
  have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
  have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_right hrel)
  have heval : execTgkill env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold execTgkill
    rw [htgid, htid, hsig]
    simp only [show (1#32 : BitVec 32).sle 0#32 = false from by decide,
      bne_self_eq_false, show LINUX_SIGABRT.slt 0#32 = false from by decide,
      show ¬ (LINUX_SIGABRT.toNat > 64) from by decide, decide_false, Bool.or_false,
      show (LINUX_SIGABRT == 0#32) = false from by decide, beq_self_eq_true,
      hmask, hunblk, LinuxOsState.getSigAction, hacts, hign,
      show (SIG_IGN == SIG_DFL) = false from by decide, Bool.false_eq_true, ↓reduceIte]
  rw [heval]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsigInv,
    LinuxMemFrag.fragSigActions acts • LinuxMemFrag.fragSigMask mask,
    fun _ hfr => hfr, rfl, rfl⟩

/-- `tkill(1, SIGABRT)` when `SIGABRT` is unblocked and its disposition is `SIG_DFL`: terminates
    immediately with `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`). -/
theorem linuxStep_tkill_deliver_sigabrt {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {mask : BitVec 64} {dqFs : Iris.DFrac}
    {outBs errBs : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (htid : args.a0.truncate 32 = 1#32)
    (hsig : args.a1.truncate 32 = LINUX_SIGABRT)
    (hunblk : (mask &&& SIGABRT_MASK) = 0#64)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execTkill) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigMask mask •
        (LinuxMemFrag.fragStdout outBs • (LinuxMemFrag.fragStderr errBs •
          LinuxMemFrag.fragFsEntries dqFs entries))))
      onExit onOom post := by
  refine ofDetSignaled6 (fun m os hrel => ?_) hexit fun m os _ _ hrel => ?_
  · have hr1 := linuxMemRel_mono_right hrel
    have hr2 := linuxMemRel_mono_right hr1
    have hr3 := linuxMemRel_mono_right hr2
    exact ⟨linuxMemRel_stdout_eq (linuxMemRel_mono_left hr2),
      linuxMemRel_stderr_eq (linuxMemRel_mono_left hr3),
      (linuxMemRel_fsEntries_eq (linuxMemRel_mono_right hr3)).2⟩
  · have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
    have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
    have heval : execTkill env.abi args m os = SyscallResult.halt m os (.Signaled 6#7) := by
      unfold execTkill
      rw [htid, hsig]
      simp only [show (1#32 : BitVec 32).sle 0#32 = false from by decide,
        bne_self_eq_false, show LINUX_SIGABRT.slt 0#32 = false from by decide,
        show ¬ (LINUX_SIGABRT.toNat > 64) from by decide, decide_false, Bool.or_false,
        show (LINUX_SIGABRT == 0#32) = false from by decide, beq_self_eq_true,
        hmask, hunblk, LinuxOsState.getSigAction, hacts, hdfl, Bool.false_eq_true, ↓reduceIte]
    rw [heval]
    exact ⟨keepsFrozen_refl m, rfl, rfl, rfl⟩

/-- `tgkill(1, 1, SIGABRT)` when `SIGABRT` is unblocked and its disposition is `SIG_DFL`: terminates
    immediately with `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`). -/
theorem linuxStep_tgkill_deliver_sigabrt {env : LinuxSyscallEnv} {args : SyscallArgs}
    {acts : BitVec 32 → SigAction} {mask : BitVec 64} {dqFs : Iris.DFrac}
    {outBs errBs : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (htgid : args.a0.truncate 32 = 1#32)
    (htid : args.a1.truncate 32 = 1#32)
    (hsig : args.a2.truncate 32 = LINUX_SIGABRT)
    (hunblk : (mask &&& SIGABRT_MASK) = 0#64)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execTgkill) args
      (LinuxMemFrag.fragSigActions acts • (LinuxMemFrag.fragSigMask mask •
        (LinuxMemFrag.fragStdout outBs • (LinuxMemFrag.fragStderr errBs •
          LinuxMemFrag.fragFsEntries dqFs entries))))
      onExit onOom post := by
  refine ofDetSignaled6 (fun m os hrel => ?_) hexit fun m os _ _ hrel => ?_
  · have hr1 := linuxMemRel_mono_right hrel
    have hr2 := linuxMemRel_mono_right hr1
    have hr3 := linuxMemRel_mono_right hr2
    exact ⟨linuxMemRel_stdout_eq (linuxMemRel_mono_left hr2),
      linuxMemRel_stderr_eq (linuxMemRel_mono_left hr3),
      (linuxMemRel_fsEntries_eq (linuxMemRel_mono_right hr3)).2⟩
  · have hacts := linuxMemRel_sigActions_eq (linuxMemRel_mono_left hrel)
    have hmask := linuxMemRel_sigMask_eq (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
    have heval : execTgkill env.abi args m os = SyscallResult.halt m os (.Signaled 6#7) := by
      unfold execTgkill
      rw [htgid, htid, hsig]
      simp only [show (1#32 : BitVec 32).sle 0#32 = false from by decide,
        bne_self_eq_false, show LINUX_SIGABRT.slt 0#32 = false from by decide,
        show ¬ (LINUX_SIGABRT.toNat > 64) from by decide, decide_false, Bool.or_false,
        show (LINUX_SIGABRT == 0#32) = false from by decide, beq_self_eq_true,
        hmask, hunblk, LinuxOsState.getSigAction, hacts, hdfl, Bool.false_eq_true, ↓reduceIte]
    rw [heval]
    exact ⟨keepsFrozen_refl m, rfl, rfl, rfl⟩

end AtomSep
