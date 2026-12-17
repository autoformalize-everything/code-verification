/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.ReadWritev
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallFsDefsCore
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelFileSyscallsCore
import ProofLib.Core.ModelInteractiveSyscallsCore

/-!
# Architecture-Neutral 2-Segment Vectored `readv` Soundness (`ProofLib.Core.ModelReadvCore`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Proves `LinuxSyscallStep` soundness for 2-segment `AsmCore.execReadv` (`SYS_READV`)
  across:
  1. open interactive `stdin` (`fd = 0`),
  2. dup'd interactive `.stdio` `stdin` (`fd ≥ 3`), and
  3. open readable `.localFile` descriptors (`fd ≥ 3`).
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

private theorem rel_perm {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState} {f1 f2 : LinuxMemFrag}
    (heq : f1 = f2) (h : LinuxMemRel cfg m os f1) : LinuxMemRel cfg m os f2 :=
  heq ▸ h

private theorem upd_uninit_write2 {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {b0 b1 : BitVec 64} {c0 c1 : List (BitVec 8)} {rest : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit b0 c0.length • (LinuxMemFrag.fragPtsToUninit b1 c1.length • rest))) :
    LinuxMemRel cfg ((m.writeBytes b0 c0).writeBytes b1 c1) os
      (LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 • rest)) := by
  have h1 := linuxMemRel_upd_uninit_writeBytes (newBs := c0) hrel
  have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := c1)
    (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • rest)
    (rel_perm (by ac_rfl) h1)
  exact rel_perm (by ac_rfl) h2

private theorem encodeIovecLens_eq_encodeIovecs (segs : List (BitVec 64 × Nat)) :
    encodeIovecLens segs = encodeIovecs (segs.map fun p => (p.1, List.replicate p.2 0#8)) := by
  induction segs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, n⟩
    simp [encodeIovecLens_cons, encodeIovecs_cons, ih]

/-- Reading an `iovec` descriptor array encoded via `encodeIovecLens` from a `LinuxMemRel`
    fragment succeeds with the exact `(base, BitVec.ofNat 64 len)` pairs. -/
theorem readIovecs_lens_of_linuxMemRel {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {vec : BitVec 64} {dq : Iris.DFrac} {segs : List (BitVec 64 × Nat)}
    (hmax : segs.length ≤ UIO_MAXIOV)
    (hlen_le : ∀ p ∈ segs, p.2 ≤ MAX_RW_COUNT)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo vec dq (encodeIovecLens segs))) :
    readIovecs m os vec segs.length = .ok (segs.map fun p => (p.1, BitVec.ofNat 64 p.2)) := by
  let segs' := segs.map fun p => (p.1, List.replicate p.2 0#8)
  have hrel' : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo vec dq (encodeIovecs segs')) := by
    rwa [← encodeIovecLens_eq_encodeIovecs]
  have h := readIovecs_of_linuxMemRel
    (segs := segs')
    (by simpa [segs'] using hmax)
    (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      simpa using hlen_le p hp)
    hrel'
  have hlen : segs'.length = segs.length := List.length_map _
  have hmap : segs'.map (fun p => (p.1, BitVec.ofNat 64 p.2.length)) =
      segs.map (fun p => (p.1, BitVec.ofNat 64 p.2)) := by
    simp [segs', List.map_map, Function.comp]
  rwa [hlen, hmap] at h

private theorem bv_ofNat64_toNat_of_le_maxRw {n : Nat} (h : n ≤ MAX_RW_COUNT) :
    (BitVec.ofNat 64 n).toNat = n := by
  have hm : MAX_RW_COUNT = 0x7ffff000 := rfl
  simp only [BitVec.toNat_ofNat]; omega

private theorem bv_ofNat64_slt_zero_false_of_le_maxRw {n : Nat} (h : n ≤ MAX_RW_COUNT) :
    (BitVec.ofNat 64 n).slt 0#64 = false := by
  have hm : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hto : (BitVec.ofNat 64 n).toNat = n := bv_ofNat64_toNat_of_le_maxRw h
  rw [BitVec.slt, decide_eq_false_iff_not]
  have hi : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hto]
    simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]
  rw [hi]; change ¬ ((n : Int) < 0); omega

private theorem interactiveReadStep_len_le (avail : List (BitVec 8)) (queue : List (List (BitVec 8))) (n : Nat) :
    (interactiveReadStep avail queue n).1.length ≤ n := by
  unfold interactiveReadStep
  by_cases h : (avail.isEmpty && decide (n > 0)) = true
  · simp only [h, ↓reduceIte]
    cases queue with
    | nil => simp
    | cons nc _ => simp [List.length_take]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_take]; omega

private theorem interactiveReadStdin_plen_drop {stdin avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {pos n : Nat}
    (hplen : pos ≤ stdin.length) (hdrop : stdin.drop pos = avail)
    (hne_eof : ¬ ((avail.isEmpty && decide (n > 0)) && queue.isEmpty) = true) :
    let r := interactiveReadStep avail queue n
    let stdin' := interactiveReadStdin stdin avail queue n
    pos + r.1.length ≤ stdin'.length ∧ stdin'.drop (pos + r.1.length) = r.2.1 := by
  dsimp only [interactiveReadStdin]
  by_cases he : (avail.isEmpty && decide (n > 0)) = true
  · simp only [he, ↓reduceIte]
    cases hq : queue with
    | nil =>
      exfalso; apply hne_eof
      simp [he, hq]
    | cons nc rest =>
      have havNil : avail = [] := List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp he).1
      have hposEq : pos = stdin.length := by
        have : stdin.length - pos = 0 := by rw [← List.length_drop, hdrop, havNil]; rfl
        omega
      have hch : (interactiveReadStep avail (nc :: rest) n).1 = nc.take n := by
        simp [interactiveReadStep, he]
      have hav' : (interactiveReadStep avail (nc :: rest) n).2.1 = nc.drop (nc.take n).length := by
        simp [interactiveReadStep, he]
      refine ⟨?_, ?_⟩
      · rw [List.length_append, hposEq, hch, List.length_take]; omega
      · rw [hposEq, hch, hav', List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
          List.nil_append, Nat.add_sub_cancel_left]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hch : (interactiveReadStep avail queue n).1 = avail.take n := by
      simp [interactiveReadStep, he]
    have hav' : (interactiveReadStep avail queue n).2.1 = avail.drop (avail.take n).length := by
      simp [interactiveReadStep, he]
    have hlenAv : avail.length = stdin.length - pos := by rw [← hdrop, List.length_drop]
    refine ⟨?_, ?_⟩
    · rw [hch, List.length_take]; omega
    · rw [← List.drop_drop, hdrop, hch, hav']

private theorem probe_execRead_stdio_ok {env : LinuxSyscallEnv} {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {fd : BitVec 64} {desc : FdEntry}
    {avail : List (BitVec 8)} {queue : List (List (BitVec 8))} {pos : Nat}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hsfd : os.fs.fds fd = some desc)
    (hkind : desc.kind = .stdio)
    (hread : desc.accMode.canRead = true)
    (hposEq : os.fs.stdinPos = pos)
    (hdrop : os.fs.stdin.drop pos = avail)
    (hq : os.fs.stdinQueue = queue) :
    (AsmCore.execRead env.abi { args with a1 := 0#64, a2 := 0#64 } m os).status = .Running ∧
    (AsmCore.execRead env.abi { args with a1 := 0#64, a2 := 0#64 } m os).ret = 0#64 := by
  have hcw0 : m.canWrite 0#64 0 = true := rfl
  have hstep := execRead_stdio_interactive_step (env := env)
    (args := { args with a1 := 0#64, a2 := 0#64 }) (bufLen := 0)
    hfd hfd_lt rfl (by simp only [BitVec.toNat_ofNat, Nat.add_zero]; exact Nat.not_lt_zero _)
    hsfd hkind hread hposEq hdrop hq
    (by simpa [interactiveReadStep] using hcw0)
  dsimp only [] at hstep
  rw [hstep]
  simp [interactiveReadStep, SyscallResult.retVal]

/-! ## 1. Interactive 2-Segment `readv` on Open `stdin` (`fd = 0`) -/

/-- Two-segment interactive `readv(0, iov, 2)` on open `stdin` (`fd = 0`,
    `iov = [(b0, l0), (b1, l1)]`, `l0 + l1 ≤ MAX_RW_COUNT`). Writes `c0` into `b0` and `c1` into
    `b1` (leaving unused uninit tails untouched), advances `fragStdinInteractive`, appends
    `(c0 ++ c1).map .stdinByte` to `fragChannelTrace`, and returns `c0.length + c1.length`. -/
theorem linuxStep_readv2_stdin_interactive {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {dqIov : Iris.DFrac} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hvlen : (args.a2.truncate 32).toNat = 2)
    (hvec_va : args.a1.toNat + 32 ≤ env.cfg.vaLimit)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hz0 : l0 = 0 → b0.toNat ≤ env.cfg.vaLimit)
    (hz1 : l1 = 0 → b1.toNat ≤ env.cfg.vaLimit) :
    let res := interactiveReadv2Step avail queue l0 l1
    let c0 := res.1
    let c1 := res.2.1
    let avail' := res.2.2.1
    let queue' := res.2.2.2
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execReadv) args
      (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
        (LinuxMemFrag.fragPtsToUninit b0 l0 •
          (LinuxMemFrag.fragPtsToUninit b1 l1 •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              LinuxMemFrag.fragChannelTrace evs))))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 (c0.length + c1.length) ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
          (LinuxMemFrag.fragPtsTo b0 (.own 1) c0 •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 •
                (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
                  (LinuxMemFrag.fragStdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes •
                    LinuxMemFrag.fragChannelTrace (evs ++ (c0 ++ c1).map .stdinByte))))))) := by
  intro res c0 c1 avail' queue'
  have hmaxRw : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hl0_le : l0 ≤ MAX_RW_COUNT := by omega
  have hl1_le : l1 ≤ MAX_RW_COUNT := by omega
  have hto0 : (BitVec.ofNat 64 l0).toNat = l0 := bv_ofNat64_toNat_of_le_maxRw hl0_le
  have hto1 : (BitVec.ofNat 64 l1).toNat = l1 := bv_ofNat64_toNat_of_le_maxRw hl1_le
  have hr0_len : (interactiveReadStep avail queue l0).1.length ≤ l0 := interactiveReadStep_len_le _ _ _
  have hc0_le : c0.length ≤ l0 := by
    dsimp only [c0, res, interactiveReadv2Step]
    split <;> exact hr0_len
  have hc1_le : c1.length ≤ l1 := by
    dsimp only [c1, res, interactiveReadv2Step]
    split
    · simp
    · exact interactiveReadStep_len_le _ _ _
  have hsplit0 : LinuxMemFrag.fragPtsToUninit b0 l0 =
      LinuxMemFrag.fragPtsToUninit b0 c0.length •
        LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) := by
    have h := linuxFragPtsToUninit_add (addr := b0) (n1 := c0.length) (n2 := l0 - c0.length) (by omega)
    rwa [Nat.add_sub_of_le hc0_le] at h
  have hsplit1 : LinuxMemFrag.fragPtsToUninit b1 l1 =
      LinuxMemFrag.fragPtsToUninit b1 c1.length •
        LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) := by
    have h := linuxFragPtsToUninit_add (addr := b1) (n1 := c1.length) (n2 := l1 - c1.length) (by omega)
    rwa [Nat.add_sub_of_le hc1_le] at h
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrelIov := linuxMemRel_mono_left hrel
  have hrelU0 := linuxMemRel_mono_left (linuxMemRel_mono_right hrel)
  have hrelU1 := linuxMemRel_mono_left (linuxMemRel_mono_right (linuxMemRel_mono_right hrel))
  have hrelIn := linuxMemRel_mono_left (linuxMemRel_mono_right (linuxMemRel_mono_right (linuxMemRel_mono_right hrel)))
  obtain ⟨_, _, _, hcl, hfd0_imp, _, hposEq, hplen, hdrop, hq⟩ := linuxMemRel_stdinInteractive_full hrelIn
  have hopen0 : os.fs.isStdioClosed 0#64 = false := by
    simp only [FsState.isStdioClosed, hcl]
    exact bv3_bit_zero_isStdioClosed_false (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have h0eq : (args.a0.truncate 32).zeroExtend 64 = 0#64 := by rw [hfd]; decide
  have hprobe := probe_execRead_stdio_ok (env := env) (args := args) (m := m) h0eq (by decide)
    hfd0 rfl rfl hposEq hdrop hq
  have hiov : readIovecs m os args.a1 2 = .ok [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] := by
    have h := readIovecs_lens_of_linuxMemRel (segs := [(b0, l0), (b1, l1)])
      (by have : UIO_MAXIOV = 1024 := rfl; simp; omega)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
      hrelIov
    simpa using h
  have hcw0_full := (linuxMemRel_ptsToUninit_canWrite hrelU0).2
  have hcw1_full := (linuxMemRel_ptsToUninit_canWrite hrelU1).2
  have hcw0 : m.canWrite b0 c0.length = true :=
    (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left (hsplit0 ▸ hrelU0))).2
  have hcw1 : m.canWrite b1 c1.length = true :=
    (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left (hsplit1 ▸ hrelU1))).2
  have hva0 : b0.toNat + l0 ≤ env.cfg.vaLimit := by
    by_cases hz : l0 = 0
    · have := hz0 hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) (by omega) hcw0_full
  have hva1 : b1.toNat + l1 ≤ env.cfg.vaLimit := by
    by_cases hz : l1 = 0
    · have := hz1 hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) (by omega) hcw1_full
  have hnot_vec_gt : ¬ args.a1.toNat + 16 * 2 > env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; omega
  have hnot_va0 : ¬ b0.toNat + l0 > env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; omega
  have hnot_va1 : ¬ b1.toNat + l1 > env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; omega
  have hnot_uio : ¬ (2 : Nat) > UIO_MAXIOV := by have : UIO_MAXIOV = 1024 := rfl; omega
  have hnot_max : ¬ l0 + l1 > MAX_RW_COUNT := by omega
  have hkind0_lf : ((stdioStdinFd off0).kind == .localFile) = false := rfl
  have hpr_slt : (0#64 : BitVec 64).slt 0#64 = false := by decide
  have hcommon : AsmCore.execReadv env.abi args m os =
      if l0 + l1 = 0 then SyscallResult.retVal m os 0#64
      else execIovLoop AsmCore.execRead env.abi args m os 0
        [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] := by
    unfold AsmCore.execReadv AsmCore.execRwvCommon
    dsimp only []
    rw [hprobe.1, hprobe.2]
    simp only [hpr_slt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hvlen, hnot_uio,
      hnot_vec_gt, hiov, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      hto0, hto1, hnot_max, List.any_cons, List.any_nil, Bool.or_false,
      decide_eq_false hnot_va0, decide_eq_false hnot_va1, h0eq, hfd0, hkind0_lf]
    rfl
  rw [hcommon]
  -- Case 0: l0 + l1 = 0
  by_cases htot0 : l0 + l1 = 0
  · simp only [htot0, ↓reduceIte]
    have hl0z : l0 = 0 := by omega
    have hl1z : l1 = 0 := by omega
    have hc0Nil : c0 = [] := by subst hl0z hl1z; simp [c0, res, interactiveReadv2Step, interactiveReadStep]
    have hc1Nil : c1 = [] := by subst hl0z hl1z; simp [c1, res, interactiveReadv2Step, interactiveReadStep]
    have hav'Eq : avail' = avail := by subst hl0z hl1z; simp [avail', res, interactiveReadv2Step, interactiveReadStep]
    have hq'Eq : queue' = queue := by subst hl0z hl1z; simp [queue', res, interactiveReadv2Step, interactiveReadStep]
    have hret0 : (SyscallResult.retVal m os 0#64).ret = BitVec.ofNat 64 (c0.length + c1.length) := by
      rw [hc0Nil, hc1Nil]; rfl
    refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, hret0, rfl⟩
    intro frame hfr
    rw [hsplit0, hsplit1] at hfr
    let rest := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
      (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
        (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            (LinuxMemFrag.fragChannelTrace evs • frame))))
    have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1) (rest := rest)
      (rel_perm (by dsimp only [rest]; ac_rfl) hfr)
    have hwb0 : m.writeBytes b0 [] = m := rfl
    have hwb1 : m.writeBytes b1 [] = m := rfl
    rw [hc0Nil, hc1Nil, hwb0, hwb1] at hw1
    rw [hc0Nil, hc1Nil, hav'Eq, hq'Eq]
    simp only [List.length_nil, Nat.add_zero, List.append_nil, List.map_nil]
    exact rel_perm (by dsimp only [rest]; rw [hc0Nil, hc1Nil]; simp only [List.length_nil]; ac_rfl) hw1
  · simp only [htot0, ↓reduceIte]
    -- Segment 0 execution
    let r0 := interactiveReadStep avail queue l0
    have hstep0 := execRead_stdio_interactive_step (env := env)
      (args := { args with a1 := b0, a2 := BitVec.ofNat 64 l0 }) (bufLen := l0)
      h0eq (by decide) hto0 hnot_va0 hfd0 rfl rfl hposEq hdrop hq
      (by
        have hc0eq : r0.1 = c0 := by dsimp only [c0, res, interactiveReadv2Step, r0]; split <;> rfl
        rwa [Nat.min_eq_left hl0_le, hc0eq])
    dsimp only [] at hstep0
    rw [Nat.min_eq_left hl0_le] at hstep0
    have hc0_eq_r0 : c0 = r0.1 := by dsimp only [c0, res, interactiveReadv2Step, r0]; split <;> rfl
    -- Subcase A: segment 0 hits EOF (avail = [], l0 > 0, queue = [])
    by_cases heof0 : ((avail.isEmpty && decide (l0 > 0)) && queue.isEmpty) = true
    · have h1 := (Bool.and_eq_true _ _).mp heof0
      have hqNil : queue = [] := List.isEmpty_iff.mp h1.2
      have hhe := (Bool.and_eq_true _ _).mp h1.1
      have havNil : avail = [] := List.isEmpty_iff.mp hhe.1
      have hl0pos : 0 < l0 := of_decide_eq_true hhe.2
      have hc0Nil : c0 = [] := by rw [hc0_eq_r0]; simp [r0, interactiveReadStep, h1.1, hqNil]
      have hshort : c0.length < l0 := by rw [hc0Nil]; simpa using hl0pos
      have hc1Nil : c1 = [] := by
        dsimp only [c1, res, interactiveReadv2Step]
        rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]
      have hav'Eq : avail' = [] := by
        dsimp only [avail', res, interactiveReadv2Step]
        rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]
        simp [interactiveReadStep, h1.1, hqNil]
      have hq'Eq : queue' = [] := by
        dsimp only [queue', res, interactiveReadv2Step]
        rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]
        simp [interactiveReadStep, h1.1, hqNil]
      have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
            [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
          SyscallResult.retVal m os 0#64 := by
        unfold execIovLoop; dsimp only []
        rw [hstep0, heof0]
        simp only [↓reduceIte, SyscallResult.retVal, hpr_slt, Bool.false_eq_true, hto0,
          BitVec.toNat_ofNat, Nat.zero_mod, hl0pos, Nat.zero_add]
      rw [hloop]
      have hret0 : (SyscallResult.retVal m os 0#64).ret = BitVec.ofNat 64 (c0.length + c1.length) := by
        rw [hc0Nil, hc1Nil]; rfl
      refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, hret0, rfl⟩
      intro frame hfr
      rw [hsplit0, hsplit1] at hfr
      let rest := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
        (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
          (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragChannelTrace evs • frame))))
      have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1) (rest := rest)
        (rel_perm (by dsimp only [rest]; ac_rfl) hfr)
      have hwb0 : m.writeBytes b0 [] = m := rfl
      have hwb1 : m.writeBytes b1 [] = m := rfl
      rw [hc0Nil, hc1Nil, hwb0, hwb1] at hw1
      rw [hc0Nil, hc1Nil, hav'Eq, hq'Eq]
      simp only [List.length_nil, Nat.add_zero, List.append_nil, List.map_nil]
      exact rel_perm (by dsimp only [rest]; rw [hc0Nil, hc1Nil, havNil, hqNil]; simp only [List.length_nil]; ac_rfl) hw1
    · -- Segment 0 did not hit EOF: produces (m1, os1)
      let stdin1 := interactiveReadStdin os.fs.stdin avail queue l0
      let m1 := m.writeBytes b0 c0
      let fs1 := { os.fs with stdin := stdin1, stdinQueue := r0.2.2, stdinPos := pos + c0.length }.setFd 0#64
        (some { stdioStdinFd off0 with offset := pos + c0.length })
      let os1 := (os.setFs fs1).appendTrace (TraceEvent.ofStdinBytes c0)
      have hstep0' : AsmCore.execRead env.abi { args with a1 := b0, a2 := BitVec.ofNat 64 l0 } m os =
          SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length) := by
        rw [hstep0]; simp only [heof0, Bool.false_eq_true, ↓reduceIte]
        simp [m1, os1, fs1, stdin1, r0, hc0_eq_r0]
      have hpd0 := interactiveReadStdin_plen_drop hplen hdrop heof0
      have hplen1 : pos + c0.length ≤ stdin1.length := by simpa [stdin1, r0, hc0_eq_r0] using hpd0.1
      have hdrop1 : stdin1.drop (pos + c0.length) = r0.2.1 := by simpa [stdin1, r0, hc0_eq_r0] using hpd0.2
      have hslt0 : (BitVec.ofNat 64 c0.length).slt 0#64 = false :=
        bv_ofNat64_slt_zero_false_of_le_maxRw (by omega)
      have hto_c0 : (BitVec.ofNat 64 c0.length).toNat = c0.length :=
        bv_ofNat64_toNat_of_le_maxRw (by omega)
      -- Subcase B: segment 0 was short (c0.length < l0)
      by_cases hshort : c0.length < l0
      · have hc1Nil : c1 = [] := by
          dsimp only [c1, res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]
        have hav'Eq : avail' = r0.2.1 := by
          dsimp only [avail', res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hq'Eq : queue' = r0.2.2 := by
          dsimp only [queue', res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
              [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
            SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length) := by
          unfold execIovLoop; dsimp only []
          rw [hstep0']
          simp only [SyscallResult.retVal, hslt0, Bool.false_eq_true, ↓reduceIte, hto_c0, hto0, hshort, Nat.zero_add]
        rw [hloop]
        have hretEq : (SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length)).ret =
            BitVec.ofNat 64 (c0.length + c1.length) := by
          rw [hc1Nil]; simp only [List.length_nil, Nat.add_zero]; rfl
        refine ⟨LinuxMem.writeBytes_keepsFrozen hcw0, rfl, rfl, rfl,
          LinuxMem.writeBytes_userVaMapped hva b0 c0, hsig, _, ?_, hretEq, rfl⟩
        intro frame hfr
        dsimp only [SyscallResult.retVal]
        rw [hsplit0, hsplit1] at hfr
        let rest0 := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
          (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
            (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) • frame))
        have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
          (rest := LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            (LinuxMemFrag.fragChannelTrace evs • rest0))
          (rel_perm (by dsimp only [rest0]; ac_rfl) hfr)
        have hwb1 : m1.writeBytes b1 [] = m1 := rfl
        rw [hc1Nil, hwb1] at hw1
        have hup0 := linuxMemRel_upd_stdinInteractive_read (pos' := pos + c0.length)
          (avail' := r0.2.1) (chunk := c0) (stdin' := stdin1) (queue' := r0.2.2)
          (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) [] • rest0))
          hopen0 hplen1 hdrop1 (rel_perm (by ac_rfl) hw1)
          (by rw [FsState.allStdin, hq]; exact interactiveReadStdin_allStdin_eq)
        rw [hc1Nil, hav'Eq, hq'Eq]
        simp only [List.length_nil, Nat.add_zero, List.append_nil]
        exact rel_perm (by dsimp only [rest0]; rw [hc1Nil]; simp only [List.length_nil]; ac_rfl) hup0
      · -- Subcase C: segment 0 filled completely (c0.length = l0), run segment 1 on (m1, os1)
        have hc1_eq : c1 = (interactiveReadStep r0.2.1 r0.2.2 l1).1 := by
          dsimp only [c1, res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hav'_eq : avail' = (interactiveReadStep r0.2.1 r0.2.2 l1).2.1 := by
          dsimp only [avail', res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hq'_eq : queue' = (interactiveReadStep r0.2.1 r0.2.2 l1).2.2 := by
          dsimp only [queue', res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hcw1_m1 : m1.canWrite b1 c1.length = true := by
          let rest_c := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
                (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                  LinuxMemFrag.fragChannelTrace evs)))
          rw [hsplit0, hsplit1] at hrel
          have hw0 := linuxMemRel_upd_uninit_writeBytes (addr := b0) (newBs := c0)
            (frame := LinuxMemFrag.fragPtsToUninit b1 c1.length • rest_c)
            (rel_perm (by dsimp only [rest_c]; ac_rfl) hrel)
          exact (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left (linuxMemRel_mono_right hw0))).2
        have hfd0_os1 : os1.fs.fds 0#64 = some (stdioStdinFd (pos + c0.length)) := by
          simp [os1, fs1, LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, stdioStdinFd]
        have hstep1 := execRead_stdio_interactive_step (env := env)
          (args := { args with a1 := b1, a2 := BitVec.ofNat 64 l1 }) (m := m1) (os := os1)
          (fd := 0#64) (desc := stdioStdinFd (pos + c0.length))
          (avail := r0.2.1) (queue := r0.2.2) (pos := pos + c0.length) (bufLen := l1)
          h0eq (by decide) hto1 hnot_va1 hfd0_os1 rfl rfl
          rfl hdrop1 rfl
          (by rwa [Nat.min_eq_left hl1_le, ← hc1_eq])
        dsimp only [] at hstep1
        rw [Nat.min_eq_left hl1_le] at hstep1
        -- Sub-subcase C1: segment 1 hits EOF
        by_cases heof1 : ((r0.2.1.isEmpty && decide (l1 > 0)) && r0.2.2.isEmpty) = true
        · have h1 := (Bool.and_eq_true _ _).mp heof1
          have hq1Nil : r0.2.2 = [] := List.isEmpty_iff.mp h1.2
          have hhe1 := (Bool.and_eq_true _ _).mp h1.1
          have hav1Nil : r0.2.1 = [] := List.isEmpty_iff.mp hhe1.1
          have hl1pos : 0 < l1 := of_decide_eq_true hhe1.2
          have hc1Nil : c1 = [] := by rw [hc1_eq]; simp [interactiveReadStep, h1.1, hq1Nil]
          have hav'Eq : avail' = r0.2.1 := by rw [hav'_eq, hav1Nil]; simp [interactiveReadStep, hq1Nil]
          have hq'Eq : queue' = r0.2.2 := by rw [hq'_eq, hq1Nil]; simp [interactiveReadStep, h1.1]
          have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
                [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
              SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length) := by
            unfold execIovLoop; dsimp only []
            rw [hstep0']
            simp only [SyscallResult.retVal, hslt0, Bool.false_eq_true, ↓reduceIte, hto_c0, hto0, hshort, Nat.zero_add]
            unfold execIovLoop; dsimp only []
            rw [hstep1, heof1]
            simp only [↓reduceIte, SyscallResult.retVal, hpr_slt, Bool.false_eq_true, hto1,
              BitVec.toNat_ofNat, Nat.zero_mod, hl1pos, Nat.add_zero]
          rw [hloop]
          have hretEq : (SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length)).ret =
              BitVec.ofNat 64 (c0.length + c1.length) := by
            rw [hc1Nil]; simp only [List.length_nil, Nat.add_zero]; rfl
          refine ⟨LinuxMem.writeBytes_keepsFrozen hcw0, rfl, rfl, rfl,
            LinuxMem.writeBytes_userVaMapped hva b0 c0, hsig, _, ?_, hretEq, rfl⟩
          intro frame hfr
          dsimp only [SyscallResult.retVal]
          rw [hsplit0, hsplit1] at hfr
          let rest0 := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) • frame))
          have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
            (rest := LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragChannelTrace evs • rest0))
            (rel_perm (by dsimp only [rest0]; ac_rfl) hfr)
          have hwb1 : m1.writeBytes b1 [] = m1 := rfl
          rw [hc1Nil, hwb1] at hw1
          have hup0 := linuxMemRel_upd_stdinInteractive_read (pos' := pos + c0.length)
            (avail' := r0.2.1) (chunk := c0) (stdin' := stdin1) (queue' := r0.2.2)
            (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) [] • rest0))
            hopen0 hplen1 hdrop1 (rel_perm (by ac_rfl) hw1)
            (by rw [FsState.allStdin, hq]; exact interactiveReadStdin_allStdin_eq)
          rw [hc1Nil, hav'Eq, hq'Eq]
          simp only [List.length_nil, Nat.add_zero, List.append_nil]
          exact rel_perm (by dsimp only [rest0]; rw [hc1Nil]; simp only [List.length_nil]; ac_rfl) hup0
        · -- Sub-subcase C2: segment 1 also writes c1
          let stdin2 := interactiveReadStdin stdin1 r0.2.1 r0.2.2 l1
          let m2 := m1.writeBytes b1 c1
          let fs2 := { os1.fs with stdin := stdin2, stdinQueue := queue', stdinPos := pos + c0.length + c1.length }.setFd 0#64
            (some { stdioStdinFd (pos + c0.length) with offset := pos + c0.length + c1.length })
          let os2 := (os1.setFs fs2).appendTrace (TraceEvent.ofStdinBytes c1)
          have hstep1' : AsmCore.execRead env.abi { args with a1 := b1, a2 := BitVec.ofNat 64 l1 } m1 os1 =
              SyscallResult.retVal m2 os2 (BitVec.ofNat 64 c1.length) := by
            rw [hstep1]; simp only [heof1, Bool.false_eq_true, ↓reduceIte]
            rw [← hc1_eq, ← hq'_eq]; rfl
          have hslt1 : (BitVec.ofNat 64 c1.length).slt 0#64 = false :=
            bv_ofNat64_slt_zero_false_of_le_maxRw (by omega)
          have hto_c1 : (BitVec.ofNat 64 c1.length).toNat = c1.length :=
            bv_ofNat64_toNat_of_le_maxRw (by omega)
          have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
                [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
              SyscallResult.retVal m2 os2 (BitVec.ofNat 64 (c0.length + c1.length)) := by
            unfold execIovLoop; dsimp only []
            rw [hstep0']
            simp only [SyscallResult.retVal, hslt0, Bool.false_eq_true, ↓reduceIte, hto_c0, hto0, hshort, Nat.zero_add]
            unfold execIovLoop; dsimp only []
            rw [hstep1']
            by_cases hlt1 : c1.length < l1
            · simp only [SyscallResult.retVal, hslt1, Bool.false_eq_true, ↓reduceIte, hto_c1, hto1, hlt1]
            · simp only [SyscallResult.retVal, hslt1, Bool.false_eq_true, ↓reduceIte, hto_c1, hto1, hlt1, execIovLoop]
          rw [hloop]
          have hkf : KeepsFrozen m m2 :=
            keepsFrozen_trans (LinuxMem.writeBytes_keepsFrozen hcw0) (LinuxMem.writeBytes_keepsFrozen hcw1_m1)
          have hva2 : UserVaMappedCore env.cfg.vaLimit m2 :=
            LinuxMem.writeBytes_userVaMapped (LinuxMem.writeBytes_userVaMapped hva b0 c0) b1 c1
          have hpd1 := interactiveReadStdin_plen_drop hplen1 hdrop1 heof1
          have hplen2 : pos + c0.length + c1.length ≤ stdin2.length := by simpa [stdin2, ← hc1_eq] using hpd1.1
          have hdrop2 : stdin2.drop (pos + c0.length + c1.length) = avail' := by
            simpa [stdin2, ← hc1_eq, ← hav'_eq] using hpd1.2
          refine ⟨hkf, rfl, rfl, rfl, hva2, hsig, _, ?_, rfl, rfl⟩
          intro frame hfr
          dsimp only [SyscallResult.retVal]
          rw [hsplit0, hsplit1] at hfr
          let rest0 := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) • frame))
          have hw2 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
            (rest := LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragChannelTrace evs • rest0))
            (rel_perm (by dsimp only [rest0]; ac_rfl) hfr)
          have hup0 := linuxMemRel_upd_stdinInteractive_read (pos' := pos + c0.length)
            (avail' := r0.2.1) (chunk := c0) (stdin' := stdin1) (queue' := r0.2.2)
            (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 • rest0))
            hopen0 hplen1 hdrop1 (rel_perm (by ac_rfl) hw2)
            (by rw [FsState.allStdin, hq]; exact interactiveReadStdin_allStdin_eq)
          have hopen0_os1 : os1.fs.isStdioClosed 0#64 = false := hopen0
          have hup1 := linuxMemRel_upd_stdinInteractive_read (pos' := pos + c0.length + c1.length)
            (avail' := avail') (chunk := c1) (stdin' := stdin2) (queue' := queue')
            (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 • rest0))
            hopen0_os1 hplen2 hdrop2 hup0
            (by rw [hq'_eq]; exact interactiveReadStdin_allStdin_eq)
          have htr : evs ++ c0.map .stdinByte ++ c1.map .stdinByte = evs ++ (c0 ++ c1).map .stdinByte := by
            simp [List.map_append, List.append_assoc]
          rw [htr] at hup1
          exact rel_perm (by dsimp only [rest0]; ac_rfl) hup1

/-! ## 2. Interactive 2-Segment `readv` on Dup'd `.stdio` `stdin` (`fd ≥ 3`) -/

/-- Two-segment interactive `readv(fd, iov, 2)` on a dup'd `.stdio` `stdin` descriptor `fd ≥ 3`
    (`desc.kind = .stdio`, `desc.accMode.canRead = true`,
    `iov = [(b0, l0), (b1, l1)]`, `l0 + l1 ≤ MAX_RW_COUNT`). -/
theorem linuxStep_readv2_stdio_dup_interactive {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {desc : FdEntry}
    {dqIov : Iris.DFrac} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hread : desc.accMode.canRead = true)
    (hvlen : (args.a2.truncate 32).toNat = 2)
    (hvec_va : args.a1.toNat + 32 ≤ env.cfg.vaLimit)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hz0 : l0 = 0 → b0.toNat ≤ env.cfg.vaLimit)
    (hz1 : l1 = 0 → b1.toNat ≤ env.cfg.vaLimit) :
    let res := interactiveReadv2Step avail queue l0 l1
    let c0 := res.1
    let c1 := res.2.1
    let avail' := res.2.2.1
    let queue' := res.2.2.2
    let newOff := if decide (l0 + l1 = 0) || ((avail.isEmpty && decide (l0 > 0)) && queue.isEmpty)
                  then desc.offset else pos + c0.length + c1.length
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execReadv) args
      (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
        (LinuxMemFrag.fragPtsToUninit b0 l0 •
          (LinuxMemFrag.fragPtsToUninit b1 l1 •
            (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
              (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                LinuxMemFrag.fragChannelTrace evs)))))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 (c0.length + c1.length) ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
          (LinuxMemFrag.fragPtsTo b0 (.own 1) c0 •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 •
                (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
                  (LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newOff } •
                    (LinuxMemFrag.fragStdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes •
                      LinuxMemFrag.fragChannelTrace (evs ++ (c0 ++ c1).map .stdinByte)))))))) := by
  intro res c0 c1 avail' queue' newOff
  have hmaxRw : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hl0_le : l0 ≤ MAX_RW_COUNT := by omega
  have hl1_le : l1 ≤ MAX_RW_COUNT := by omega
  have hto0 : (BitVec.ofNat 64 l0).toNat = l0 := bv_ofNat64_toNat_of_le_maxRw hl0_le
  have hto1 : (BitVec.ofNat 64 l1).toNat = l1 := bv_ofNat64_toNat_of_le_maxRw hl1_le
  have hr0_len : (interactiveReadStep avail queue l0).1.length ≤ l0 := interactiveReadStep_len_le _ _ _
  have hc0_le : c0.length ≤ l0 := by dsimp only [c0, res, interactiveReadv2Step]; split <;> exact hr0_len
  have hc1_le : c1.length ≤ l1 := by
    dsimp only [c1, res, interactiveReadv2Step]; split
    · simp
    · exact interactiveReadStep_len_le _ _ _
  have hsplit0 : LinuxMemFrag.fragPtsToUninit b0 l0 =
      LinuxMemFrag.fragPtsToUninit b0 c0.length •
        LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) := by
    have h := linuxFragPtsToUninit_add (addr := b0) (n1 := c0.length) (n2 := l0 - c0.length) (by omega)
    rwa [Nat.add_sub_of_le hc0_le] at h
  have hsplit1 : LinuxMemFrag.fragPtsToUninit b1 l1 =
      LinuxMemFrag.fragPtsToUninit b1 c1.length •
        LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) := by
    have h := linuxFragPtsToUninit_add (addr := b1) (n1 := c1.length) (n2 := l1 - c1.length) (by omega)
    rwa [Nat.add_sub_of_le hc1_le] at h
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrelIov := linuxMemRel_mono_left hrel
  have hrelU0 := linuxMemRel_mono_left (linuxMemRel_mono_right hrel)
  have hrelU1 := linuxMemRel_mono_left (linuxMemRel_mono_right (linuxMemRel_mono_right hrel))
  have hrelFd := linuxMemRel_mono_left (linuxMemRel_mono_right (linuxMemRel_mono_right (linuxMemRel_mono_right hrel)))
  have hrelIn := linuxMemRel_mono_left (linuxMemRel_mono_right (linuxMemRel_mono_right (linuxMemRel_mono_right (linuxMemRel_mono_right hrel))))
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq hrelFd
  obtain ⟨_, _, _, _, _, _, hposEq, hplen, hdrop, hq⟩ := linuxMemRel_stdinInteractive_full hrelIn
  have hprobe := probe_execRead_stdio_ok (env := env) (args := args) (m := m) hfd hfd_lt
    hsfd hkind hread hposEq hdrop hq
  have hiov : readIovecs m os args.a1 2 = .ok [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] := by
    have h := readIovecs_lens_of_linuxMemRel (segs := [(b0, l0), (b1, l1)])
      (by have : UIO_MAXIOV = 1024 := rfl; simp; omega)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
      hrelIov
    simpa using h
  have hcw0_full := (linuxMemRel_ptsToUninit_canWrite hrelU0).2
  have hcw1_full := (linuxMemRel_ptsToUninit_canWrite hrelU1).2
  have hcw0 : m.canWrite b0 c0.length = true :=
    (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left (hsplit0 ▸ hrelU0))).2
  have hva0 : b0.toNat + l0 ≤ env.cfg.vaLimit := by
    by_cases hz : l0 = 0
    · have := hz0 hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) (by omega) hcw0_full
  have hva1 : b1.toNat + l1 ≤ env.cfg.vaLimit := by
    by_cases hz : l1 = 0
    · have := hz1 hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) (by omega) hcw1_full
  have hnot_vec_gt : ¬ args.a1.toNat + 16 * 2 > env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; omega
  have hnot_va0 : ¬ b0.toNat + l0 > env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; omega
  have hnot_va1 : ¬ b1.toNat + l1 > env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; omega
  have hnot_uio : ¬ (2 : Nat) > UIO_MAXIOV := by have : UIO_MAXIOV = 1024 := rfl; omega
  have hnot_max : ¬ l0 + l1 > MAX_RW_COUNT := by omega
  have hkind_lf : (desc.kind == .localFile) = false := by rw [hkind]; rfl
  have hkind_dir : (desc.kind == .localDir) = false := by rw [hkind]; rfl
  have hpr_slt : (0#64 : BitVec 64).slt 0#64 = false := by decide
  have hcommon : AsmCore.execReadv env.abi args m os =
      if l0 + l1 = 0 then SyscallResult.retVal m os 0#64
      else execIovLoop AsmCore.execRead env.abi args m os 0
        [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] := by
    unfold AsmCore.execReadv AsmCore.execRwvCommon
    dsimp only []
    rw [hprobe.1, hprobe.2]
    simp only [hpr_slt, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hvlen, hnot_uio,
      hnot_vec_gt, hiov, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      hto0, hto1, hnot_max, List.any_cons, List.any_nil, Bool.or_false,
      decide_eq_false hnot_va0, decide_eq_false hnot_va1, hfd, hsfd, hkind_lf, hkind_dir]
    rfl
  rw [hcommon]
  by_cases htot0 : l0 + l1 = 0
  · simp only [htot0, ↓reduceIte]
    have hl0z : l0 = 0 := by omega
    have hl1z : l1 = 0 := by omega
    have hc0Nil : c0 = [] := by subst hl0z hl1z; simp [c0, res, interactiveReadv2Step, interactiveReadStep]
    have hc1Nil : c1 = [] := by subst hl0z hl1z; simp [c1, res, interactiveReadv2Step, interactiveReadStep]
    have hav'Eq : avail' = avail := by subst hl0z hl1z; simp [avail', res, interactiveReadv2Step, interactiveReadStep]
    have hq'Eq : queue' = queue := by subst hl0z hl1z; simp [queue', res, interactiveReadv2Step, interactiveReadStep]
    have hnoEq : newOff = desc.offset := by simp [newOff, htot0]
    have hret0 : (SyscallResult.retVal m os 0#64).ret = BitVec.ofNat 64 (c0.length + c1.length) := by
      rw [hc0Nil, hc1Nil]; rfl
    refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, hret0, rfl⟩
    intro frame hfr
    rw [hsplit0, hsplit1] at hfr
    let rest := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
      (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
        (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
          (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragChannelTrace evs • frame)))))
    have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1) (rest := rest)
      (rel_perm (by dsimp only [rest]; ac_rfl) hfr)
    have hwb0 : m.writeBytes b0 [] = m := rfl
    have hwb1 : m.writeBytes b1 [] = m := rfl
    rw [hc0Nil, hc1Nil, hwb0, hwb1] at hw1
    rw [hnoEq, hc0Nil, hc1Nil, hav'Eq, hq'Eq]
    have hdescEq : ({ desc with offset := desc.offset } : FdEntry) = desc := rfl
    rw [hdescEq]
    simp only [List.length_nil, Nat.add_zero, List.append_nil, List.map_nil]
    exact rel_perm (by dsimp only [rest]; rw [hc0Nil, hc1Nil]; simp only [List.length_nil]; ac_rfl) hw1
  · simp only [htot0, ↓reduceIte]
    let r0 := interactiveReadStep avail queue l0
    have hc0_eq_r0 : c0 = r0.1 := by dsimp only [c0, res, interactiveReadv2Step, r0]; split <;> rfl
    have hstep0 := execRead_stdio_interactive_step (env := env)
      (args := { args with a1 := b0, a2 := BitVec.ofNat 64 l0 }) (bufLen := l0)
      hfd hfd_lt hto0 hnot_va0 hsfd hkind hread hposEq hdrop hq
      (by rwa [Nat.min_eq_left hl0_le, ← hc0_eq_r0])
    dsimp only [] at hstep0
    rw [Nat.min_eq_left hl0_le] at hstep0
    by_cases heof0 : ((avail.isEmpty && decide (l0 > 0)) && queue.isEmpty) = true
    · have h1 := (Bool.and_eq_true _ _).mp heof0
      have hqNil : queue = [] := List.isEmpty_iff.mp h1.2
      have hhe := (Bool.and_eq_true _ _).mp h1.1
      have havNil : avail = [] := List.isEmpty_iff.mp hhe.1
      have hl0pos : 0 < l0 := of_decide_eq_true hhe.2
      have hc0Nil : c0 = [] := by rw [hc0_eq_r0]; simp [r0, interactiveReadStep, h1.1, hqNil]
      have hshort : c0.length < l0 := by rw [hc0Nil]; simpa using hl0pos
      have hc1Nil : c1 = [] := by
        dsimp only [c1, res, interactiveReadv2Step]
        rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]
      have hav'Eq : avail' = [] := by
        dsimp only [avail', res, interactiveReadv2Step]
        rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]
        simp [interactiveReadStep, h1.1, hqNil]
      have hq'Eq : queue' = [] := by
        dsimp only [queue', res, interactiveReadv2Step]
        rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]
        simp [interactiveReadStep, h1.1, hqNil]
      have hnoEq : newOff = desc.offset := by simp [newOff, heof0]
      have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
            [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
          SyscallResult.retVal m os 0#64 := by
        unfold execIovLoop; dsimp only []
        rw [hstep0, heof0]
        simp only [↓reduceIte, SyscallResult.retVal, hpr_slt, Bool.false_eq_true, hto0,
          BitVec.toNat_ofNat, Nat.zero_mod, hl0pos, Nat.zero_add]
      rw [hloop]
      have hret0 : (SyscallResult.retVal m os 0#64).ret = BitVec.ofNat 64 (c0.length + c1.length) := by
        rw [hc0Nil, hc1Nil]; rfl
      refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, hret0, rfl⟩
      intro frame hfr
      rw [hsplit0, hsplit1] at hfr
      let rest := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
        (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
          (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
            (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
              (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                (LinuxMemFrag.fragChannelTrace evs • frame)))))
      have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1) (rest := rest)
        (rel_perm (by dsimp only [rest]; ac_rfl) hfr)
      have hwb0 : m.writeBytes b0 [] = m := rfl
      have hwb1 : m.writeBytes b1 [] = m := rfl
      rw [hc0Nil, hc1Nil, hwb0, hwb1] at hw1
      rw [hnoEq, hc0Nil, hc1Nil, hav'Eq, hq'Eq]
      have hdescEq : ({ desc with offset := desc.offset } : FdEntry) = desc := rfl
      rw [hdescEq]
      simp only [List.length_nil, Nat.add_zero, List.append_nil, List.map_nil]
      exact rel_perm (by dsimp only [rest]; rw [hc0Nil, hc1Nil, havNil, hqNil]; simp only [List.length_nil]; ac_rfl) hw1
    · have hnoEq : newOff = pos + c0.length + c1.length := by
        have hf : (decide (l0 + l1 = 0) || ((avail.isEmpty && decide (l0 > 0)) && queue.isEmpty)) = false := by
          cases h : ((avail.isEmpty && decide (l0 > 0)) && queue.isEmpty)
          · rw [decide_eq_false htot0]
          · exact False.elim (heof0 h)
        dsimp only [newOff]; rw [hf]; rfl
      rw [hnoEq]
      let stdin1 := interactiveReadStdin os.fs.stdin avail queue l0
      let m1 := m.writeBytes b0 c0
      let desc1 : FdEntry := { desc with offset := pos + c0.length }
      let fs1 := { os.fs with stdin := stdin1, stdinQueue := r0.2.2, stdinPos := pos + c0.length }.setFd fd (some desc1)
      let os1 := (os.setFs fs1).appendTrace (TraceEvent.ofStdinBytes c0)
      have hstep0' : AsmCore.execRead env.abi { args with a1 := b0, a2 := BitVec.ofNat 64 l0 } m os =
          SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length) := by
        rw [hstep0]; simp only [heof0, Bool.false_eq_true, ↓reduceIte]
        simp [m1, os1, fs1, desc1, stdin1, r0, hc0_eq_r0]
      have hpd0 := interactiveReadStdin_plen_drop hplen hdrop heof0
      have hplen1 : pos + c0.length ≤ stdin1.length := by simpa [stdin1, r0, hc0_eq_r0] using hpd0.1
      have hdrop1 : stdin1.drop (pos + c0.length) = r0.2.1 := by simpa [stdin1, r0, hc0_eq_r0] using hpd0.2
      have hslt0 : (BitVec.ofNat 64 c0.length).slt 0#64 = false :=
        bv_ofNat64_slt_zero_false_of_le_maxRw (by omega)
      have hto_c0 : (BitVec.ofNat 64 c0.length).toNat = c0.length :=
        bv_ofNat64_toNat_of_le_maxRw (by omega)
      by_cases hshort : c0.length < l0
      · have hc1Nil : c1 = [] := by
          dsimp only [c1, res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]
        have hav'Eq : avail' = r0.2.1 := by
          dsimp only [avail', res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hq'Eq : queue' = r0.2.2 := by
          dsimp only [queue', res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
              [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
            SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length) := by
          unfold execIovLoop; dsimp only []
          rw [hstep0']
          simp only [SyscallResult.retVal, hslt0, Bool.false_eq_true, ↓reduceIte, hto_c0, hto0, hshort, Nat.zero_add]
        rw [hloop]
        have hretEq : (SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length)).ret =
            BitVec.ofNat 64 (c0.length + c1.length) := by
          rw [hc1Nil]; simp only [List.length_nil, Nat.add_zero]; rfl
        refine ⟨LinuxMem.writeBytes_keepsFrozen hcw0, rfl, rfl, rfl,
          LinuxMem.writeBytes_userVaMapped hva b0 c0, hsig, _, ?_, hretEq, rfl⟩
        intro frame hfr
        dsimp only [SyscallResult.retVal]
        rw [hsplit0, hsplit1] at hfr
        let rest0 := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
          (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
            (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) • frame))
        have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
          (rest := LinuxMemFrag.fragFdOwn fd (.own 1) desc •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragChannelTrace evs • rest0)))
          (rel_perm (by dsimp only [rest0]; ac_rfl) hfr)
        have hwb1 : m1.writeBytes b1 [] = m1 := rfl
        rw [hc1Nil, hwb1] at hw1
        have hup0 := linuxMemRel_upd_stdinInteractive_dup_read (chunk := c0) (queue' := r0.2.2)
          (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) [] • rest0))
          (Nat.le_add_right pos c0.length) hplen1 hdrop1 (rel_perm (by ac_rfl) hw1)
          (by rw [FsState.allStdin, hq]; exact interactiveReadStdin_allStdin_eq)
        rw [hc1Nil, hav'Eq, hq'Eq]
        simp only [List.length_nil, Nat.add_zero, List.append_nil]
        exact rel_perm (by dsimp only [rest0]; rw [hc1Nil]; simp only [List.length_nil]; ac_rfl) hup0
      · have hc1_eq : c1 = (interactiveReadStep r0.2.1 r0.2.2 l1).1 := by
          dsimp only [c1, res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hav'_eq : avail' = (interactiveReadStep r0.2.1 r0.2.2 l1).2.1 := by
          dsimp only [avail', res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hq'_eq : queue' = (interactiveReadStep r0.2.1 r0.2.2 l1).2.2 := by
          dsimp only [queue', res, interactiveReadv2Step]
          rw [show (interactiveReadStep avail queue l0).1 = c0 from hc0_eq_r0.symm]; simp only [hshort, ↓reduceIte]; rfl
        have hcw1_m1 : m1.canWrite b1 c1.length = true := by
          let rest_c := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
                (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
                  (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                    LinuxMemFrag.fragChannelTrace evs))))
          rw [hsplit0, hsplit1] at hrel
          have hw0 := linuxMemRel_upd_uninit_writeBytes (addr := b0) (newBs := c0)
            (frame := LinuxMemFrag.fragPtsToUninit b1 c1.length • rest_c)
            (rel_perm (by dsimp only [rest_c]; ac_rfl) hrel)
          exact (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left (linuxMemRel_mono_right hw0))).2
        have hsfd1 : os1.fs.fds fd = some desc1 := by
          simp [os1, fs1, LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd]
        have hstep1 := execRead_stdio_interactive_step (env := env)
          (args := { args with a1 := b1, a2 := BitVec.ofNat 64 l1 }) (m := m1) (os := os1)
          (fd := fd) (desc := desc1)
          (avail := r0.2.1) (queue := r0.2.2) (pos := pos + c0.length) (bufLen := l1)
          hfd hfd_lt hto1 hnot_va1 hsfd1 hkind hread
          rfl hdrop1 rfl
          (by rwa [Nat.min_eq_left hl1_le, ← hc1_eq])
        dsimp only [] at hstep1
        rw [Nat.min_eq_left hl1_le] at hstep1
        by_cases heof1 : ((r0.2.1.isEmpty && decide (l1 > 0)) && r0.2.2.isEmpty) = true
        · have h1 := (Bool.and_eq_true _ _).mp heof1
          have hq1Nil : r0.2.2 = [] := List.isEmpty_iff.mp h1.2
          have hhe1 := (Bool.and_eq_true _ _).mp h1.1
          have hav1Nil : r0.2.1 = [] := List.isEmpty_iff.mp hhe1.1
          have hl1pos : 0 < l1 := of_decide_eq_true hhe1.2
          have hc1Nil : c1 = [] := by rw [hc1_eq]; simp [interactiveReadStep, h1.1, hq1Nil]
          have hav'Eq : avail' = r0.2.1 := by rw [hav'_eq, hav1Nil]; simp [interactiveReadStep, hq1Nil]
          have hq'Eq : queue' = r0.2.2 := by rw [hq'_eq, hq1Nil]; simp [interactiveReadStep, h1.1]
          have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
                [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
              SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length) := by
            unfold execIovLoop; dsimp only []
            rw [hstep0']
            simp only [SyscallResult.retVal, hslt0, Bool.false_eq_true, ↓reduceIte, hto_c0, hto0, hshort, Nat.zero_add]
            unfold execIovLoop; dsimp only []
            rw [hstep1, heof1]
            simp only [↓reduceIte, SyscallResult.retVal, hpr_slt, Bool.false_eq_true, hto1,
              BitVec.toNat_ofNat, Nat.zero_mod, hl1pos, Nat.add_zero]
          rw [hloop]
          have hretEq : (SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length)).ret =
              BitVec.ofNat 64 (c0.length + c1.length) := by
            rw [hc1Nil]; simp only [List.length_nil, Nat.add_zero]; rfl
          refine ⟨LinuxMem.writeBytes_keepsFrozen hcw0, rfl, rfl, rfl,
            LinuxMem.writeBytes_userVaMapped hva b0 c0, hsig, _, ?_, hretEq, rfl⟩
          intro frame hfr
          dsimp only [SyscallResult.retVal]
          rw [hsplit0, hsplit1] at hfr
          let rest0 := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) • frame))
          have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
            (rest := LinuxMemFrag.fragFdOwn fd (.own 1) desc •
              (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                (LinuxMemFrag.fragChannelTrace evs • rest0)))
            (rel_perm (by dsimp only [rest0]; ac_rfl) hfr)
          have hwb1 : m1.writeBytes b1 [] = m1 := rfl
          rw [hc1Nil, hwb1] at hw1
          have hup0 := linuxMemRel_upd_stdinInteractive_dup_read (chunk := c0) (queue' := r0.2.2)
            (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) [] • rest0))
            (Nat.le_add_right pos c0.length) hplen1 hdrop1 (rel_perm (by ac_rfl) hw1)
            (by rw [FsState.allStdin, hq]; exact interactiveReadStdin_allStdin_eq)
          rw [hc1Nil, hav'Eq, hq'Eq]
          simp only [List.length_nil, Nat.add_zero, List.append_nil]
          exact rel_perm (by dsimp only [rest0]; rw [hc1Nil]; simp only [List.length_nil]; ac_rfl) hup0
        · let stdin2 := interactiveReadStdin stdin1 r0.2.1 r0.2.2 l1
          let m2 := m1.writeBytes b1 c1
          let desc2 : FdEntry := { desc1 with offset := pos + c0.length + c1.length }
          let fs2 := { os1.fs with stdin := stdin2, stdinQueue := queue', stdinPos := pos + c0.length + c1.length }.setFd fd (some desc2)
          let os2 := (os1.setFs fs2).appendTrace (TraceEvent.ofStdinBytes c1)
          have hstep1' : AsmCore.execRead env.abi { args with a1 := b1, a2 := BitVec.ofNat 64 l1 } m1 os1 =
              SyscallResult.retVal m2 os2 (BitVec.ofNat 64 c1.length) := by
            rw [hstep1]; simp only [heof1, Bool.false_eq_true, ↓reduceIte]
            rw [← hc1_eq, ← hq'_eq]; rfl
          have hslt1 : (BitVec.ofNat 64 c1.length).slt 0#64 = false :=
            bv_ofNat64_slt_zero_false_of_le_maxRw (by omega)
          have hto_c1 : (BitVec.ofNat 64 c1.length).toNat = c1.length :=
            bv_ofNat64_toNat_of_le_maxRw (by omega)
          have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
                [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
              SyscallResult.retVal m2 os2 (BitVec.ofNat 64 (c0.length + c1.length)) := by
            unfold execIovLoop; dsimp only []
            rw [hstep0']
            simp only [SyscallResult.retVal, hslt0, Bool.false_eq_true, ↓reduceIte, hto_c0, hto0, hshort, Nat.zero_add]
            unfold execIovLoop; dsimp only []
            rw [hstep1']
            by_cases hlt1 : c1.length < l1
            · simp only [SyscallResult.retVal, hslt1, Bool.false_eq_true, ↓reduceIte, hto_c1, hto1, hlt1]
            · simp only [SyscallResult.retVal, hslt1, Bool.false_eq_true, ↓reduceIte, hto_c1, hto1, hlt1, execIovLoop]
          rw [hloop]
          have hkf : KeepsFrozen m m2 :=
            keepsFrozen_trans (LinuxMem.writeBytes_keepsFrozen hcw0) (LinuxMem.writeBytes_keepsFrozen hcw1_m1)
          have hva2 : UserVaMappedCore env.cfg.vaLimit m2 :=
            LinuxMem.writeBytes_userVaMapped (LinuxMem.writeBytes_userVaMapped hva b0 c0) b1 c1
          have hpd1 := interactiveReadStdin_plen_drop hplen1 hdrop1 heof1
          have hplen2 : pos + c0.length + c1.length ≤ stdin2.length := by simpa [stdin2, ← hc1_eq] using hpd1.1
          have hdrop2 : stdin2.drop (pos + c0.length + c1.length) = avail' := by
            simpa [stdin2, ← hc1_eq, ← hav'_eq] using hpd1.2
          refine ⟨hkf, rfl, rfl, rfl, hva2, hsig, _, ?_, rfl, rfl⟩
          intro frame hfr
          dsimp only [SyscallResult.retVal]
          rw [hsplit0, hsplit1] at hfr
          let rest0 := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) • frame))
          have hw2 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
            (rest := LinuxMemFrag.fragFdOwn fd (.own 1) desc •
              (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                (LinuxMemFrag.fragChannelTrace evs • rest0)))
            (rel_perm (by dsimp only [rest0]; ac_rfl) hfr)
          have hup0 := linuxMemRel_upd_stdinInteractive_dup_read (chunk := c0) (queue' := r0.2.2)
            (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 • rest0))
            (Nat.le_add_right pos c0.length) hplen1 hdrop1 (rel_perm (by ac_rfl) hw2)
            (by rw [FsState.allStdin, hq]; exact interactiveReadStdin_allStdin_eq)
          have hup1 := linuxMemRel_upd_stdinInteractive_dup_read (chunk := c1) (queue' := queue')
            (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 • rest0))
            (Nat.le_add_right (pos + c0.length) c1.length) hplen2 hdrop2 hup0
            (by rw [hq'_eq]; exact interactiveReadStdin_allStdin_eq)
          have htr : evs ++ c0.map .stdinByte ++ c1.map .stdinByte = evs ++ (c0 ++ c1).map .stdinByte := by
            simp [List.map_append, List.append_assoc]
          have hdesc2 : ({ desc1 with offset := pos + c0.length + c1.length } : FdEntry) =
              { desc with offset := pos + c0.length + c1.length } := rfl
          rw [htr, hdesc2] at hup1
          exact rel_perm (by dsimp only [rest0]; ac_rfl) hup1

/-! ## 3. 2-Segment `readv` on Open Readable `.localFile` (`fd ≥ 3`) -/

private theorem execRead_file_step {env : LinuxSyscallEnv} {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {fd : BitVec 64} {desc : FdEntry}
    {content : List (BitVec 8)} {bufLen : Nat}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcnt : args.a2.toNat = bufLen)
    (hnot_va : ¬ args.a1.toNat + bufLen > env.abi.userVaLimit.toNat)
    (hsfd : os.fs.fds fd = some desc)
    (hkind : desc.kind = .localFile)
    (hread : desc.accMode.canRead = true)
    (hfdBytes : os.fs.fdBytes desc = content)
    (hlfs : desc.offset + bufLen ≤ MAX_LFS_FILESIZE)
    (hmax : bufLen ≤ MAX_RW_COUNT)
    (hcw : m.canWrite args.a1 ((content.drop desc.offset).take bufLen).length = true) :
    let chunk := (content.drop desc.offset).take bufLen
    AsmCore.execRead env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 chunk)
        (os.setFs (os.fs.setFd fd (some { desc with offset := desc.offset + chunk.length })))
        (BitVec.ofNat 64 chunk.length) := by
  intro chunk
  have hslt := slt_zero32_false_of_ze64 hfd hfd_lt
  have hdir : (desc.kind == .localDir) = false := by rw [hkind]; rfl
  have hlf : (desc.kind == .localFile) = true := by rw [hkind]; rfl
  have hst : (desc.kind == .stdio) = false := by rw [hkind]; rfl
  have hlfs_f : decide (desc.offset + bufLen > MAX_LFS_FILESIZE) = false := decide_eq_false (by omega)
  unfold AsmCore.execRead AsmCore.execReadCommon
  simp only [Bool.false_and, Bool.and_false, Bool.true_or, Bool.not_false, Bool.not_true, hslt,
    Bool.false_eq_true, ↓reduceIte, hfd, hsfd, hdir, hlf, hst, hread, hcnt,
    decide_eq_false hnot_va, hlfs_f, Nat.min_eq_left hmax, hfdBytes]
  have hcw' : m.canWrite args.a1 chunk.length = true := hcw
  change (if m.canWrite args.a1 chunk.length = true then _ else _) = _
  simp only [hcw', ↓reduceIte]; rfl

/-- Two-segment `readv(fd, iov, 2)` on an open readable `.localFile` descriptor `fd ≥ 3`
    (`iov = [(b0, l0), (b1, l1)]`, `l0 + l1 ≤ MAX_RW_COUNT`,
    `desc.offset + (l0 + l1) ≤ MAX_LFS_FILESIZE`). -/
theorem linuxStep_readv2_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {dqFs dqIov : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    {b0 b1 : BitVec 64} {l0 l1 : Nat}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hread : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hvlen : (args.a2.truncate 32).toNat = 2)
    (hvec_va : args.a1.toNat + 32 ≤ env.cfg.vaLimit)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hlfs : desc.offset + (l0 + l1) ≤ MAX_LFS_FILESIZE)
    (hz0 : l0 = 0 → b0.toNat ≤ env.cfg.vaLimit)
    (hz1 : l1 = 0 → b1.toNat ≤ env.cfg.vaLimit) :
    let c0 := (content.drop desc.offset).take l0
    let c1 := (content.drop (desc.offset + c0.length)).take l1
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execReadv) args
      (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
        (LinuxMemFrag.fragPtsToUninit b0 l0 •
          (LinuxMemFrag.fragPtsToUninit b1 l1 •
            (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
              LinuxMemFrag.fragFsEntries dqFs entries))))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 (c0.length + c1.length) ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
          (LinuxMemFrag.fragPtsTo b0 (.own 1) c0 •
            (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
              (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 •
                (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
                  (LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := desc.offset + c0.length + c1.length } •
                    LinuxMemFrag.fragFsEntries dqFs entries)))))) := by
  intro c0 c1
  have hmaxF : FsState.maxOpenFds = 1024 := rfl
  have hmaxRw : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hfd_31 : fd.toNat < 2 ^ 31 := by omega
  have hl0_le : l0 ≤ MAX_RW_COUNT := by omega
  have hl1_le : l1 ≤ MAX_RW_COUNT := by omega
  have hto0 : (BitVec.ofNat 64 l0).toNat = l0 := bv_ofNat64_toNat_of_le_maxRw hl0_le
  have hto1 : (BitVec.ofNat 64 l1).toNat = l1 := bv_ofNat64_toNat_of_le_maxRw hl1_le
  have hc0_le : c0.length ≤ l0 := List.length_take_le _ _
  have hc1_le : c1.length ≤ l1 := List.length_take_le _ _
  have hsplit0 : LinuxMemFrag.fragPtsToUninit b0 l0 =
      LinuxMemFrag.fragPtsToUninit b0 c0.length •
        LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) := by
    have h := linuxFragPtsToUninit_add (addr := b0) (n1 := c0.length) (n2 := l0 - c0.length) (by omega)
    rwa [Nat.add_sub_of_le hc0_le] at h
  have hsplit1 : LinuxMemFrag.fragPtsToUninit b1 l1 =
      LinuxMemFrag.fragPtsToUninit b1 c1.length •
        LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) := by
    have h := linuxFragPtsToUninit_add (addr := b1) (n1 := c1.length) (n2 := l1 - c1.length) (by omega)
    rwa [Nat.add_sub_of_le hc1_le] at h
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrelIov := linuxMemRel_mono_left hrel
  have hrelU0 := linuxMemRel_mono_left (linuxMemRel_mono_right hrel)
  have hrelU1 := linuxMemRel_mono_left (linuxMemRel_mono_right (linuxMemRel_mono_right hrel))
  have hrelFd := linuxMemRel_mono_left (linuxMemRel_mono_right (linuxMemRel_mono_right (linuxMemRel_mono_right hrel)))
  have hrelFs := linuxMemRel_mono_right (linuxMemRel_mono_right (linuxMemRel_mono_right (linuxMemRel_mono_right hrel)))
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq hrelFd
  have hentries : os.fs.entries = entries := (linuxMemRel_fsEntries_eq hrelFs).2
  have hfdBytes : os.fs.fdBytes desc = content := by
    simp [FsState.fdBytes, hkind, FsState.files, FsState.getEntry, hentries, hpath, hfile]
  have hcw0_full := (linuxMemRel_ptsToUninit_canWrite hrelU0).2
  have hcw1_full := (linuxMemRel_ptsToUninit_canWrite hrelU1).2
  have hcw0 : m.canWrite b0 c0.length = true :=
    (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left (hsplit0 ▸ hrelU0))).2
  have hva0 : b0.toNat + l0 ≤ env.cfg.vaLimit := by
    by_cases hz : l0 = 0
    · have := hz0 hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) (by omega) hcw0_full
  have hva1 : b1.toNat + l1 ≤ env.cfg.vaLimit := by
    by_cases hz : l1 = 0
    · have := hz1 hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) (by omega) hcw1_full
  have hnot_vec_gt : ¬ args.a1.toNat + 16 * 2 > env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; omega
  have hnot_va0 : ¬ b0.toNat + l0 > env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; omega
  have hnot_va1 : ¬ b1.toNat + l1 > env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; omega
  have hnot_uio : ¬ (2 : Nat) > UIO_MAXIOV := by have : UIO_MAXIOV = 1024 := rfl; omega
  have hnot_max : ¬ l0 + l1 > MAX_RW_COUNT := by omega
  have hnot_lfs : ¬ desc.offset + (l0 + l1) > MAX_LFS_FILESIZE := by omega
  have hiov : readIovecs m os args.a1 2 = .ok [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] := by
    have h := readIovecs_lens_of_linuxMemRel (segs := [(b0, l0), (b1, l1)])
      (by have : UIO_MAXIOV = 1024 := rfl; simp; omega)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
      hrelIov
    simpa using h
  have hprobe : (AsmCore.execRead env.abi { args with a1 := 0#64, a2 := 0#64 } m os).status = .Running ∧
      (AsmCore.execRead env.abi { args with a1 := 0#64, a2 := 0#64 } m os).ret = 0#64 := by
    have hcwz : m.canWrite 0#64 0 = true := rfl
    have hp := execRead_file_step (env := env) (args := { args with a1 := 0#64, a2 := 0#64 }) (bufLen := 0)
      hfd hfd_31 rfl (by simp only [BitVec.toNat_ofNat, Nat.add_zero]; exact Nat.not_lt_zero _)
      hsfd hkind hread hfdBytes (by omega) (by omega) (by simpa using hcwz)
    dsimp only [] at hp; rw [hp]; simp [SyscallResult.retVal]
  have hpr_slt : (0#64 : BitVec 64).slt 0#64 = false := by decide
  have hkind_lf : (desc.kind == .localFile) = true := by rw [hkind]; rfl
  have hcommon : AsmCore.execReadv env.abi args m os =
      if l0 + l1 = 0 then SyscallResult.retVal m os 0#64
      else execIovLoop AsmCore.execRead env.abi args m os 0
        [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] := by
    unfold AsmCore.execReadv AsmCore.execRwvCommon
    dsimp only []
    rw [hprobe.1, hprobe.2]
    simp only [hpr_slt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hvlen, hnot_uio,
      hnot_vec_gt, hiov, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      hto0, hto1, hnot_max, List.any_cons, List.any_nil, Bool.or_false, Bool.true_or,
      decide_eq_false hnot_va0, decide_eq_false hnot_va1, hfd, hsfd, hkind_lf,
      Bool.true_and, decide_eq_false hnot_lfs]
    rfl
  rw [hcommon]
  by_cases htot0 : l0 + l1 = 0
  · simp only [htot0, ↓reduceIte]
    have hl0z : l0 = 0 := by omega
    have hl1z : l1 = 0 := by omega
    have hc0Nil : c0 = [] := by simp [c0, hl0z]
    have hc1Nil : c1 = [] := by simp [c1, hl1z]
    have hret0 : (SyscallResult.retVal m os 0#64).ret = BitVec.ofNat 64 (c0.length + c1.length) := by
      rw [hc0Nil, hc1Nil]; rfl
    refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, hret0, rfl⟩
    intro frame hfr
    rw [hsplit0, hsplit1] at hfr
    let rest := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
      (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
        (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
          (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
            (LinuxMemFrag.fragFsEntries dqFs entries • frame))))
    have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1) (rest := rest)
      (rel_perm (by dsimp only [rest]; ac_rfl) hfr)
    have hwb0 : m.writeBytes b0 [] = m := rfl
    have hwb1 : m.writeBytes b1 [] = m := rfl
    rw [hc0Nil, hc1Nil, hwb0, hwb1] at hw1
    rw [hc0Nil, hc1Nil]
    simp only [List.length_nil, Nat.add_zero]
    have hdescEq : ({ desc with offset := desc.offset } : FdEntry) = desc := rfl
    rw [hdescEq]
    exact rel_perm (by dsimp only [rest]; rw [hc0Nil, hc1Nil]; simp only [List.length_nil]; ac_rfl) hw1
  · simp only [htot0, ↓reduceIte]
    let m1 := m.writeBytes b0 c0
    let desc1 : FdEntry := { desc with offset := desc.offset + c0.length }
    let os1 := os.setFs (os.fs.setFd fd (some desc1))
    have hstep0 : AsmCore.execRead env.abi { args with a1 := b0, a2 := BitVec.ofNat 64 l0 } m os =
        SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length) :=
      execRead_file_step (env := env)
        (args := { args with a1 := b0, a2 := BitVec.ofNat 64 l0 }) (bufLen := l0)
        hfd hfd_31 hto0 hnot_va0 hsfd hkind hread hfdBytes (by omega) hl0_le hcw0
    have hslt0 : (BitVec.ofNat 64 c0.length).slt 0#64 = false :=
      bv_ofNat64_slt_zero_false_of_le_maxRw (by omega)
    have hto_c0 : (BitVec.ofNat 64 c0.length).toNat = c0.length :=
      bv_ofNat64_toNat_of_le_maxRw (by omega)
    by_cases hshort : c0.length < l0
    · have hc1Nil : c1 = [] := by
        have hlen : (content.drop desc.offset).length < l0 := by
          have : c0.length = min l0 (content.drop desc.offset).length := List.length_take
          omega
        have hc0Len : c0.length = (content.drop desc.offset).length := by
          have : c0.length = min l0 (content.drop desc.offset).length := List.length_take
          omega
        have hdrop0 : content.drop (desc.offset + c0.length) = [] := by
          rw [List.drop_eq_nil_iff, hc0Len, List.length_drop]; omega
        simp [c1, hdrop0]
      have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
            [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
          SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length) := by
        unfold execIovLoop; dsimp only []
        rw [hstep0]
        simp only [SyscallResult.retVal, m1, os1, desc1, hslt0, Bool.false_eq_true, ↓reduceIte, hto_c0, hto0, hshort, Nat.zero_add]
      rw [hloop]
      have hretEq : (SyscallResult.retVal m1 os1 (BitVec.ofNat 64 c0.length)).ret =
          BitVec.ofNat 64 (c0.length + c1.length) := by
        rw [hc1Nil]; simp only [List.length_nil, Nat.add_zero]; rfl
      refine ⟨LinuxMem.writeBytes_keepsFrozen hcw0, rfl, rfl, rfl,
        LinuxMem.writeBytes_userVaMapped hva b0 c0, hsig, _, ?_, hretEq, rfl⟩
      intro frame hfr
      dsimp only [SyscallResult.retVal]
      rw [hsplit0, hsplit1] at hfr
      let rest0 := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
        (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
          (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
            (LinuxMemFrag.fragFsEntries dqFs entries • frame)))
      have hw1 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
        (rest := LinuxMemFrag.fragFdOwn fd (.own 1) desc • rest0)
        (rel_perm (by dsimp only [rest0]; ac_rfl) hfr)
      have hwb1 : m1.writeBytes b1 [] = m1 := rfl
      rw [hc1Nil, hwb1] at hw1
      have huf := linuxMemRel_upd_fd (desc' := desc1)
        (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) [] • rest0))
        (rel_perm (by ac_rfl) hw1)
      rw [hc1Nil]
      simp only [List.length_nil, Nat.add_zero]
      exact rel_perm (by dsimp only [rest0]; rw [hc1Nil]; simp only [List.length_nil]; ac_rfl) huf
    · have hcw1_m1 : m1.canWrite b1 c1.length = true := by
        let rest_c := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
          (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
            (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
              (LinuxMemFrag.fragFdOwn fd (.own 1) desc • LinuxMemFrag.fragFsEntries dqFs entries)))
        rw [hsplit0, hsplit1] at hrel
        have hw0 := linuxMemRel_upd_uninit_writeBytes (addr := b0) (newBs := c0)
          (frame := LinuxMemFrag.fragPtsToUninit b1 c1.length • rest_c)
          (rel_perm (by dsimp only [rest_c]; ac_rfl) hrel)
        exact (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left (linuxMemRel_mono_right hw0))).2
      have hsfd1 : os1.fs.fds fd = some desc1 := by
        simp [os1, LinuxOsState.setFs, FsState.setFd]
      have hfdBytes1 : os1.fs.fdBytes desc1 = content := by
        simp [os1, desc1, LinuxOsState.setFs, FsState.setFd, FsState.fdBytes, hkind,
          FsState.files, FsState.getEntry, hentries, hpath, hfile]
      let m2 := m1.writeBytes b1 c1
      let desc2 : FdEntry := { desc1 with offset := desc.offset + c0.length + c1.length }
      let os2 := os1.setFs (os1.fs.setFd fd (some desc2))
      have hstep1 : AsmCore.execRead env.abi { args with a1 := b1, a2 := BitVec.ofNat 64 l1 } m1 os1 =
          SyscallResult.retVal m2 os2 (BitVec.ofNat 64 c1.length) :=
        execRead_file_step (env := env)
          (args := { args with a1 := b1, a2 := BitVec.ofNat 64 l1 }) (m := m1) (os := os1)
          (fd := fd) (desc := desc1) (content := content) (bufLen := l1)
          hfd hfd_31 hto1 hnot_va1 hsfd1 hkind hread hfdBytes1 (by dsimp [desc1]; omega) hl1_le hcw1_m1
      have hslt1 : (BitVec.ofNat 64 c1.length).slt 0#64 = false :=
        bv_ofNat64_slt_zero_false_of_le_maxRw (by omega)
      have hto_c1 : (BitVec.ofNat 64 c1.length).toNat = c1.length :=
        bv_ofNat64_toNat_of_le_maxRw (by omega)
      have hloop : execIovLoop AsmCore.execRead env.abi args m os 0
            [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] =
          SyscallResult.retVal m2 os2 (BitVec.ofNat 64 (c0.length + c1.length)) := by
        unfold execIovLoop; dsimp only []
        rw [hstep0]
        simp only [SyscallResult.retVal, hslt0, Bool.false_eq_true, ↓reduceIte, hto_c0, hto0, hshort, Nat.zero_add]
        unfold execIovLoop; dsimp only []
        change (let r := AsmCore.execRead env.abi { args with a1 := b1, a2 := BitVec.ofNat 64 l1 } m1 os1; _) = _
        dsimp only []
        rw [hstep1]
        by_cases hlt1 : c1.length < l1
        · simp only [SyscallResult.retVal, m2, os2, desc2, hslt1, Bool.false_eq_true, ↓reduceIte, hto_c1, hto1, hlt1]
        · simp only [SyscallResult.retVal, m2, os2, desc2, hslt1, Bool.false_eq_true, ↓reduceIte, hto_c1, hto1, hlt1, execIovLoop]
      rw [hloop]
      have hkf : KeepsFrozen m m2 :=
        keepsFrozen_trans (LinuxMem.writeBytes_keepsFrozen hcw0) (LinuxMem.writeBytes_keepsFrozen hcw1_m1)
      have hva2 : UserVaMappedCore env.cfg.vaLimit m2 :=
        LinuxMem.writeBytes_userVaMapped (LinuxMem.writeBytes_userVaMapped hva b0 c0) b1 c1
      refine ⟨hkf, rfl, rfl, rfl, hva2, hsig, _, ?_, rfl, rfl⟩
      intro frame hfr
      dsimp only [SyscallResult.retVal]
      rw [hsplit0, hsplit1] at hfr
      let rest0 := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
        (LinuxMemFrag.fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) •
          (LinuxMemFrag.fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) •
            (LinuxMemFrag.fragFsEntries dqFs entries • frame)))
      have hw2 := upd_uninit_write2 (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
        (rest := LinuxMemFrag.fragFdOwn fd (.own 1) desc • rest0)
        (rel_perm (by dsimp only [rest0]; ac_rfl) hfr)
      have huf0 := linuxMemRel_upd_fd (desc' := desc1)
        (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 • rest0))
        (rel_perm (by ac_rfl) hw2)
      have huf1 := linuxMemRel_upd_fd (desc' := desc2)
        (frame := LinuxMemFrag.fragPtsTo b0 (.own 1) c0 • (LinuxMemFrag.fragPtsTo b1 (.own 1) c1 • rest0))
        huf0
      have hdesc2 : desc2 = { desc with offset := desc.offset + c0.length + c1.length } := rfl
      rw [hdesc2] at huf1
      exact rel_perm (by dsimp only [rest0]; ac_rfl) huf1

end AtomSep
