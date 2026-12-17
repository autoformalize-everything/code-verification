/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Proofs.InteractiveEquiv
import Equivalence.Proofs.AtomSepInteractive
import ProofLib.Process.ElfInit
import ProofLib.SymExec.Stepper

/-!
# End-to-End Interactive Equivalence Test: Bulk-Write `cat` vs Byte-Write `cat` (`Equivalence.Testing.InteractiveCatEquiv`)

- **Layer / Role**: End-to-end validation test (`Equivalence:Testing`, `0 sorry`, standard axioms).
- **Purpose**: Validates the entire interactive channel-observer equivalence pipeline
  (`Equivalence.ElfInteractiveEquiv` ← `elfInteractiveEquiv_of_refines` ←
  `elfRefinesInteractive_of_reaches_exit` ← `ProofLib.Logic.Core` interactive stdio UR +
  channel syscall rules) on two distinct static AArch64 `ET_EXEC` ELF64 streaming `cat` binaries:
  1. `catBulkElf`: 16-instruction streaming `cat` (`16`-byte stack frame, bulk `write(1, sp, n)`
     per read chunk, terminates via `SYS_exit_group = 94`).
  2. `catByteElf`: 21-instruction streaming `cat` (`32`-byte stack frame, nested inner loop
     emitting `n` individual 1-byte `write(1, cursor, 1)` syscalls, terminates via `SYS_exit = 93`).
- Proves `Equivalence.ElfInteractiveEquiv catBulkElf catByteElf (fun inputs _ => inputs.Valid)` for
  **all** valid `execve(2)` inputs and **all** interactive `stdinChunks` schedules with `0 sorry`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Equivalence.Testing.InteractiveCatEquiv

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process Equivalence

private def u16le (n : Nat) : List (BitVec 8) := bytesLE 2 (BitVec.ofNat 64 n)
private def u32le (n : Nat) : List (BitVec 8) := bytesLE 4 (BitVec.ofNat 64 n)
private def u64le (n : Nat) : List (BitVec 8) := bytesLE 8 (BitVec.ofNat 64 n)
private def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) := ws.flatMap leBytes32

private def entryAddr : BitVec 64 := 0x200078#64

/-- Build a minimal 1-`PT_LOAD` (`PF_R | PF_X`) static AArch64 `ET_EXEC` ELF64 image placing
    `codeBytes` directly at `0x200078` (file offset `120 = 64 + 56`). -/
private def mkSingleRxElf (codeBytes : List (BitVec 8)) : List (BitVec 8) :=
  let totalLen := 120 + codeBytes.length
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8,
     0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
    u16le 2 ++ u16le 183 ++ u32le 1 ++
    u64le entryAddr.toNat ++ u64le 64 ++ u64le 0 ++
    u32le 0 ++ u16le 64 ++ u16le 56 ++ u16le 1 ++ u16le 0 ++ u16le 0 ++ u16le 0
  let phdr0 : List (BitVec 8) :=
    u32le 1 ++ u32le 5 ++ u64le 0 ++ u64le 0x200000 ++ u64le 0x200000 ++
    u64le totalLen ++ u64le totalLen ++ u64le 0x1000
  ehdr ++ phdr0 ++ codeBytes

/-! ## Binary A (`catBulkElf`): 16B stack, bulk `write(1, sp, n)`, `SYS_exit_group` -/

private def catBulkWords : List (BitVec 32) := [
  0xd10043ff#32, -- 0x00: sub  sp, sp, #16
  0xd2800000#32, -- 0x04: mov  x0, #0        (loop)
  0x910003e1#32, -- 0x08: mov  x1, sp
  0xd2800202#32, -- 0x0c: mov  x2, #16
  0xd28007e8#32, -- 0x10: mov  x8, #63       (SYS_read)
  0xd4000001#32, -- 0x14: svc  #0
  0xb40000e0#32, -- 0x18: cbz  x0, 0x34      (exit)
  0xaa0003e2#32, -- 0x1c: mov  x2, x0
  0xd2800020#32, -- 0x20: mov  x0, #1
  0x910003e1#32, -- 0x24: mov  x1, sp
  0xd2800808#32, -- 0x28: mov  x8, #64       (SYS_write)
  0xd4000001#32, -- 0x2c: svc  #0
  0x17fffff5#32, -- 0x30: b    0x04          (loop)
  0xd2800000#32, -- 0x34: mov  x0, #0        (exit)
  0xd2800bc8#32, -- 0x38: mov  x8, #94       (SYS_exit_group)
  0xd4000001#32  -- 0x3c: svc  #0
]

private def catBulkBytes : List (BitVec 8) := wordsToBytes catBulkWords

/-- Compiled static AArch64 ELF64 binary for bulk-writing streaming `cat`. -/
public def catBulkElf : List (BitVec 8) := mkSingleRxElf catBulkBytes

/-! ## Binary B (`catByteElf`): 32B stack, byte-by-byte inner loop `write(1, x20, 1)`, `SYS_exit` -/

private def catByteWords : List (BitVec 32) := [
  0xd10083ff#32, -- 0x00: sub  sp, sp, #32
  0xd2800000#32, -- 0x04: mov  x0, #0        (outer)
  0x910003e1#32, -- 0x08: mov  x1, sp
  0xd2800202#32, -- 0x0c: mov  x2, #16
  0xd28007e8#32, -- 0x10: mov  x8, #63       (SYS_read)
  0xd4000001#32, -- 0x14: svc  #0
  0xb4000180#32, -- 0x18: cbz  x0, 0x48      (exit)
  0xaa0003f3#32, -- 0x1c: mov  x19, x0
  0x910003f4#32, -- 0x20: mov  x20, sp
  0xd2800020#32, -- 0x24: mov  x0, #1        (inner)
  0xaa1403e1#32, -- 0x28: mov  x1, x20
  0xd2800022#32, -- 0x2c: mov  x2, #1
  0xd2800808#32, -- 0x30: mov  x8, #64       (SYS_write)
  0xd4000001#32, -- 0x34: svc  #0
  0x91000694#32, -- 0x38: add  x20, x20, #1
  0xd1000673#32, -- 0x3c: sub  x19, x19, #1
  0xb5ffff33#32, -- 0x40: cbnz x19, 0x24     (inner)
  0x17fffff0#32, -- 0x44: b    0x04          (outer)
  0xd2800000#32, -- 0x48: mov  x0, #0        (exit)
  0xd2800ba8#32, -- 0x4c: mov  x8, #93       (SYS_exit)
  0xd4000001#32  -- 0x50: svc  #0
]

private def catByteBytes : List (BitVec 8) := wordsToBytes catByteWords

/-- Compiled static AArch64 ELF64 binary for byte-by-byte streaming `cat`. -/
public def catByteElf : List (BitVec 8) := mkSingleRxElf catByteBytes

/-! ## Shared Pure Interactive Model for 16-Byte-Read Streaming `cat` -/

private def catMeasure (avail : List (BitVec 8)) (queue : List (List (BitVec 8))) : Nat :=
  avail.length + queue.flatten.length + queue.length

private theorem interactiveReadStep_measure_lt
    (avail : List (BitVec 8)) (queue : List (List (BitVec 8))) (n : Nat)
    (hne : (interactiveReadStep avail queue n).1 ≠ []) :
    catMeasure (interactiveReadStep avail queue n).2.1 (interactiveReadStep avail queue n).2.2 <
      catMeasure avail queue := by
  unfold interactiveReadStep at hne ⊢
  unfold catMeasure
  by_cases hcond : (avail.isEmpty && decide (n > 0)) = true
  · simp only [hcond, ↓reduceIte] at hne ⊢
    cases queue with
    | nil => exact False.elim (hne rfl)
    | cons nextChunk rest =>
      simp only [List.length_drop, List.length_take, List.flatten_cons, List.length_append,
        List.length_cons] at hne ⊢
      have hpos : 0 < (nextChunk.take n).length := List.length_pos_iff.mpr hne
      simp only [List.length_take] at hpos
      omega
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    simp only [List.length_drop, List.length_take] at hne ⊢
    have hpos : 0 < (avail.take n).length := List.length_pos_iff.mpr hne
    simp only [List.length_take] at hpos
    omega

/-- Pure streaming channel trace and unread suffix produced by reading `≤ 16` bytes per turn
    until `read(0)` returns `0`, echoing each read chunk immediately to `stdout`. -/
private def catSim (avail : List (BitVec 8)) (queue : List (List (BitVec 8))) :
    List StdioChannelEvent × List (BitVec 8) :=
  let res := interactiveReadStep avail queue 16
  if h : res.1 = [] then
    ([], res.2.1 ++ res.2.2.flatten)
  else
    let tail := catSim res.2.1 res.2.2
    (res.1.map .stdinByte ++ res.1.map .stdoutByte ++ tail.1, tail.2)
termination_by catMeasure avail queue
decreasing_by exact interactiveReadStep_measure_lt avail queue 16 h

private theorem catSim_eq (avail : List (BitVec 8)) (queue : List (List (BitVec 8))) :
    let res := interactiveReadStep avail queue 16
    catSim avail queue =
      if res.1 = [] then ([], res.2.1 ++ res.2.2.flatten)
      else
        let tail := catSim res.2.1 res.2.2
        (res.1.map .stdinByte ++ res.1.map .stdoutByte ++ tail.1, tail.2) := by
  dsimp only
  rw [catSim.eq_def]
  dsimp only
  split <;> simp_all

private def catModel (inputs : ProcessInputs) (stdinChunks : List (List (BitVec 8))) :
    InteractiveModel :=
  let sim := catSim (stdinChunks.headD []) (stdinChunks.drop 1)
  { exitCode := 0#64
    signal := none
    fsEntries := (initFsState inputs).entries
    unreadStdin := sim.2
    channels := sim.1.map toChannelEvent }

/-! ## Shared ELF Parsing & Stack/Code Extraction Helpers -/

private theorem stackBelow_to_buf {sp : BitVec 64} {cap frameSz : Nat}
    (hframe : frameSz ≤ cap) :
    StackBelow sp cap ⊢
      ptsToUninit (sp - BitVec.ofNat 64 frameSz) frameSz := by
  refine Entails.trans (stackBelow_alloc hframe) ?_
  refine Entails.trans (sepConj_elim_right _ _) ?_
  exact sepConj_elim_right _ _

private theorem merge_read_buf (addr : BitVec 64) (chunk : List (BitVec 8)) (bufLen : Nat)
    (hle : chunk.length ≤ bufLen) (h64 : bufLen ≤ 2 ^ 64 := by omega) :
    (ptsTo addr .full chunk ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length)) ⊢
      |==> ptsToUninit addr bufLen := by
  have h1 : (ptsTo addr .full chunk ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length)) ⊢
      |==> (ptsToUninit addr chunk.length ∗
        ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length)) :=
    Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full addr chunk)) (bupd_frame_r _ _)
  refine Entails.trans h1 (bupd_mono ?_)
  rw [← ptsToUninit_split addr chunk.length (bufLen - chunk.length) (by omega),
    Nat.add_sub_cancel' hle]
  exact Entails.refl _

private theorem interactiveReadStep_len_le (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (n : Nat) :
    (interactiveReadStep avail queue n).1.length ≤ n := by
  unfold interactiveReadStep
  split
  · cases queue with
    | nil => simp
    | cons nextChunk _ => simp [Nat.min_le_left]
  · simp [Nat.min_le_left]

private theorem codeAt_slice_word (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (w : BitVec 32)
    (hlen64 : bs.length ≤ 2 ^ 64)
    (heq : (bs.drop off).take 4 = leBytes32 w)
    (hbounds : off + 4 ≤ bs.length) :
    codeAt base bs ⊢ codeAt (base + BitVec.ofNat 64 off) (leBytes32 w) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have h2 : bs.drop off = (bs.drop off).take 4 ++ (bs.drop off).drop 4 :=
    (List.take_append_drop 4 (bs.drop off)).symm
  have hsplit : bs = bs.take off ++ ((bs.drop off).take 4 ++ (bs.drop off).drop 4) := by
    rw [← h2]; exact h1
  have hlenTake : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen4 : ((bs.drop off).take 4).length = 4 := by rw [heq]; rfl
  have hlenDrop : ((bs.drop off).drop 4).length = bs.length - (off + 4) := by
    rw [List.length_drop, List.length_drop]; omega
  have hsplit' : codeAt base bs =
      (codeAt base (bs.take off) ∗
        (codeAt (base + BitVec.ofNat 64 off) (leBytes32 w) ∗
          codeAt (base + BitVec.ofNat 64 off + BitVec.ofNat 64 4) ((bs.drop off).drop 4))) := by
    calc codeAt base bs
        = codeAt base (bs.take off ++ ((bs.drop off).take 4 ++ (bs.drop off).drop 4)) := by
            rw [← hsplit]
      _ = (codeAt base (bs.take off) ∗
            codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take 4 ++ (bs.drop off).drop 4)) := by
            rw [codeAt_append (by rw [hlenTake, List.length_append, hlen4, hlenDrop]; omega),
              hlenTake]
      _ = (codeAt base (bs.take off) ∗
            (codeAt (base + BitVec.ofNat 64 off) (leBytes32 w) ∗
              codeAt (base + BitVec.ofNat 64 off + BitVec.ofNat 64 4) ((bs.drop off).drop 4))) := by
            rw [codeAt_append (by rw [hlen4, hlenDrop]; omega), hlen4, heq]
  rw [hsplit']
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem valid_with_stdin {inputs : ProcessInputs} (bs : List (BitVec 8))
    (hvalid : inputs.Valid) :
    ({ inputs with stdin := bs } : ProcessInputs).Valid := by
  rcases hvalid with ⟨ha, hi, hf⟩
  refine ⟨?_, hi, ?_⟩
  · cases ha; constructor <;> assumption
  · cases hf; constructor <;> assumption

private theorem catElf_load_extract
    {elfBytes : List (BitVec 8)} {atom : CodeAtom} {pl : LinkPlacement} {img : ElfImage}
    {inputs : ProcessInputs} {stdinChunks : List (List (BitVec 8))} {s0 : State}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0)
    (hplAddr : pl.atomAddr atom.id = entryAddr)
    (hcodeSlice : atom.bytes = (elfBytes.drop 120).take atom.bytes.length)
    (hphdrCheck : ObjLink.phdrMapsFileSlice (elfBytes.take 120) 1 120 entryAddr atom.bytes.length 5 2 = true)
    (hAtomCheck : ObjLink.checkPhdrSliceCodeAtom (elfBytes.take 120) 120 atom pl atom.bytes = true)
    (hdisj : ObjLink.rangesDisjointIn [(entryAddr, atom.bytes.length)] STACK_BASE_MIN = true) :
    let s0' : State :=
      { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
    fullStateWorldInteractiveAt .gib64 s0' ⊢
      |==> (CodeAtomLoaded atom pl ∗
        codeAt entryAddr atom.bytes ∗
        regsOwn (initMachineRegs s0.sp) ∗
        StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat { inputs with stdin := stdinChunks.headD [] }) ∗
        stdinInteractive 0 (stdinChunks.headD []) (stdinChunks.drop 1)
          inputs.stdinKind inputs.stdoutKind inputs.stderrKind 0#3 ∗
        AtomSep.channelTrace [] ∗
        fsEntries .full (initFsState inputs).entries) := by
  intro s0'
  have hvalidI := valid_with_stdin (stdinChunks.headD []) hvalid
  have hprops := loadState_state_props hvalidI hbrk hload
  have hregs : MachineRegs.ofState s0 = initMachineRegs s0.sp := hprops.2.2.2.2.2.2.2.1
  have hfs : s0.fs = initFsState { inputs with stdin := stdinChunks.headD [] } :=
    hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htr : s0.trace = [] := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [fullStateWorldInteractiveAt_eq]
  have hs0'Fs : s0'.fs = { initFsState { inputs with stdin := stdinChunks.headD [] } with
      stdinQueue := stdinChunks.drop 1 } := by
    change { s0.fs with stdinQueue := stdinChunks.drop 1 } = _
    rw [hfs]
  have hs0'Regs : MachineRegs.ofState s0' = initMachineRegs s0.sp := hregs
  have hs0'Tr : stdioChannelTrace s0'.trace = [] := by
    change stdioChannelTrace s0.trace = []
    rw [htr]; rfl
  have hs0'Mem : s0'.mem = s0.mem := rfl
  rw [hs0'Fs, hs0'Regs, hs0'Tr, hs0'Mem]
  have hcodePool : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      memPool s0.mem (addrRangeDom entryAddr atom.bytes.length) := by
    have h1 := memPool_carve_below (m := s0.mem) (bound := STACK_BASE_MIN)
      (by unfold STACK_BASE_MIN; omega) hdisj
    simp only [List.map_cons, List.map_nil, sepBig_cons, sepBig_nil] at h1
    exact Entails.trans h1 (sepConj_elim_left _ _)
  have hcodeBoth : memPool s0.mem (addrRangeDom entryAddr atom.bytes.length) ⊢
      (CodeAtomLoaded atom pl ∗ codeAt entryAddr atom.bytes) := by
    have hrx := memPool_of_phdrMapsFileSlice_rx (ePhnum := 1) hparse hload rfl hcodeSlice hphdrCheck
    have hrealizes : ObjLink.codeAtomRealizesSlice atom pl atom.bytes = true := by
      unfold ObjLink.checkPhdrSliceCodeAtom at hAtomCheck
      simp only [Bool.and_eq_true] at hAtomCheck
      exact hAtomCheck.2
    have hcodeToAtom : codeAt entryAddr atom.bytes ⊢ CodeAtomLoaded atom pl := by
      unfold CodeAtomLoaded
      rw [hplAddr]
      exact Entails.trans (pure_sepConj_intro_left hrealizes (Entails.refl _))
        (sepExists_intro (fun slice => ⌜ObjLink.codeAtomRealizesSlice atom pl slice = true⌝ ∗ codeAt entryAddr slice) atom.bytes)
    rw [hrx]
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact Entails.trans (Entails.of_eq (pers_dup (codeAt entryAddr atom.bytes)))
      (sepConj_mono_left _ hcodeToAtom)
  have hcode : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      (CodeAtomLoaded atom pl ∗ codeAt entryAddr atom.bytes) :=
    Entails.trans hcodePool hcodeBoth
  have hstack := loadState_stack_extract hvalidI hbrk hload
  have hmem : memPool s0.mem (fun _ => true) ⊢
      |==> (CodeAtomLoaded atom pl ∗ codeAt entryAddr atom.bytes ∗
        StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat { inputs with stdin := stdinChunks.headD [] })) := by
    rw [memPool_split_at_bound s0.mem STACK_BASE_MIN]
    refine Entails.trans (sepConj_mono hcode hstack) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    refine Entails.trans (sepConj_mono_right _ (sepConj_elim_left _ _)) ?_
    sep_perm
  have hdrop :
      (stdinInteractive 0 (stdinChunks.headD []) (stdinChunks.drop 1)
          inputs.stdinKind inputs.stdoutKind inputs.stderrKind 0#3 ∗
       AtomSep.channelTrace [] ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       regsOwn (initMachineRegs s0.sp) ∗
       tpidrOwn .full s0'.tpidrEl0 ∗
       brkOwn s0'.brkStart s0'.brk ∗
       physMem s0'.physMemAvail ∗
       fdCredit (countFreeDynamicFds { initFsState { inputs with stdin := stdinChunks.headD [] } with
         stdinQueue := stdinChunks.drop 1 }) ∗
       vaSlotsAt .gib64 (countFreeVaSlotsAt .gib64 s0.mem) ∗
       sigActionsOwn s0'.sigActions ∗
       sigAltStackOwn s0'.sigAltStack ∗
       sigMaskOwn s0'.sigMask ∗
       sigPendingOwn s0'.sigPending ∗
       fsEntries .full (initFsState inputs).entries ∗
       memPool s0.mem (fun _ => true)) ⊢
      (memPool s0.mem (fun _ => true) ∗
        regsOwn (initMachineRegs s0.sp) ∗
        stdinInteractive 0 (stdinChunks.headD []) (stdinChunks.drop 1)
          inputs.stdinKind inputs.stdoutKind inputs.stderrKind 0#3 ∗
        AtomSep.channelTrace [] ∗
        fsEntries .full (initFsState inputs).entries) := by
    sep_frame!
  refine Entails.trans hdrop ?_
  refine Entails.trans (sepConj_mono_left _ hmem) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  sep_perm

/-! ## Proof of Binary A (`catBulkElf`) Refining `catModel` -/

private def catBulkId : AtomId := { unit := "cat_bulk.o", idx := 0 }
private def catBulkAtom : CodeAtom :=
  { id := catBulkId, align := 4, bytes := catBulkBytes, relocs := [] }
private def catBulkPl : LinkPlacement :=
  { atomAddr := fun _ => entryAddr, symAddr := fun _ => 0#64 }

private theorem catBulk_loop_reaches
    (m : InteractiveModel) (bufAddr : BitVec 64)
    (kIn kOut kErr : StdioKind) (entries : FsPath → Option FsEntry)
    (hsig : m.signal = none)
    (hfs : entries = m.fsEntries)
    (hcode : 0#64 = m.exitCode) :
    ∀ (st : List (BitVec 8) × List (List (BitVec 8)) × List StdioChannelEvent × Nat × MachineRegs),
      st.2.2.2.2.sp = bufAddr →
      (catSim st.1 st.2.1).2 = m.unreadStdin →
      (st.2.2.1 ++ (catSim st.1 st.2.1).1).map toChannelEvent = m.channels →
      Reaches (fun _ => False) (catBulkPl.atomAddr catBulkAtom.id + 0x04#64)
        (CodeAtomLoaded catBulkAtom catBulkPl ∗
          codeAt entryAddr catBulkBytes ∗
          stopAllowed (ExitReadyFor m) ∗
          regsOwn st.2.2.2.2 ∗
          ptsToUninit bufAddr 16 ∗
          stdinInteractive st.2.2.2.1 st.1 st.2.1 kIn kOut kErr 0#3 ∗
          AtomSep.channelTrace st.2.2.1 ∗
          fsEntries .full entries)
        (fun _ => ⌜False⌝) := by
  intro st0 hsp0 hunread0 hch0
  let inv : (List (BitVec 8) × List (List (BitVec 8)) × List StdioChannelEvent × Nat × MachineRegs) →
      BitVec 64 → SepProp := fun st pc =>
    ⌜pc = catBulkPl.atomAddr catBulkAtom.id + 0x04#64 ∧ st.2.2.2.2.sp = bufAddr ∧
      (catSim st.1 st.2.1).2 = m.unreadStdin ∧
      (st.2.2.1 ++ (catSim st.1 st.2.1).1).map toChannelEvent = m.channels⌝ ∗
    CodeAtomLoaded catBulkAtom catBulkPl ∗
    codeAt entryAddr catBulkBytes ∗
    stopAllowed (ExitReadyFor m) ∗
    regsOwn st.2.2.2.2 ∗
    ptsToUninit bufAddr 16 ∗
    stdinInteractive st.2.2.2.1 st.1 st.2.1 kIn kOut kErr 0#3 ∗
    AtomSep.channelTrace st.2.2.1 ∗
    fsEntries .full entries
  have hloop := Reaches.loop (onExit := fun _ => False)
    (measure := fun st => catMeasure st.1 st.2.1)
    (inv := inv) (post := fun _ => ⌜False⌝)
    (fun st pc => by
      dsimp only [inv]
      refine Reaches.pure_left fun ⟨hpc, hsp, hunread, hch⟩ => ?_
      subst hpc
      rcases st with ⟨avail, queue, evs, pos, rb⟩
      dsimp only at hsp hunread hch ⊢
      sym_steps
      have hread := Reaches.step_sys_read_stdin_interactive (onExit := fun _ => False)
        (pc := catBulkPl.atomAddr catBulkAtom.id + 0x14#64)
        (rb := { rb with x0 := 0#64, x1 := bufAddr, x2 := 16#64, x8 := SYS_READ })
        (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
        (closed := 0#3) (evs := evs)
        (by decide) rfl rfl (by simp [MAX_RW_COUNT]) (by decide) (by intro h; cases h)
      have hcodeRead : codeAt entryAddr catBulkBytes ⊢
          codeAt (catBulkPl.atomAddr catBulkAtom.id + 0x14#64) (leBytes32 svc0InstrWord) :=
        codeAt_slice_word entryAddr catBulkBytes 0x14 svc0InstrWord (by decide) (by decide) (by decide)
      have hread' := Reaches.frame
        (R := CodeAtomLoaded catBulkAtom catBulkPl ∗ codeAt entryAddr catBulkBytes ∗
          stopAllowed (ExitReadyFor m) ∗ fsEntries .full entries)
        hread
      refine Reaches.bind (Reaches.mono_pre ?_ hread') fun pc' => ?_
      · rw [hsp]
        have hdup : (codeAt entryAddr catBulkBytes) ⊢
            (codeAt (catBulkPl.atomAddr catBulkAtom.id + 0x14#64) (leBytes32 svc0InstrWord) ∗
              codeAt entryAddr catBulkBytes) :=
          Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ hcodeRead)
        refine Entails.trans (by sep_perm : _ ⊢ codeAt entryAddr catBulkBytes ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hdup) ?_
        sep_perm
      · rw [sepConj_assoc]
        refine Reaches.pure_left fun hpc' => ?_
        subst hpc'
        rw [BitVec.add_assoc]
        let res := interactiveReadStep avail queue 16
        let chunk := res.1
        let avail' := res.2.1
        let queue' := res.2.2
        have hchunkLe : chunk.length ≤ 16 := interactiveReadStep_len_le avail queue 16
        sym_branch hzero
        · -- Taken: chunk.length = 0 -> exit_group(0)
          have hnil : chunk = [] := by
            have h0 : (BitVec.ofNat 64 chunk.length).toNat = 0 := by
              rw [beq_iff_eq] at hzero; simpa using congrArg BitVec.toNat hzero
            simp only [BitVec.toNat_ofNat] at h0
            have hlt : chunk.length < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt hlt] at h0
            exact List.eq_nil_of_length_eq_zero h0
          sym_steps
          have hcodeExit : codeAt entryAddr catBulkBytes ⊢
              codeAt (catBulkPl.atomAddr catBulkAtom.id + 0x3c#64) (leBytes32 svc0InstrWord) :=
            codeAt_slice_word entryAddr catBulkBytes 0x3c svc0InstrWord (by decide) (by decide) (by decide)
          have hsim := catSim_eq avail queue
          simp only [res, chunk, hnil, ↓reduceIte] at hsim
          rw [hsim] at hunread hch
          simp only [List.append_nil] at hch ⊢
          have hstop := reaches_stop_exitReadyFor (onExit := fun _ => False)
            (pc := catBulkPl.atomAddr catBulkAtom.id + 0x3c#64) (m := m)
            (rb := { rb with x0 := 0#64, x1 := bufAddr, x2 := 16#64, x8 := SYS_EXIT_GROUP })
            (pos := pos + chunk.length) (avail := avail') (queue := queue') (kIn := kIn) (kOut := kOut) (kErr := kErr)
            (closed := 0#3) (evs := evs) (dq := .full) (entries := entries)
            (post := fun pc' => ⌜False⌝ ∨ₛ ∃ₛ a', ⌜catMeasure a'.1 a'.2.1 < catMeasure avail queue⌝ ∗ inv a' pc')
            (by decide) (Or.inr rfl) ((by decide : (0#64 : BitVec 64) &&& 0xff#64 = 0#64).trans hcode) hsig hfs hunread hch
          refine Reaches.mono_pre ?_ hstop
          refine Entails.trans (by sep_perm : _ ⊢ codeAt entryAddr catBulkBytes ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hcodeExit) ?_
          sep_frame!
        · -- Fallthrough: chunk ≠ [] -> bulk write(1, sp, chunk.length) and loop
          have hne : chunk ≠ [] := by
            intro heq; dsimp only [chunk, res] at heq; rw [heq] at hzero; simp at hzero
          sym_steps
          have hwrite := Reaches.step_sys_write_stdout_channel (onExit := fun _ => False)
            (pc := catBulkPl.atomAddr catBulkAtom.id + 0x2c#64)
            (rb := { rb with x0 := 1#64, x1 := bufAddr, x2 := BitVec.ofNat 64 chunk.length, x8 := SYS_WRITE })
            (dq := .full) (pos := pos + chunk.length) (bs := chunk) (avail := avail') (queue := queue')
            (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := 0#3)
            (evs := evs ++ chunk.map .stdinByte)
            (by decide) rfl rfl
            (by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
            (by simp [MAX_RW_COUNT]; omega) (by decide) (by intro h; exact False.elim (hne h))
          have hcodeWr : codeAt entryAddr catBulkBytes ⊢
              codeAt (catBulkPl.atomAddr catBulkAtom.id + 0x2c#64) (leBytes32 svc0InstrWord) :=
            codeAt_slice_word entryAddr catBulkBytes 0x2c svc0InstrWord (by decide) (by decide) (by decide)
          have hwrite' := Reaches.frame
            (R := CodeAtomLoaded catBulkAtom catBulkPl ∗ codeAt entryAddr catBulkBytes ∗
              stopAllowed (ExitReadyFor m) ∗
              ptsToUninit (bufAddr + BitVec.ofNat 64 chunk.length) (16 - chunk.length) ∗
              fsEntries .full entries)
            hwrite
          refine Reaches.bind (Reaches.mono_pre ?_ hwrite') fun pc'' => ?_
          · have hdup : (codeAt entryAddr catBulkBytes) ⊢
                (codeAt (catBulkPl.atomAddr catBulkAtom.id + 0x2c#64) (leBytes32 svc0InstrWord) ∗
                  codeAt entryAddr catBulkBytes) :=
              Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ hcodeWr)
            refine Entails.trans (by sep_perm : _ ⊢ codeAt entryAddr catBulkBytes ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hdup) ?_
            rw [hsp]
            dsimp only [chunk, res, avail', queue']
            sep_frame!
          · rw [sepConj_assoc]
            refine Reaches.pure_left fun hpc'' => ?_
            subst hpc''
            rw [BitVec.add_assoc]
            sym_step
            refine Reaches.bupd_left (Q :=
              CodeAtomLoaded catBulkAtom catBulkPl ∗ codeAt entryAddr catBulkBytes ∗
              stopAllowed (ExitReadyFor m) ∗
              regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length, x1 := bufAddr, x2 := BitVec.ofNat 64 chunk.length, x8 := SYS_WRITE } ∗
              ptsToUninit bufAddr 16 ∗
              stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr 0#3 ∗
              AtomSep.channelTrace ((evs ++ chunk.map StdioChannelEvent.stdinByte) ++ chunk.map StdioChannelEvent.stdoutByte) ∗
              fsEntries .full entries) ?_ ?_
            · have hmerge := merge_read_buf bufAddr chunk 16 hchunkLe (by decide)
              refine Entails.trans (Q :=
                  ((CodeAtomLoaded catBulkAtom catBulkPl ∗ codeAt entryAddr catBulkBytes ∗
                    stopAllowed (ExitReadyFor m) ∗
                    regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length, x1 := bufAddr, x2 := BitVec.ofNat 64 chunk.length, x8 := SYS_WRITE } ∗
                    stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr 0#3 ∗
                    AtomSep.channelTrace ((evs ++ chunk.map StdioChannelEvent.stdinByte) ++ chunk.map StdioChannelEvent.stdoutByte) ∗
                    fsEntries .full entries) ∗
                   (ptsTo bufAddr .full chunk ∗
                    ptsToUninit (bufAddr + BitVec.ofNat 64 chunk.length) (16 - chunk.length)))) ?_ ?_
              · dsimp only [chunk, res, avail', queue']
                sep_frame!
              · refine Entails.trans (sepConj_mono_right _ hmerge) ?_
                refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
                sep_perm
            · refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
              refine Entails.trans ?_ (sepOr_intro_right _ _)
              refine Entails.trans ?_ (sepExists_intro
                (fun a' => ⌜catMeasure a'.1 a'.2.1 < catMeasure avail queue⌝ ∗ inv a' (catBulkPl.atomAddr catBulkAtom.id + 4#64))
                (avail', queue', (evs ++ chunk.map StdioChannelEvent.stdinByte) ++ chunk.map StdioChannelEvent.stdoutByte,
                  pos + chunk.length,
                  { rb with x0 := BitVec.ofNat 64 chunk.length, x1 := bufAddr, x2 := BitVec.ofNat 64 chunk.length, x8 := SYS_WRITE }))
              have hlt : catMeasure avail' queue' < catMeasure avail queue :=
                interactiveReadStep_measure_lt avail queue 16 hne
              have hsim := catSim_eq avail queue
              simp only [res, chunk, hne, ↓reduceIte] at hsim
              rw [hsim] at hunread hch
              have hch' : (((evs ++ chunk.map StdioChannelEvent.stdinByte) ++ chunk.map StdioChannelEvent.stdoutByte) ++
                  (catSim avail' queue').1).map toChannelEvent = m.channels := by
                simpa [List.append_assoc] using hch
              refine pure_sepConj_intro_left hlt ?_
              refine pure_sepConj_intro_left ⟨rfl, hsp, hunread, hch'⟩ ?_
              exact Entails.refl _)
    st0 (catBulkPl.atomAddr catBulkAtom.id + 0x04#64)
  exact Reaches.mono_pre (pure_sepConj_intro_left ⟨rfl, hsp0, hunread0, hch0⟩ (Entails.refl _)) hloop

private theorem catBulk_refines :
    ElfRefinesInteractive catBulkElf (fun inputs _ => inputs.Valid) catModel Program.pureMem := by
  have hparse : ∃ img, ElfImage.parse catBulkElf = .ok img ∧
      img.WellFormed = true ∧ img.entry = entryAddr ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
    refine ⟨_, rfl, by decide, rfl, by decide⟩
  obtain ⟨img, hparse, hwf, hentry, hbrk⟩ := hparse
  refine elfRefinesInteractive_of_reaches_exit .gib64 hparse fun inputs stdinChunks hvalid => ?_
  have hvalidI := valid_with_stdin (stdinChunks.headD []) hvalid
  have htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := hvalid.2.1.2.1.top_aligned.2
  have hrlim : inputs.init.rlimits = {} := by
    have hr := hvalid.2.1.2.2
    cases h : inputs.init.rlimits with
    | mk a d f => rw [h] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl
  obtain ⟨s0, hload⟩ := loadState_ok_of_valid hwf hbrk hvalidI
  refine ⟨htop, hrlim, s0, hload, ?_⟩
  rw [hentry]
  change Reaches _ (catBulkPl.atomAddr catBulkAtom.id) _ _
  have hprops := loadState_state_props hvalidI hbrk hload
  have hcap : 16 ≤ s0.sp.toNat - execveStackBaseNat { inputs with stdin := stdinChunks.headD [] } := by
    have := hprops.2.2.2.2.2.1; omega
  have hextr := catElf_load_extract (atom := catBulkAtom) (pl := catBulkPl)
    hparse hbrk hvalid hload rfl rfl (by decide) (by decide) (by decide)
  refine Reaches.bupd_left (Q :=
    CodeAtomLoaded catBulkAtom catBulkPl ∗
    codeAt entryAddr catBulkBytes ∗
    stopAllowed (ExitReadyFor (catModel inputs stdinChunks)) ∗
    regsOwn (initMachineRegs s0.sp) ∗
    StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat { inputs with stdin := stdinChunks.headD [] }) ∗
    stdinInteractive 0 (stdinChunks.headD []) (stdinChunks.drop 1)
      inputs.stdinKind inputs.stdoutKind inputs.stderrKind 0#3 ∗
    AtomSep.channelTrace [] ∗
    fsEntries .full (initFsState inputs).entries) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ hextr) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    sep_perm
  · sym_step
    refine Reaches.mono_pre ?_
      (catBulk_loop_reaches (catModel inputs stdinChunks) (s0.sp - 16#64)
        inputs.stdinKind inputs.stdoutKind inputs.stderrKind (initFsState inputs).entries
        rfl rfl rfl
        (stdinChunks.headD [], stdinChunks.drop 1, [], 0, { initMachineRegs s0.sp with sp := s0.sp - 16#64 })
        rfl rfl (by simp [catModel]))
    have hbuf := stackBelow_to_buf (sp := s0.sp) (frameSz := 16) hcap
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ hbuf)))))
    sep_perm

/-! ## Proof of Binary B (`catByteElf`) Refining `catModel` -/

private def catByteId : AtomId := { unit := "cat_byte.o", idx := 0 }
private def catByteAtom : CodeAtom :=
  { id := catByteId, align := 4, bytes := catByteBytes, relocs := [] }
private def catBytePl : LinkPlacement :=
  { atomAddr := fun _ => entryAddr, symAddr := fun _ => 0#64 }

private theorem catByte_inner_loop
    (bufAddr : BitVec 64) (chunk : List (BitVec 8))
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (evs0 : List StdioChannelEvent)
    (hchunkLe : chunk.length ≤ 16) (hne : chunk ≠ [])
    (rb0 : MachineRegs)
    (hx19 : rb0.x19 = BitVec.ofNat 64 chunk.length)
    (hx20 : rb0.x20 = bufAddr) :
    Reaches (fun _ => False) (catBytePl.atomAddr catByteAtom.id + 0x24#64)
      (CodeAtomLoaded catByteAtom catBytePl ∗
        codeAt entryAddr catByteBytes ∗
        regsOwn rb0 ∗
        ptsTo bufAddr .full chunk ∗
        stdinInteractive pos avail queue kIn kOut kErr 0#3 ∗
        AtomSep.channelTrace evs0)
      (fun pc' => ⌜pc' = catBytePl.atomAddr catByteAtom.id + 0x44#64⌝ ∗
        ∃ₛ rb', ⌜rb'.sp = rb0.sp⌝ ∗
          CodeAtomLoaded catByteAtom catBytePl ∗
          codeAt entryAddr catByteBytes ∗
          regsOwn rb' ∗
          ptsTo bufAddr .full chunk ∗
          stdinInteractive pos avail queue kIn kOut kErr 0#3 ∗
          AtomSep.channelTrace (evs0 ++ chunk.map .stdoutByte)) := by
  let inv : (Nat × MachineRegs) → BitVec 64 → SepProp := fun st pc =>
    ⌜pc = catBytePl.atomAddr catByteAtom.id + 0x24#64 ∧ st.1 < chunk.length ∧
      st.2.sp = rb0.sp ∧
      st.2.x19 = BitVec.ofNat 64 (chunk.length - st.1) ∧
      st.2.x20 = bufAddr + BitVec.ofNat 64 st.1⌝ ∗
    CodeAtomLoaded catByteAtom catBytePl ∗
    codeAt entryAddr catByteBytes ∗
    regsOwn st.2 ∗
    ptsTo bufAddr .full chunk ∗
    stdinInteractive pos avail queue kIn kOut kErr 0#3 ∗
    AtomSep.channelTrace (evs0 ++ (chunk.take st.1).map .stdoutByte)
  have hloop := Reaches.loop (onExit := fun _ => False)
    (measure := fun st => chunk.length - st.1)
    (inv := inv)
    (post := fun pc' => ⌜pc' = catBytePl.atomAddr catByteAtom.id + 0x44#64⌝ ∗
      ∃ₛ rb', ⌜rb'.sp = rb0.sp⌝ ∗
        CodeAtomLoaded catByteAtom catBytePl ∗
        codeAt entryAddr catByteBytes ∗
        regsOwn rb' ∗
        ptsTo bufAddr .full chunk ∗
        stdinInteractive pos avail queue kIn kOut kErr 0#3 ∗
        AtomSep.channelTrace (evs0 ++ chunk.map .stdoutByte))
    (fun st pc => by
      dsimp only [inv]
      refine Reaches.pure_left fun ⟨hpc, hlt, hsp, hx19i, hx20i⟩ => ?_
      subst hpc
      rcases st with ⟨i, rb⟩
      dsimp only at hlt hsp hx19i hx20i ⊢
      sym_steps
      have hsplit : ptsTo bufAddr .full chunk =
          (ptsTo bufAddr .full (chunk.take i) ∗
           ptsTo (bufAddr + BitVec.ofNat 64 i) .full [chunk[i]'hlt] ∗
           ptsTo (bufAddr + BitVec.ofNat 64 (i + 1)) .full (chunk.drop (i + 1))) := by
        have hchEq : chunk = chunk.take i ++ ([chunk[i]'hlt] ++ chunk.drop (i + 1)) := by
          rw [← List.append_assoc, ← List.take_succ_eq_append_getElem hlt, List.take_append_drop]
        calc ptsTo bufAddr .full chunk
            = ptsTo bufAddr .full (chunk.take i ++ ([chunk[i]'hlt] ++ chunk.drop (i + 1))) := by
                rw [← hchEq]
          _ = (ptsTo bufAddr .full (chunk.take i) ∗
                ptsTo (bufAddr + BitVec.ofNat 64 i) .full ([chunk[i]'hlt] ++ chunk.drop (i + 1))) := by
                rw [ptsTo_append (by simp; omega), List.length_take_of_le (Nat.le_of_lt hlt)]
          _ = (ptsTo bufAddr .full (chunk.take i) ∗
                ptsTo (bufAddr + BitVec.ofNat 64 i) .full [chunk[i]'hlt] ∗
                ptsTo (bufAddr + BitVec.ofNat 64 (i + 1)) .full (chunk.drop (i + 1))) := by
                rw [ptsTo_append (by simp; omega)]
                simp only [List.length_singleton, BitVec.add_assoc, BitVec.ofNat_add]
      have hwrite := Reaches.step_sys_write_stdout_channel (onExit := fun _ => False)
        (pc := catBytePl.atomAddr catByteAtom.id + 0x34#64)
        (rb := { rb with x0 := 1#64, x1 := bufAddr + BitVec.ofNat 64 i, x2 := 1#64, x8 := SYS_WRITE })
        (dq := .full) (pos := pos) (bs := [chunk[i]'hlt]) (avail := avail) (queue := queue)
        (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := 0#3)
        (evs := evs0 ++ (chunk.take i).map .stdoutByte)
        (by decide) rfl rfl rfl (by simp [MAX_RW_COUNT]) (by decide) (by intro h; cases h)
      have hcodeWr : codeAt entryAddr catByteBytes ⊢
          codeAt (catBytePl.atomAddr catByteAtom.id + 0x34#64) (leBytes32 svc0InstrWord) :=
        codeAt_slice_word entryAddr catByteBytes 0x34 svc0InstrWord (by decide) (by decide) (by decide)
      have hwrite' := Reaches.frame
        (R := CodeAtomLoaded catByteAtom catBytePl ∗ codeAt entryAddr catByteBytes ∗
          ptsTo bufAddr .full (chunk.take i) ∗
          ptsTo (bufAddr + BitVec.ofNat 64 (i + 1)) .full (chunk.drop (i + 1)))
        hwrite
      refine Reaches.bind (Reaches.mono_pre ?_ hwrite') fun pc' => ?_
      · rw [hx20i, hsplit]
        have hdup : (codeAt entryAddr catByteBytes) ⊢
            (codeAt (catBytePl.atomAddr catByteAtom.id + 0x34#64) (leBytes32 svc0InstrWord) ∗
              codeAt entryAddr catByteBytes) :=
          Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ hcodeWr)
        refine Entails.trans (by sep_perm : _ ⊢ codeAt entryAddr catByteBytes ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hdup) ?_
        sep_perm
      · rw [sepConj_assoc]
        refine Reaches.pure_left fun hpc' => ?_
        subst hpc'
        rw [BitVec.add_assoc]
        sym_steps
        have htakeSucc : (evs0 ++ (chunk.take i).map .stdoutByte) ++ [chunk[i]'hlt].map .stdoutByte =
            evs0 ++ (chunk.take (i + 1)).map .stdoutByte := by
          rw [List.append_assoc, ← List.map_append, List.take_succ_eq_append_getElem hlt]
        have hx19next : rb.x19 - 1#64 = BitVec.ofNat 64 (chunk.length - (i + 1)) := by
          rw [hx19i]
          have hsub : chunk.length - i = (chunk.length - (i + 1)) + 1 := by omega
          rw [hsub, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _
        have hx20next : rb.x20 + 1#64 = bufAddr + BitVec.ofNat 64 (i + 1) := by
          rw [hx20i, BitVec.add_assoc, BitVec.ofNat_add]
        sym_branch hnz
        · have hlt' : i + 1 < chunk.length := by
            cases Nat.lt_or_ge (i + 1) chunk.length with
            | inl h => exact h
            | inr hge =>
              have h0 : chunk.length - (i + 1) = 0 := by omega
              rw [hx19next, h0] at hnz
              simp at hnz
          refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
          refine Entails.trans ?_ (sepOr_intro_right _ _)
          refine Entails.trans ?_ (sepExists_intro _ (i + 1, { rb with x0 := 1#64, x1 := bufAddr + BitVec.ofNat 64 i, x2 := 1#64, x8 := SYS_WRITE, x19 := rb.x19 - 1#64, x20 := rb.x20 + 1#64 }))
          refine pure_sepConj_intro_left (by omega) ?_
          refine pure_sepConj_intro_left ⟨rfl, hlt', hsp, hx19next, hx20next⟩ ?_
          rw [htakeSucc, hsplit]
          sep_perm
        · have heq : i + 1 = chunk.length := by
            rw [hx19next] at hnz
            have h0 : (BitVec.ofNat 64 (chunk.length - (i + 1))).toNat = 0 := by
              have hb : BitVec.ofNat 64 (chunk.length - (i + 1)) = 0#64 := by
                simpa using hnz
              simpa using congrArg BitVec.toNat hb
            simp only [BitVec.toNat_ofNat] at h0
            have hlt64 : chunk.length - (i + 1) < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt hlt64] at h0
            omega
          refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
          refine Entails.trans ?_ (sepOr_intro_left _ _)
          refine pure_sepConj_intro_left rfl ?_
          refine Entails.trans ?_ (sepExists_intro _ ({ rb with x0 := 1#64, x1 := bufAddr + BitVec.ofNat 64 i, x2 := 1#64, x8 := SYS_WRITE, x19 := rb.x19 - 1#64, x20 := rb.x20 + 1#64 }))
          refine pure_sepConj_intro_left hsp ?_
          rw [hsplit, htakeSucc, heq, List.take_length]
          dsimp only
          sep_frame!)
    (0, rb0) (catBytePl.atomAddr catByteAtom.id + 0x24#64)
  have hpos : 0 < chunk.length := List.length_pos_iff.mpr hne
  refine Reaches.mono_pre ?_ hloop
  refine pure_sepConj_intro_left ⟨rfl, hpos, rfl, by simpa using hx19, by simpa using hx20⟩ ?_
  simp only [List.take_zero, List.map_nil, List.append_nil]
  exact Entails.refl _

private theorem catByte_loop_reaches
    (m : InteractiveModel) (bufAddr : BitVec 64)
    (kIn kOut kErr : StdioKind) (entries : FsPath → Option FsEntry)
    (hsig : m.signal = none)
    (hfs : entries = m.fsEntries)
    (hcode : 0#64 = m.exitCode) :
    ∀ (st : List (BitVec 8) × List (List (BitVec 8)) × List StdioChannelEvent × Nat × MachineRegs),
      st.2.2.2.2.sp = bufAddr →
      (catSim st.1 st.2.1).2 = m.unreadStdin →
      (st.2.2.1 ++ (catSim st.1 st.2.1).1).map toChannelEvent = m.channels →
      Reaches (fun _ => False) (catBytePl.atomAddr catByteAtom.id + 0x04#64)
        (CodeAtomLoaded catByteAtom catBytePl ∗
          codeAt entryAddr catByteBytes ∗
          stopAllowed (ExitReadyFor m) ∗
          regsOwn st.2.2.2.2 ∗
          ptsToUninit bufAddr 16 ∗
          stdinInteractive st.2.2.2.1 st.1 st.2.1 kIn kOut kErr 0#3 ∗
          AtomSep.channelTrace st.2.2.1 ∗
          fsEntries .full entries)
        (fun _ => ⌜False⌝) := by
  intro st0 hsp0 hunread0 hch0
  let inv : (List (BitVec 8) × List (List (BitVec 8)) × List StdioChannelEvent × Nat × MachineRegs) →
      BitVec 64 → SepProp := fun st pc =>
    ⌜pc = catBytePl.atomAddr catByteAtom.id + 0x04#64 ∧ st.2.2.2.2.sp = bufAddr ∧
      (catSim st.1 st.2.1).2 = m.unreadStdin ∧
      (st.2.2.1 ++ (catSim st.1 st.2.1).1).map toChannelEvent = m.channels⌝ ∗
    CodeAtomLoaded catByteAtom catBytePl ∗
    codeAt entryAddr catByteBytes ∗
    stopAllowed (ExitReadyFor m) ∗
    regsOwn st.2.2.2.2 ∗
    ptsToUninit bufAddr 16 ∗
    stdinInteractive st.2.2.2.1 st.1 st.2.1 kIn kOut kErr 0#3 ∗
    AtomSep.channelTrace st.2.2.1 ∗
    fsEntries .full entries
  have hloop := Reaches.loop (onExit := fun _ => False)
    (measure := fun st => catMeasure st.1 st.2.1)
    (inv := inv) (post := fun _ => ⌜False⌝)
    (fun st pc => by
      dsimp only [inv]
      refine Reaches.pure_left fun ⟨hpc, hsp, hunread, hch⟩ => ?_
      subst hpc
      rcases st with ⟨avail, queue, evs, pos, rb⟩
      dsimp only at hsp hunread hch ⊢
      sym_steps
      have hread := Reaches.step_sys_read_stdin_interactive (onExit := fun _ => False)
        (pc := catBytePl.atomAddr catByteAtom.id + 0x14#64)
        (rb := { rb with x0 := 0#64, x1 := bufAddr, x2 := 16#64, x8 := SYS_READ })
        (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
        (closed := 0#3) (evs := evs)
        (by decide) rfl rfl (by simp [MAX_RW_COUNT]) (by decide) (by intro h; cases h)
      have hcodeRead : codeAt entryAddr catByteBytes ⊢
          codeAt (catBytePl.atomAddr catByteAtom.id + 0x14#64) (leBytes32 svc0InstrWord) :=
        codeAt_slice_word entryAddr catByteBytes 0x14 svc0InstrWord (by decide) (by decide) (by decide)
      have hread' := Reaches.frame
        (R := CodeAtomLoaded catByteAtom catBytePl ∗ codeAt entryAddr catByteBytes ∗
          stopAllowed (ExitReadyFor m) ∗ fsEntries .full entries)
        hread
      refine Reaches.bind (Reaches.mono_pre ?_ hread') fun pc' => ?_
      · rw [hsp]
        have hdup : (codeAt entryAddr catByteBytes) ⊢
            (codeAt (catBytePl.atomAddr catByteAtom.id + 0x14#64) (leBytes32 svc0InstrWord) ∗
              codeAt entryAddr catByteBytes) :=
          Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ hcodeRead)
        refine Entails.trans (by sep_perm : _ ⊢ codeAt entryAddr catByteBytes ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hdup) ?_
        sep_perm
      · rw [sepConj_assoc]
        refine Reaches.pure_left fun hpc' => ?_
        subst hpc'
        rw [BitVec.add_assoc]
        let res := interactiveReadStep avail queue 16
        let chunk := res.1
        let avail' := res.2.1
        let queue' := res.2.2
        have hchunkLe : chunk.length ≤ 16 := interactiveReadStep_len_le avail queue 16
        sym_branch hzero
        · -- Taken: EOF -> SYS_exit(0) (nr = 93)
          have hnil : chunk = [] := by
            have h0 : (BitVec.ofNat 64 chunk.length).toNat = 0 := by
              rw [beq_iff_eq] at hzero; simpa using congrArg BitVec.toNat hzero
            simp only [BitVec.toNat_ofNat] at h0
            have hlt : chunk.length < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt hlt] at h0
            exact List.eq_nil_of_length_eq_zero h0
          sym_steps
          have hcodeExit : codeAt entryAddr catByteBytes ⊢
              codeAt (catBytePl.atomAddr catByteAtom.id + 0x50#64) (leBytes32 svc0InstrWord) :=
            codeAt_slice_word entryAddr catByteBytes 0x50 svc0InstrWord (by decide) (by decide) (by decide)
          have hsim := catSim_eq avail queue
          simp only [res, chunk, hnil, ↓reduceIte] at hsim
          rw [hsim] at hunread hch
          simp only [List.append_nil] at hch ⊢
          have hstop := reaches_stop_exitReadyFor (onExit := fun _ => False)
            (pc := catBytePl.atomAddr catByteAtom.id + 0x50#64) (m := m)
            (rb := { rb with x0 := 0#64, x1 := bufAddr, x2 := 16#64, x8 := SYS_EXIT })
            (pos := pos + chunk.length) (avail := avail') (queue := queue') (kIn := kIn) (kOut := kOut) (kErr := kErr)
            (closed := 0#3) (evs := evs) (dq := .full) (entries := entries)
            (post := fun pc' => ⌜False⌝ ∨ₛ ∃ₛ a', ⌜catMeasure a'.1 a'.2.1 < catMeasure avail queue⌝ ∗ inv a' pc')
            (by decide) (Or.inl rfl) ((by decide : (0#64 : BitVec 64) &&& 0xff#64 = 0#64).trans hcode) hsig hfs hunread hch
          refine Reaches.mono_pre ?_ hstop
          refine Entails.trans (by sep_perm : _ ⊢ codeAt entryAddr catByteBytes ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hcodeExit) ?_
          sep_frame!
        · -- Fallthrough: chunk ≠ [] -> mov x19, x0; mov x20, sp; inner byte-write loop; b outer
          have hne : chunk ≠ [] := by
            intro heq; dsimp only [chunk, res] at heq; rw [heq] at hzero; simp at hzero
          sym_step
          sym_step
          have hinner := catByte_inner_loop bufAddr chunk (pos + chunk.length) avail' queue' kIn kOut kErr
            (evs ++ chunk.map .stdinByte) hchunkLe hne
            ({ rb with x0 := BitVec.ofNat 64 chunk.length, x1 := bufAddr, x2 := 16#64, x8 := SYS_READ, x19 := BitVec.ofNat 64 chunk.length, x20 := bufAddr })
            rfl rfl
          have hinner' := Reaches.frame
            (R := stopAllowed (ExitReadyFor m) ∗
              ptsToUninit (bufAddr + BitVec.ofNat 64 chunk.length) (16 - chunk.length) ∗
              fsEntries .full entries)
            hinner
          refine Reaches.bind (Reaches.mono_pre ?_ hinner') fun pc'' => ?_
          · rw [hsp]
            dsimp only [chunk, res, avail', queue']
            sep_frame!
          · rw [sepConj_assoc]
            refine Reaches.pure_left fun hpc'' => ?_
            subst hpc''
            rw [sepExists_sepConj_left]
            refine Reaches.exists_left fun rb' => ?_
            rw [sepConj_assoc]
            refine Reaches.pure_left fun hsp' => ?_
            sym_step
            refine Reaches.bupd_left (Q :=
              CodeAtomLoaded catByteAtom catBytePl ∗ codeAt entryAddr catByteBytes ∗
              stopAllowed (ExitReadyFor m) ∗
              regsOwn rb' ∗ ptsToUninit bufAddr 16 ∗
              stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr 0#3 ∗
              AtomSep.channelTrace ((evs ++ chunk.map StdioChannelEvent.stdinByte) ++ chunk.map StdioChannelEvent.stdoutByte) ∗
              fsEntries .full entries) ?_ ?_
            · have hmerge := merge_read_buf bufAddr chunk 16 hchunkLe (by decide)
              refine Entails.trans (Q :=
                  ((CodeAtomLoaded catByteAtom catBytePl ∗ codeAt entryAddr catByteBytes ∗
                    stopAllowed (ExitReadyFor m) ∗
                    regsOwn rb' ∗
                    stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr 0#3 ∗
                    AtomSep.channelTrace ((evs ++ chunk.map StdioChannelEvent.stdinByte) ++ chunk.map StdioChannelEvent.stdoutByte) ∗
                    fsEntries .full entries) ∗
                   (ptsTo bufAddr .full chunk ∗
                    ptsToUninit (bufAddr + BitVec.ofNat 64 chunk.length) (16 - chunk.length)))) ?_ ?_
              · dsimp only [chunk, res, avail', queue']
                sep_frame!
              · refine Entails.trans (sepConj_mono_right _ hmerge) ?_
                refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
                sep_perm
            · refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
              refine Entails.trans ?_ (sepOr_intro_right _ _)
              refine Entails.trans ?_ (sepExists_intro
                (fun a' => ⌜catMeasure a'.1 a'.2.1 < catMeasure avail queue⌝ ∗ inv a' (catBytePl.atomAddr catByteAtom.id + 4#64))
                (avail', queue', (evs ++ chunk.map StdioChannelEvent.stdinByte) ++ chunk.map StdioChannelEvent.stdoutByte, pos + chunk.length, rb'))
              have hlt : catMeasure avail' queue' < catMeasure avail queue :=
                interactiveReadStep_measure_lt avail queue 16 hne
              have hsim := catSim_eq avail queue
              simp only [res, chunk, hne, ↓reduceIte] at hsim
              rw [hsim] at hunread hch
              have hch' : (((evs ++ chunk.map StdioChannelEvent.stdinByte) ++ chunk.map StdioChannelEvent.stdoutByte) ++
                  (catSim avail' queue').1).map toChannelEvent = m.channels := by
                simpa [List.append_assoc] using hch
              refine pure_sepConj_intro_left hlt ?_
              refine pure_sepConj_intro_left ⟨rfl, hsp'.trans hsp, hunread, hch'⟩ ?_
              exact Entails.refl _)
    st0 (catBytePl.atomAddr catByteAtom.id + 0x04#64)
  exact Reaches.mono_pre (pure_sepConj_intro_left ⟨rfl, hsp0, hunread0, hch0⟩ (Entails.refl _)) hloop

private theorem catByte_refines :
    ElfRefinesInteractive catByteElf (fun inputs _ => inputs.Valid) catModel Program.pureMem := by
  have hparse : ∃ img, ElfImage.parse catByteElf = .ok img ∧
      img.WellFormed = true ∧ img.entry = entryAddr ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
    refine ⟨_, rfl, by decide, rfl, by decide⟩
  obtain ⟨img, hparse, hwf, hentry, hbrk⟩ := hparse
  refine elfRefinesInteractive_of_reaches_exit .gib64 hparse fun inputs stdinChunks hvalid => ?_
  have hvalidI := valid_with_stdin (stdinChunks.headD []) hvalid
  have htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := hvalid.2.1.2.1.top_aligned.2
  have hrlim : inputs.init.rlimits = {} := by
    have hr := hvalid.2.1.2.2
    cases h : inputs.init.rlimits with
    | mk a d f => rw [h] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl
  obtain ⟨s0, hload⟩ := loadState_ok_of_valid hwf hbrk hvalidI
  refine ⟨htop, hrlim, s0, hload, ?_⟩
  rw [hentry]
  change Reaches _ (catBytePl.atomAddr catByteAtom.id) _ _
  have hprops := loadState_state_props hvalidI hbrk hload
  have hcap : 32 ≤ s0.sp.toNat - execveStackBaseNat { inputs with stdin := stdinChunks.headD [] } := by
    have := hprops.2.2.2.2.2.1; omega
  have hextr := catElf_load_extract (atom := catByteAtom) (pl := catBytePl)
    hparse hbrk hvalid hload rfl rfl (by decide) (by decide) (by decide)
  refine Reaches.bupd_left (Q :=
    CodeAtomLoaded catByteAtom catBytePl ∗
    codeAt entryAddr catByteBytes ∗
    stopAllowed (ExitReadyFor (catModel inputs stdinChunks)) ∗
    regsOwn (initMachineRegs s0.sp) ∗
    StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat { inputs with stdin := stdinChunks.headD [] }) ∗
    stdinInteractive 0 (stdinChunks.headD []) (stdinChunks.drop 1)
      inputs.stdinKind inputs.stdoutKind inputs.stderrKind 0#3 ∗
    AtomSep.channelTrace [] ∗
    fsEntries .full (initFsState inputs).entries) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ hextr) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    sep_perm
  · sym_step
    have hbuf32 := stackBelow_to_buf (sp := s0.sp) (frameSz := 32) hcap
    have hbuf16 : ptsToUninit (s0.sp - 32#64) 32 ⊢ ptsToUninit (s0.sp - 32#64) 16 := by
      have hsp16 : (32 : Nat) = 16 + 16 := rfl
      rw [hsp16, ptsToUninit_split _ _ _ (by decide)]
      exact sepConj_elim_left _ _
    refine Reaches.mono_pre ?_
      (catByte_loop_reaches (catModel inputs stdinChunks) (s0.sp - 32#64)
        inputs.stdinKind inputs.stdoutKind inputs.stderrKind (initFsState inputs).entries
        rfl rfl rfl
        (stdinChunks.headD [], stdinChunks.drop 1, [], 0, { initMachineRegs s0.sp with sp := s0.sp - 32#64 })
        rfl rfl (by simp [catModel]))
    have hbuf := Entails.trans hbuf32 hbuf16
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ hbuf)))))
    sep_perm

/-! ## Headline End-to-End Interactive Equivalence Theorem (`0 sorry`) -/

/-- Bulk-write streaming `cat` (`catBulkElf`, 16B stack, bulk `write`, `SYS_exit_group`) and
    byte-by-byte streaming `cat` (`catByteElf`, 32B stack, inner byte `write` loop, `SYS_exit`)
    are interactively observationally equivalent under `Equivalence.ElfInteractiveEquiv` for every
    valid Linux `execve(2)` input and every interactive `stdinChunks` arrival schedule. -/
public theorem catBulk_catByte_interactive_equiv :
    ElfInteractiveEquiv catBulkElf catByteElf (fun inputs _ => inputs.Valid) Program.pureMem :=
  elfInteractiveEquiv_of_refines catBulk_refines catByte_refines

end Equivalence.Testing.InteractiveCatEquiv
