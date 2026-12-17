/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Proofs.HybridV4Sync
public import ProofLib.Process.ElfInit

import ProofLib.Process.Brk

/-!
# `Equivalence.Testing.PilotElfKit`: Minimal Static AArch64 ELF64 Builder & Stepping Helpers

- **Layer / Role**: `Equivalence` validation testing (`Role::Test`, `0` TCB).
- **Purpose & Key Exports**:
  - `mkPilotElf`: constructs a valid minimal static AArch64 `ET_EXEC` ELF64 binary with:
    - RX segment at `[0x400000, 0x401000)` containing `codeWords` starting at `entry = 0x400100`;
    - RW BSS scratch page at `[0x410000, 0x411000)` (`brkStart = 0x411000`).
  - `loadState_cell_lt_stackBase`: proves `s0.mem.cells a = Snapshot.loadCellAt img.segments a`
    for all `a.toNat < STACK_BASE_MIN`, decoupling code/scratch reads from `inputs`.
  - Concrete single-step `Program.pureMem` characterization lemmas (`step_pure_iff`,
    `step_write_stdout_iff`, `step_exitGroup_iff`, `step_getrandom1_iff`, `step_brk_grow_iff`)
    used by `Equivalence.Testing.HybridNondetPilot`.
-/

set_option autoImplicit false

namespace Equivalence.Testing

open Arm64 Arm64.Process AsmCore AtomSep AtomSep.Process Equivalence Equivalence.Proofs

/-! ## 1. Minimal Static AArch64 `ET_EXEC` ELF64 Builder -/

@[expose] public def pilotCodeBase : BitVec 64 := 0x400000#64
@[expose] public def pilotEntry    : BitVec 64 := 0x400100#64
@[expose] public def pilotBufAddr  : BitVec 64 := 0x410000#64
@[expose] public def pilotBrkStart : BitVec 64 := 0x411000#64

@[expose] public def le16 (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (n % 256), BitVec.ofNat 8 ((n / 256) % 256)]

@[expose] public def le32 (n : Nat) : List (BitVec 8) :=
  le16 (n % 65536) ++ le16 (n / 65536)

@[expose] public def le64 (n : Nat) : List (BitVec 8) :=
  le32 (n % 4294967296) ++ le32 (n / 4294967296)

/-- Build a minimal static AArch64 `ET_EXEC` ELF64 binary containing `codeWords` at `0x400100`
    (RX `[0x400000, 0x401000)`) and a zero-initialized RW scratch page `[0x410000, 0x411000)`. -/
@[expose] public def mkPilotElf (codeWords : List (BitVec 32)) : List (BitVec 8) :=
  let codeBytes := codeWords.flatMap AsmCore.leBytes32
  let rxFileSz := 0x100 + codeBytes.length
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8] ++ List.replicate 9 0#8 ++
    le16 2 ++ le16 183 ++ le32 1 ++
    le64 pilotEntry.toNat ++ le64 64 ++ le64 0 ++
    le32 0 ++ le16 64 ++ le16 56 ++ le16 2 ++ le16 0 ++ le16 0 ++ le16 0
  let phRx : List (BitVec 8) :=
    le32 1 ++ le32 5 ++
    le64 0 ++ le64 pilotCodeBase.toNat ++ le64 pilotCodeBase.toNat ++
    le64 rxFileSz ++ le64 rxFileSz ++ le64 0x1000
  let phRw : List (BitVec 8) :=
    le32 1 ++ le32 6 ++
    le64 0 ++ le64 pilotBufAddr.toNat ++ le64 pilotBufAddr.toNat ++
    le64 0 ++ le64 0x1000 ++ le64 0x1000
  let pad := List.replicate (0x100 - 64 - 56 - 56) 0#8
  ehdr ++ phRx ++ phRw ++ pad ++ codeBytes

/-! ## 2. Exact AArch64 Instruction Word Constructors (Verified via `Arm64.decode`) -/

@[expose] public def wSvc0 : BitVec 32 := 0xd4000001#32
@[expose] public def wRet  : BitVec 32 := 0xd65f03c0#32

@[expose] public def wMovzX (rd : Nat) (imm16 : Nat) (hw : Nat := 0) : BitVec 32 :=
  0xd2800000#32 ||| BitVec.ofNat 32 ((hw % 4) * 2097152 + (imm16 % 65536) * 32 + (rd % 32))

@[expose] public def wLdrb (rt rn : Nat) (imm12 : Nat := 0) : BitVec 32 :=
  0x39400000#32 ||| BitVec.ofNat 32 ((imm12 % 4096) * 1024 + (rn % 32) * 32 + (rt % 32))

@[expose] public def wStrb (rt rn : Nat) (imm12 : Nat := 0) : BitVec 32 :=
  0x39000000#32 ||| BitVec.ofNat 32 ((imm12 % 4096) * 1024 + (rn % 32) * 32 + (rt % 32))

@[expose] public def wAndX0_1 : BitVec 32 := 0x92400000#32
@[expose] public def wAddXImm (rd rn imm12 : Nat) : BitVec 32 :=
  0x91000000#32 ||| BitVec.ofNat 32 ((imm12 % 4096) * 1024 + (rn % 32) * 32 + (rd % 32))

@[expose] public def wAddXImmShift12 (rd rn imm12 : Nat) : BitVec 32 :=
  0x91400000#32 ||| BitVec.ofNat 32 ((imm12 % 4096) * 1024 + (rn % 32) * 32 + (rd % 32))

@[expose] public def wB (deltaInsns : Int) : BitVec 32 :=
  let imm26 : Nat := (deltaInsns.emod (2 ^ 26 : Int)).toNat
  0x14000000#32 ||| BitVec.ofNat 32 imm26

/-! ## 3. Generic `loadState` Lower-Memory Invariance -/

private theorem except_ite_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {m : Except String α} {v : α} (h : (if c then Except.error e else m) = .ok v) :
    ¬ c ∧ m = .ok v := by
  split at h
  · cases h
  · exact ⟨‹_›, h⟩

private theorem except_bind_ok_local {α β : Type} {m : Except String α} {f : α → Except String β}
    {v : β} (h : (m >>= f) = .ok v) : ∃ a, m = .ok a ∧ f a = .ok v := by
  cases hm : m with
  | error _ => rw [hm] at h; cases h
  | ok a => rw [hm] at h; exact ⟨a, rfl, h⟩

private theorem loadCellAt_append_of_out {regs ys : List Snapshot.Region} {a : BitVec 64}
    (hys : ∀ r ∈ ys, r.bytes.length ≤ (a - r.start).toNat) :
    Snapshot.loadCellAt (regs ++ ys) a = Snapshot.loadCellAt regs a := by
  unfold Snapshot.loadCellAt
  rw [List.findSome?_append]
  suffices hnone : List.findSome? _ ys = none by
    rw [hnone]; cases List.findSome? _ regs <;> rfl
  rw [List.findSome?_eq_none_iff]
  intro r hr
  have hge := hys r hr
  dsimp only
  split
  · omega
  · rfl

/-- For any valid `inputs` and `img.brkStart ≤ STACK_BASE_MIN`, every memory cell strictly below
    `STACK_BASE_MIN` in `img.loadState inputs` equals `Snapshot.loadCellAt img.segments a`
    (independent of `argv`, `envp`, `stdin`, `files`, and `physMemAvail`). -/
public theorem loadState_cell_lt_stackBase {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0)
    {a : BitVec 64} (ha : a.toNat < STACK_BASE_MIN) :
    s0.mem.cells a = Snapshot.loadCellAt img.segments a := by
  have hb := execve_nat_bounds hvalid
  have hbld_ok := buildInitialStack_eq_ok (img := img) hvalid (by omega)
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨_, hload⟩ := except_ite_ok hload
  obtain ⟨_, hload⟩ := except_ite_ok hload
  obtain ⟨_, hload⟩ := except_ite_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := except_bind_ok_local hload
  rw [hbld_ok] at hbld
  injection hbld with hpair
  injection hpair with hsp hreg
  subst hsp hreg
  obtain ⟨_, hok⟩ := except_ite_ok hok
  obtain ⟨_, hok⟩ := except_ite_ok hok
  have hrlim_as : inputs.init.rlimits.rlimAs = none := by
    rw [rlimits_eq_default_of_valid hvalid]
  simp only [hrlim_as, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hok
  injection hok with hs0
  subst hs0
  dsimp only [Mem.mapZero]
  have hBaseGe : STACK_BASE_MIN ≤ (execveStackBase inputs).toNat := by
    dsimp only [execveStackBase, ElfInitCore.execveStackBase,
      execveStackBaseNat, ElfInitCore.execveStackBaseNat]
    rw [BitVec.toNat_ofNat]
    have hlt : inputs.init.stackTop.toNat - inputs.init.stackSize < 2 ^ 64 := by
      have := inputs.init.stackTop.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  have hDiffGe : inputs.init.stackSize ≤ (a - execveStackBase inputs).toNat := by
    rw [BitVec.toNat_sub]
    have hSzLt : inputs.init.stackSize < 2 ^ 64 := by
      have := inputs.init.stackTop.isLt; omega
    have hTopLt : inputs.init.stackTop.toNat < 2 ^ 64 := inputs.init.stackTop.isLt
    omega
  have hDec : decide ((a - BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize)).toNat <
      inputs.init.stackSize) = false := by
    simp only [decide_eq_false_iff_not]
    exact Nat.not_lt.mpr hDiffGe
  simp only [hDec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine loadCellAt_append_of_out ?_
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  have hSpNat : (execveInitialSp inputs).toNat =
      execveInfoBaseNat inputs - execveTableBytesLen inputs := by
    dsimp only [execveInitialSp, ElfInitCore.execveInitialSpFor,
      execveInitialSpNat, ElfInitCore.execveInitialSpNatFor]
    rw [BitVec.toNat_ofNat]
    have hSpLt : execveInfoBaseNat inputs - execveTableBytesLen inputs < 2 ^ 64 := by
      have := inputs.init.stackTop.isLt
      dsimp only [execveInfoBaseNat, ElfInitCore.execveInfoBaseNatFor] at *
      omega
    exact Nat.mod_eq_of_lt hSpLt
  have hLen := length_execveFrameBytes img.phdrVaddr img.phent img.phnum img.entry hvalid.2.1.1.random16
  rw [hLen, BitVec.toNat_sub, hSpNat]
  have hTopLt : inputs.init.stackTop.toNat < 2 ^ 64 := inputs.init.stackTop.isLt
  dsimp only [execveInfoBaseNat, ElfInitCore.execveInfoBaseNatFor] at *
  omega

/-- Extract `s0.os.rlimits = {}` from `img.loadState inputs = .ok s0` under `inputs.Valid`. -/
public theorem pilot_load_rlimits {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hload : img.loadState inputs = .ok s0) :
    s0.os.rlimits = {} := by
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨_, hload⟩ := except_ite_ok hload
  obtain ⟨_, hload⟩ := except_ite_ok hload
  obtain ⟨_, hload⟩ := except_ite_ok hload
  obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok_local hload
  obtain ⟨_, hok⟩ := except_ite_ok hok
  obtain ⟨_, hok⟩ := except_ite_ok hok
  injection hok with hs0
  rw [← hs0]
  exact rlimits_eq_default_of_valid hvalid

/-- Convenience wrapper proving `img.loadState inputs` succeeds and provides `loadState_state_props`,
    lower-memory agreement, and unmapped `brk` gap in one call. -/
public theorem pilot_load_ok {img : ElfImage} {inputs : ProcessInputs}
    (hwf : img.WellFormed = true) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid) :
    ∃ s0, img.loadState inputs = .ok s0 ∧
      s0.status = .Running ∧
      s0.pc = img.entry ∧
      s0.brkStart = img.brkStart ∧
      s0.brk = img.brkStart ∧
      s0.physMemAvail = inputs.init.physMemAvail ∧
      s0.fs = initFsState inputs ∧
      s0.trace = [] ∧
      (∀ a : BitVec 64, a.toNat < STACK_BASE_MIN →
        s0.mem.cells a = Snapshot.loadCellAt img.segments a) ∧
      (∀ a : BitVec 64, img.brkStart.toNat ≤ a.toNat → a.toNat < STACK_BASE_MIN →
        s0.mem.perm a = none) := by
  obtain ⟨s0, hload⟩ := loadState_ok_of_valid hwf hbrk hvalid
  have hp := loadState_state_props hvalid hbrk hload
  have hgap := loadState_unmapped_brk_gap hvalid hbrk hload
  exact ⟨s0, hload, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun a ha => loadState_cell_lt_stackBase hvalid hbrk hload ha, hgap⟩

/-! ## 4. Crisp Single-Step Characterizations under `Program.pureMem` -/

/-- Exact step characterization for a non-`SVC #0` instruction fetched at `s.pc`. -/
public theorem step_pure_iff {s s' : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hnotSvc : inst ≠ .system false 0#16) :
    Step Program.pureMem s s' ↔ s' = execInstPure inst s := by
  constructor
  · intro hStep
    cases hStep with
    | exec _ hF _ =>
        rw [hfetch] at hF; injection hF with hi; subst hi; rfl
    | exec_svc _ hF _ =>
        rw [hfetch] at hF; injection hF with hi; exact absurd hi hnotSvc
    | halt_unmapped _ hF =>
        rw [hfetch] at hF; cases hF
  · intro hEq
    subst hEq
    exact Step.exec hrun hfetch hnotSvc

private theorem step_pureMem_svc_iff_local {s s' : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16)) :
    Step Program.pureMem s s' ↔ evalSvcRel Syscall.standard s s' := by
  constructor
  · intro hStep
    cases hStep with
    | exec _ hF hne => rw [hfetch] at hF; injection hF with hi; exact absurd hi.symm hne
    | exec_svc _ _ hRel => exact hRel
    | halt_unmapped _ hF => rw [hfetch] at hF; cases hF
  · intro hRel
    exact Step.exec_svc hrun hfetch hRel

private theorem find_exitGroup :
    Syscall.standardTable.find? (·.1 == SYS_EXIT_GROUP) = some (SYS_EXIT_GROUP, SvcRel.ofFn Arm64.execExit) := rfl

private theorem find_write :
    Syscall.standardTable.find? (·.1 == SYS_WRITE) = some (SYS_WRITE, SvcRel.ofFn Arm64.execWrite) := rfl

private theorem find_getrandom :
    Syscall.standardTable.find? (·.1 == SYS_GETRANDOM) = some (SYS_GETRANDOM, Arm64.execGetrandomRel) := rfl

private theorem find_brk :
    Syscall.standardTable.find? (·.1 == SYS_BRK) = some (SYS_BRK, SvcRel.ofFn Arm64.execBrk) := rfl

/-- Exact step characterization for `SVC #0` with `x8 = SYS_EXIT_GROUP` (`94`). -/
public theorem step_exitGroup_iff {s s' : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hx8 : s.readReg64 Reg.x8 = SYS_EXIT_GROUP) :
    Step Program.pureMem s s' ↔
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧
        s' = { wrapSvcState s
          (applySyscallResult s
            (AsmCore.SyscallResult.halt s.mem s.os (.Exited (s.readReg64 Reg.x0 &&& 0xff#64)))) with
          sve := sve' } := by
  rw [step_pureMem_svc_iff_local hrun hfetch]
  unfold evalSvcRel Syscall.standard Arm64.Syscall.dispatch
  rw [hx8, find_exitGroup]
  simp only [SvcRel.ofFn, Arm64.execExit, AsmCore.execExit]
  exact ⟨fun ⟨_, sve', h1, hvl, h2⟩ => ⟨sve', hvl, h1 ▸ h2⟩,
    fun ⟨sve', hvl, h⟩ => ⟨_, sve', rfl, hvl, h⟩⟩

/-- Combined invariant that `stdout` (`fd 1`) is open and holds a writable `.stdio` descriptor. -/
@[expose] public def StdoutOpen (fs : FsState) : Prop :=
  fs.isStdioClosed 1#64 = false ∧
  ∃ d : FdEntry, fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true

public theorem stdoutOpen_initFsState (inputs : ProcessInputs) :
    StdoutOpen (initFsState inputs) :=
  ⟨by simp [initFsState, FsState.isStdioClosed],
   ⟨{ path := "", accMode := .wronly, offset := 0, kind := .stdio },
    by simp [initFsState, FsState.setFd], rfl, rfl⟩⟩

/-- Exact step characterization for `SVC #0` with `x8 = SYS_WRITE` (`64`), `x0 = 1` (stdout),
    non-empty readable buffer `[buf, buf + len)` (`0 < len ≤ MAX_RW_COUNT`, within `USER_VA_LIMIT`). -/
public theorem step_write_stdout_iff {s s' : State} {buf : BitVec 64} {len : Nat}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hx8 : s.readReg64 Reg.x8 = SYS_WRITE)
    (hx0 : s.readReg64 Reg.x0 = 1#64)
    (hx1 : s.readReg64 Reg.x1 = buf)
    (hx2 : s.readReg64 Reg.x2 = BitVec.ofNat 64 len)
    (hpos : 0 < len) (hlen : len ≤ MAX_RW_COUNT)
    (hva : buf.toNat + len ≤ USER_VA_LIMIT)
    (hread : s.mem.canRead buf len = true)
    (hopen : StdoutOpen s.os.fs := by
      exact ⟨rfl, { path := "", accMode := .wronly, offset := 0, kind := .stdio }, rfl, rfl, rfl⟩) :
    Step Program.pureMem s s' ↔
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧
        s' = { wrapSvcState s
          (applySyscallResult s
            (AsmCore.SyscallResult.retVal s.mem
              (s.os.appendTrace (TraceEvent.ofBytes .stdout (s.mem.readBytes buf len)))
              (BitVec.ofNat 64 len))) with
          sve := sve' } := by
  rw [step_pureMem_svc_iff_local hrun hfetch]
  unfold evalSvcRel Syscall.standard Arm64.Syscall.dispatch
  rw [hx8, find_write]
  have hlen64 : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold MAX_RW_COUNT at hlen; omega)
  have hne0 : (BitVec.ofNat 64 len == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h0 : (BitVec.ofNat 64 len).toNat = 0 := by rw [h]; rfl
    omega
  have hmin : min len MAX_RW_COUNT = len := Nat.min_eq_left hlen
  have hLim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold USER_VA_LIMIT; omega)
  have hnotgt : ¬ (buf.toNat + len > USER_VA_LIMIT) := by omega
  have hslt : (BitVec.truncate 32 (1#64 : BitVec 64)).slt 0#32 = false := by decide
  have hfd1_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : BitVec 64)) = 1#64 := by decide
  have hfd1 : (1#64 == 1#64 || 1#64 == 2#64) = true := by decide
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have hout : OutputStream.ofFd 1#64 = .stdout := by decide
  obtain ⟨hopen_flag, d1, hd1_get, hd1_kind, hd1_wr⟩ := hopen
  simp only [SvcRel.ofFn, Arm64.execWrite, AsmCore.execWrite,
    hx0, hx1, hx2, hlen64, hslt, hfd1_eq, hd1_get, hfd1, hd1_kind, hst, hd1_wr,
    Bool.true_and, Bool.not_true, hopen_flag, hLim, hnotgt, decide_false, hne0, hmin,
    hread, hout, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun ⟨_, sve', h1, hvl, h2⟩ => ⟨sve', hvl, h1 ▸ h2⟩,
    fun ⟨sve', hvl, h⟩ => ⟨_, sve', rfl, hvl, h⟩⟩

/-- Exact step characterization for `SVC #0` with `x8 = SYS_GETRANDOM` (`278`), `x0 = buf`,
    `x1 = 1`, `x2 = 0`, and writable byte at `buf`. -/
public theorem step_getrandom1_iff {s s' : State} {buf : BitVec 64}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hx8 : s.readReg64 Reg.x8 = SYS_GETRANDOM)
    (hx0 : s.readReg64 Reg.x0 = buf)
    (hx1 : s.readReg64 Reg.x1 = 1#64)
    (hx2 : s.readReg64 Reg.x2 = 0#64)
    (hwr : s.mem.canWrite buf 1 = true) :
    Step Program.pureMem s s' ↔
      ∃ (b : BitVec 8) (sve' : SveState), sve'.vlLen = s.sve.vlLen ∧
        s' = { wrapSvcState s
          (applySyscallResult s
            (AsmCore.SyscallResult.retVal (s.mem.writeBytes buf [b]) s.os 1#64)) with
          sve := sve' } := by
  rw [step_pureMem_svc_iff_local hrun hfetch]
  unfold evalSvcRel Syscall.standard Arm64.Syscall.dispatch
  rw [hx8, find_getrandom]
  dsimp only [Arm64.execGetrandomRel, AsmCore.execGetrandomRel, arm64Abi, arm64Args]
  have h1 : (((0#64 : BitVec 64).truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32) = false := by decide
  have h2 : (((0#64 : BitVec 64).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) ==
      (GRND_RANDOM ||| GRND_INSECURE)) = false := by decide
  have h3 : ¬ ((1#64 : BitVec 64).toNat > MAX_RW_COUNT) := by decide
  have h4 : ((1#64 : BitVec 64) == 0#64) = false := by decide
  have h5 : (!s.mem.canWrite buf (1#64 : BitVec 64).toNat) = false := by
    change (!s.mem.canWrite buf 1) = false; rw [hwr]; rfl
  simp only [hx0, hx1, hx2, h1, h2, h3, h4, h5, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨sRaw, sve', ⟨bs, hlen, rfl⟩, hvl, rfl⟩
    cases bs with
    | nil => cases hlen
    | cons b rest =>
        cases rest with
        | nil => exact ⟨b, sve', hvl, rfl⟩
        | cons _ _ => cases hlen
  · rintro ⟨b, sve', hvl, rfl⟩
    exact ⟨_, sve', ⟨[b], rfl, rfl⟩, hvl, rfl⟩

/-- Exact step characterization for growing `SYS_BRK` (`214`) from page-aligned `s.os.brk` to
    page-aligned `newBrk` (`s.os.brk < newBrk`, `newBrk + BRK_GUARD_GAP ≤ USER_VA_LIMIT`,
    and unmapped range `[s.os.brk, newBrk + BRK_GUARD_GAP)`). -/
public theorem step_brk_grow_iff {s s' : State} {newBrk : BitVec 64}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hx8 : s.readReg64 Reg.x8 = SYS_BRK)
    (hx0 : s.readReg64 Reg.x0 = newBrk)
    (hgeStart : s.os.brkStart.toNat ≤ newBrk.toNat)
    (hpos : 0 < newBrk.toNat)
    (holdAl : s.os.brk.toNat % PAGE_SIZE = 0)
    (hnewAl : newBrk.toNat % PAGE_SIZE = 0)
    (hlt : s.os.brk.toNat < newBrk.toNat)
    (hva : newBrk.toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT)
    (hmap : s.mem.canMap s.os.brk ((newBrk.toNat - s.os.brk.toNat) + BRK_GUARD_GAP) = true)
    (hrlim : s.os.rlimits = {}) :
    Step Program.pureMem s s' ↔
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧
        s' = { wrapSvcState s
          (applySyscallResult s
            (if !decide (newBrk.toNat - s.os.brk.toNat ≤ s.os.physMemAvail) then
              AsmCore.SyscallResult.oom s.mem s.os
            else
              AsmCore.SyscallResult.retVal
                (s.mem.mapZero s.os.brk (newBrk.toNat - s.os.brk.toNat))
                (((s.os.setBrk newBrk).setPhysMemAvail
                  (s.os.physMemAvail - (newBrk.toNat - s.os.brk.toNat))).setVmAccounting
                  (s.os.totalVm + (newBrk.toNat - s.os.brk.toNat))
                  (s.os.dataVm + (newBrk.toNat - s.os.brk.toNat)))
                newBrk)) with
          sve := sve' } := by
  rw [step_pureMem_svc_iff_local hrun hfetch]
  unfold evalSvcRel Syscall.standard Arm64.Syscall.dispatch
  rw [hx8, find_brk]
  have hpageOld : AsmCore.pageAlignUp s.os.brk.toNat = s.os.brk.toNat := by
    unfold AsmCore.pageAlignUp; unfold PAGE_SIZE at holdAl ⊢; omega
  have hpageNew : AsmCore.pageAlignUp newBrk.toNat = newBrk.toNat := by
    unfold AsmCore.pageAlignUp; unfold PAGE_SIZE at hnewAl ⊢; omega
  have hne0 : (newBrk == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at hpos; exact Nat.lt_irrefl 0 hpos
  have hnotUlt : newBrk.ult s.os.brkStart = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]; omega
  have hnePage : (newBrk.toNat == s.os.brk.toNat) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hnotLt : ¬ (newBrk.toNat < s.os.brk.toNat) := by omega
  have hofNatOld : BitVec.ofNat 64 s.os.brk.toNat = s.os.brk :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt s.os.brk.isLt)
  have hLim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold USER_VA_LIMIT; omega)
  have hnoBrkLim : s.os.checkBrkDataRlimit newBrk = false := by
    simp [AsmCore.LinuxOsState.checkBrkDataRlimit, hrlim]
  have hnoAsLim : s.os.rlimitAsExceeded (newBrk.toNat - s.os.brk.toNat) = false := by
    simp [AsmCore.LinuxOsState.rlimitAsExceeded, hrlim]
  have hnoDataLim : s.os.rlimitDataExceeded (newBrk.toNat - s.os.brk.toNat) = false := by
    simp [AsmCore.LinuxOsState.rlimitDataExceeded, hrlim]
  simp only [SvcRel.ofFn, Arm64.execBrk, AsmCore.execBrk,
    hx0, hne0, hnotUlt, hpageOld, hpageNew, hnePage, hnotLt,
    hofNatOld, hLim, hva, decide_true, Bool.not_true, hmap,
    hnoBrkLim, hnoAsLim, hnoDataLim, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun ⟨_, sve', h1, hvl, h2⟩ => ⟨sve', hvl, h1 ▸ h2⟩,
    fun ⟨sve', hvl, h⟩ => ⟨_, sve', rfl, hvl, h⟩⟩

/-! ## 5. Lower-Memory Fetch & Scratch-Buffer Helpers -/

/-- `m` agrees with `img.segments` across the RX code page `[0x400000, 0x401000)`. -/
@[expose] public def PilotRxLoaded (img : ElfImage) (m : Memory) : Prop :=
  ∀ a : BitVec 64, 0x400000 ≤ a.toNat → a.toNat < 0x401000 →
    m.cells a = Snapshot.loadCellAt img.segments a

/-- `m` has writable, non-lazy-free `Perm.rw` bytes at `0x410000` and `0x410001`. -/
@[expose] public def PilotBufReady (m : Memory) : Prop :=
  m.perm pilotBufAddr = some Perm.rw ∧ m.isLazyFree pilotBufAddr = false ∧
  m.perm (pilotBufAddr + 1#64) = some Perm.rw ∧ m.isLazyFree (pilotBufAddr + 1#64) = false

/-- If `PilotRxLoaded img m` and `pc ∈ [0x400000, 0x400ffc]`, `fetchMem m pc` equals fetching from
    the static segment snapshot `⟨Snapshot.loadCellAt img.segments⟩`. -/
public theorem fetchMem_of_pilotRxLoaded {img : ElfImage} {m : Memory}
    (hRx : PilotRxLoaded img m) {pc : BitVec 64}
    (hLo : 0x400000 ≤ pc.toNat) (hHi : pc.toNat + 4 ≤ 0x401000) :
    Program.pureMem.fetchMem m pc =
      Program.pureMem.fetchMem ⟨Snapshot.loadCellAt img.segments⟩ pc := by
  have h0 : m.cells pc = Snapshot.loadCellAt img.segments pc :=
    hRx pc hLo (by omega)
  have h1 : m.cells (pc + 1#64) = Snapshot.loadCellAt img.segments (pc + 1#64) :=
    hRx (pc + 1#64) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  have h2 : m.cells (pc + 2#64) = Snapshot.loadCellAt img.segments (pc + 2#64) :=
    hRx (pc + 2#64) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  have h3 : m.cells (pc + 3#64) = Snapshot.loadCellAt img.segments (pc + 3#64) :=
    hRx (pc + 3#64) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  have h00 : pc + 0#64 = pc := BitVec.add_zero pc
  have h11 : pc + 1#64 + 1#64 = pc + 2#64 := by
    rw [BitVec.add_assoc]; exact congrArg (pc + ·) (BitVec.ofNat_add_ofNat 1 1)
  have h21 : pc + 2#64 + 1#64 = pc + 3#64 := by
    rw [BitVec.add_assoc]; exact congrArg (pc + ·) (BitVec.ofNat_add_ofNat 2 1)
  unfold CpuProgram.fetchMem
  have hce : m.canExec pc 4 = (⟨Snapshot.loadCellAt img.segments⟩ : Memory).canExec pc 4 := by
    simp only [Mem.canExec, Mem.allPerm, Mem.perm, h11, h21, h0, h1, h2, h3]
  have hr : m.read32 pc = (⟨Snapshot.loadCellAt img.segments⟩ : Memory).read32 pc := by
    simp only [Mem.read32, Mem.read8, h00, h0, h1, h2, h3]
  rw [hce, hr]

private theorem metaReadable_of_not_lazyFree {m : Memory} {a : BitVec 64}
    (hl : m.isLazyFree a = false) : m.metaReadable a = true := by
  dsimp only [Mem.metaReadable, Mem.isLazyFree] at hl ⊢
  cases hc : m.cells a with
  | none => rfl
  | some cell =>
      rcases cell with ⟨mp, b⟩
      cases mp with
      | none => rfl
      | some pm =>
          rw [hc] at hl
          dsimp only at hl ⊢
          change !pm.2.lazyFree = true
          rw [hl]; rfl

public theorem pilotBufReady_canRead1 {m : Memory} (hb : PilotBufReady m) :
    m.canRead pilotBufAddr 1 = true := by
  rcases hb with ⟨hp0, hl0, _, _⟩
  have hm0 := metaReadable_of_not_lazyFree hl0
  simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, hp0, hm0]
  rfl

public theorem pilotBufReady_canRead1_off1 {m : Memory} (hb : PilotBufReady m) :
    m.canRead (pilotBufAddr + 1#64) 1 = true := by
  rcases hb with ⟨_, _, hp1, hl1⟩
  have hm1 := metaReadable_of_not_lazyFree hl1
  simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, hp1, hm1]
  rfl

public theorem pilotBufReady_canRead2 {m : Memory} (hb : PilotBufReady m) :
    m.canRead pilotBufAddr 2 = true := by
  rcases hb with ⟨hp0, hl0, hp1, hl1⟩
  have hm0 := metaReadable_of_not_lazyFree hl0
  have hm1 := metaReadable_of_not_lazyFree hl1
  simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, hp0, hm0, hp1, hm1]
  rfl

public theorem pilotBufReady_canWrite1 {m : Memory} (hb : PilotBufReady m) :
    m.canWrite pilotBufAddr 1 = true := by
  rcases hb with ⟨hp0, _, _, _⟩
  simp only [Mem.canWrite, Mem.allPerm, hp0]
  rfl

public theorem pilotBufReady_canWrite1_off1 {m : Memory} (hb : PilotBufReady m) :
    m.canWrite (pilotBufAddr + 1#64) 1 = true := by
  rcases hb with ⟨_, _, hp1, _⟩
  simp only [Mem.canWrite, Mem.allPerm, hp1]
  rfl

public theorem pilotRxLoaded_write8_of_ge {img : ElfImage} {m : Memory}
    (hRx : PilotRxLoaded img m) {p : BitVec 64} (hp : 0x401000 ≤ p.toNat) (v : BitVec 8) :
    PilotRxLoaded img (m.write8 p v) := by
  intro a hLo hHi
  have hne : a ≠ p := by intro h; subst h; omega
  dsimp only [Mem.write8]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  exact hRx a hLo hHi

public theorem pilotRxLoaded_mapZero_of_ge {img : ElfImage} {m : Memory}
    (hRx : PilotRxLoaded img m) {base : BitVec 64} {len : Nat}
    (hBase : 0x401000 ≤ base.toNat) (hEnd : base.toNat + len < 2 ^ 64) :
    PilotRxLoaded img (m.mapZero base len) := by
  intro a hLo hHi
  dsimp only [Mem.mapZero]
  have hGe : len ≤ (a - base).toNat := by rw [BitVec.toNat_sub]; omega
  have hDec : decide ((a - base).toNat < len) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp only [hDec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact hRx a hLo hHi

public theorem pilotRxLoaded_wrapSvc {img : ElfImage} {s sRaw : State}
    (hRx1 : PilotRxLoaded img s.mem) (hRx2 : PilotRxLoaded img sRaw.mem) :
    PilotRxLoaded img (wrapSvcState s sRaw).mem := by
  intro a hLo hHi
  dsimp only [wrapSvcState]
  split
  · exact hRx1 a hLo hHi
  · exact hRx2 a hLo hHi

public theorem pilotBufReady_write8 {m : Memory} (hb : PilotBufReady m)
    {p : BitVec 64} (v : BitVec 8) :
    PilotBufReady (m.write8 p v) := by
  rcases hb with ⟨hp0, hl0, hp1, hl1⟩
  have aux : ∀ a : BitVec 64, m.perm a = some Perm.rw → m.isLazyFree a = false →
      (m.write8 p v).perm a = some Perm.rw ∧ (m.write8 p v).isLazyFree a = false := by
    intro a hp hl
    dsimp only [Mem.write8, Mem.perm, Mem.isLazyFree] at hp hl ⊢
    by_cases h : a = p
    · subst h
      rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
      cases hc : m.cells a with
      | none => rw [hc] at hp; cases hp
      | some cell =>
          rcases cell with ⟨mp, b⟩
          cases mp with
          | none => rw [hc] at hp; cases hp
          | some pm =>
              rcases pm with ⟨pmp, pmv⟩
              rw [hc] at hp; injection hp with hp'
              subst hp'
              exact ⟨rfl, rfl⟩
    · rw [ite_eq_right_iff.mpr (fun he => absurd he h)]
      exact ⟨hp, hl⟩
  have ⟨a0, b0⟩ := aux pilotBufAddr hp0 hl0
  have ⟨a1, b1⟩ := aux (pilotBufAddr + 1#64) hp1 hl1
  exact ⟨a0, b0, a1, b1⟩

public theorem pilotBufReady_wrapSvc {s sRaw : State}
    (hb1 : PilotBufReady s.mem) (hb2 : PilotBufReady sRaw.mem) :
    PilotBufReady (wrapSvcState s sRaw).mem := by
  rcases hb1 with ⟨hp0, hl0, hp1, hl1⟩
  rcases hb2 with ⟨hp0', hl0', hp1', hl1'⟩
  have hnf0 : (s.mem.perm pilotBufAddr).frozen = false := by rw [hp0]; rfl
  have hnf1 : (s.mem.perm (pilotBufAddr + 1#64)).frozen = false := by rw [hp1]; rfl
  have hc0 : (wrapSvcState s sRaw).mem.cells pilotBufAddr = sRaw.mem.cells pilotBufAddr := by
    dsimp only [wrapSvcState]; simp only [hnf0, Bool.false_eq_true, ↓reduceIte]
  have hc1 : (wrapSvcState s sRaw).mem.cells (pilotBufAddr + 1#64) =
      sRaw.mem.cells (pilotBufAddr + 1#64) := by
    dsimp only [wrapSvcState]; simp only [hnf1, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only [Mem.perm] at hp0' ⊢; rw [hc0]; exact hp0',
    by dsimp only [Mem.isLazyFree] at hl0' ⊢; rw [hc0]; exact hl0',
    by dsimp only [Mem.perm] at hp1' ⊢; rw [hc1]; exact hp1',
    by dsimp only [Mem.isLazyFree] at hl1' ⊢; rw [hc1]; exact hl1'⟩

public theorem wrapSvcState_read8_of_rw {s sRaw : State} {a : BitVec 64}
    (hp : s.mem.perm a = some Perm.rw) :
    (wrapSvcState s sRaw).mem.read8 a = sRaw.mem.read8 a := by
  have hnf : (s.mem.perm a).frozen = false := by rw [hp]; rfl
  have hc : (wrapSvcState s sRaw).mem.cells a = sRaw.mem.cells a := by
    dsimp only [wrapSvcState]; simp only [hnf, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Mem.read8]
  rw [hc]

public theorem canMap_of_all_none {m : Memory} {base : BitVec 64} {len : Nat}
    (hNone : ∀ i : Nat, i < len → m.perm (base + BitVec.ofNat 64 i) = none) :
    m.canMap base len = true := by
  induction len generalizing base with
  | zero => rfl
  | succ n ih =>
      simp only [Mem.canMap, Mem.allPerm]
      have h0 : m.perm base = none := by
        have := hNone 0 (Nat.zero_lt_succ n)
        have hz : base + BitVec.ofNat 64 0 = base := BitVec.add_zero base
        rw [hz] at this; exact this
      rw [h0]
      change true && m.canMap (base + 1#64) n = true
      rw [Bool.true_and]
      exact ih (fun i hi => by
        have h' := hNone (i + 1) (Nat.succ_lt_succ hi)
        have heq : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]
          exact congrArg (base + ·)
            ((BitVec.ofNat_add_ofNat 1 i).trans (congrArg (BitVec.ofNat 64) (Nat.add_comm 1 i)))
        rw [heq]; exact h')

public theorem mapZero_cells_of_lt {m : Memory} {base a : BitVec 64} {len : Nat}
    (hLt : a.toNat < base.toNat) (hEnd : base.toNat + len < 2 ^ 64) :
    (m.mapZero base len).cells a = m.cells a := by
  dsimp only [Mem.mapZero]
  have hGe : len ≤ (a - base).toNat := by rw [BitVec.toNat_sub]; omega
  have hDec : decide ((a - base).toNat < len) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp only [hDec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

public theorem pilotBufReady_of_cells_eq {m1 m2 : Memory} (hb : PilotBufReady m1)
    (hc0 : m2.cells pilotBufAddr = m1.cells pilotBufAddr)
    (hc1 : m2.cells (pilotBufAddr + 1#64) = m1.cells (pilotBufAddr + 1#64)) :
    PilotBufReady m2 := by
  rcases hb with ⟨hp0, hl0, hp1, hl1⟩
  exact ⟨by unfold Mem.perm at hp0 ⊢; rw [hc0]; exact hp0,
    by unfold Mem.isLazyFree at hl0 ⊢; rw [hc0]; exact hl0,
    by unfold Mem.perm at hp1 ⊢; rw [hc1]; exact hp1,
    by unfold Mem.isLazyFree at hl1 ⊢; rw [hc1]; exact hl1⟩

public theorem pilotBufReady_of_segments {img : ElfImage} {s0 : State}
    (hCells : ∀ a : BitVec 64, a.toNat < STACK_BASE_MIN →
      s0.mem.cells a = Snapshot.loadCellAt img.segments a)
    (hSnap : PilotBufReady ⟨Snapshot.loadCellAt img.segments⟩) :
    PilotBufReady s0.mem := by
  have hlt0 : pilotBufAddr.toNat < STACK_BASE_MIN := by
    unfold pilotBufAddr STACK_BASE_MIN
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hlt1 : (pilotBufAddr + 1#64).toNat < STACK_BASE_MIN := by
    rw [BitVec.toNat_add]
    have h0 : pilotBufAddr.toNat = 0x410000 := by
      unfold pilotBufAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h1 : (1#64 : BitVec 64).toNat = 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h0, h1, Nat.mod_eq_of_lt (by omega)]
    unfold STACK_BASE_MIN; omega
  exact pilotBufReady_of_cells_eq hSnap (hCells pilotBufAddr hlt0) (hCells (pilotBufAddr + 1#64) hlt1)

public theorem pilotRxLoaded_of_segments {img : ElfImage} {s0 : State}
    (hCells : ∀ a : BitVec 64, a.toNat < STACK_BASE_MIN →
      s0.mem.cells a = Snapshot.loadCellAt img.segments a) :
    PilotRxLoaded img s0.mem := fun a _ hHi =>
  hCells a (by unfold STACK_BASE_MIN; omega)

/-! ## 5. Shared Deterministic Chains, Concrete Instruction Helpers, & Witness Inputs -/

/-- A deterministic-modulo-SVE `n`-step execution chain under `Program.pureMem` where every
    intermediate state is `.Running`, preserves `sve` on the canonical trace, and every successor
    from any `sve` state matches the next canonical state modulo `sve`. -/
public structure DetChain (s0 sf : State) (n : Nat) : Type where
  states : Fin (n + 1) → State
  h0 : states ⟨0, Nat.zero_lt_succ n⟩ = s0
  hf : states ⟨n, Nat.lt_succ_self n⟩ = sf
  hstep : ∀ i : Fin n,
    (states ⟨i.1, Nat.lt_succ_of_lt i.2⟩).status = .Running ∧
    ∀ sve : SveState,
      Step Program.pureMem { states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ with sve := sve }
        { states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ with sve := sve } ∧
      ∀ s', Step Program.pureMem { states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ with sve := sve } s' →
        ∃ sve' : SveState, s' = { states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ with sve := sve' }

public theorem step_pure_mod_sve {s s1 : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hnotSvc : inst ≠ .system false 0#16)
    (heq : ∀ sve : SveState, execInstPure inst { s with sve := sve } = { s1 with sve := sve }) :
    ∀ sve : SveState,
      Step Program.pureMem { s with sve := sve } { s1 with sve := sve } ∧
      ∀ s', Step Program.pureMem { s with sve := sve } s' →
        ∃ sve' : SveState, s' = { s1 with sve := sve' } := by
  intro sve
  constructor
  · exact (step_pure_iff (s := { s with sve := sve }) hrun hfetch hnotSvc).mpr (heq sve).symm
  · intro s' hstep
    exact ⟨sve, ((step_pure_iff (s := { s with sve := sve }) hrun hfetch hnotSvc).mp hstep).trans (heq sve)⟩

public theorem step_svc_mod_sve {s s1 : State}
    (hiff : ∀ sve s', Step Program.pureMem { s with sve := sve } s' ↔
      ∃ sve' : SveState, sve'.vlLen = sve.vlLen ∧ s' = { s1 with sve := sve' }) :
    ∀ sve : SveState,
      Step Program.pureMem { s with sve := sve } { s1 with sve := sve } ∧
      ∀ s', Step Program.pureMem { s with sve := sve } s' →
        ∃ sve' : SveState, s' = { s1 with sve := sve' } := by
  intro sve
  exact ⟨(hiff sve _).mpr ⟨sve, rfl, rfl⟩, fun s' hs => by
    obtain ⟨sve', _, rfl⟩ := (hiff sve s').mp hs; exact ⟨sve', rfl⟩⟩

/-- Scalar GPR / branch / load / store instructions used by pilot ELFs that neither read nor
    modify `CpuState.sve`. -/
@[expose] public def IsSveIndepInst : Instr → Bool
  | .moveWide .. | .addSubImm .. | .logicalImm .. | .b _ | .str .. | .ldr .. => true
  | _ => false

public theorem execInstPure_with_sve {inst : Instr} (h : IsSveIndepInst inst = true)
    (s : State) (sve : SveState) :
    execInstPure inst { s with sve := sve } = { execInstPure inst s with sve := sve } := by
  cases inst with
  | moveWide w op _ _ _ =>
      cases w <;> cases op <;> rfl
  | addSubImm w op _ _ _ sh =>
      cases w <;> cases op <;> cases sh <;> rfl
  | logicalImm w op _ _ _ =>
      cases w <;> cases op <;> rfl
  | b _ => rfl
  | str sz _ am =>
      simp only [execInstPure, execStr]
      have hsp : checkAddrSPAligned { s with sve := sve } am = checkAddrSPAligned s am := by
        cases am <;> rfl
      have ham : evalAddrMode { s with sve := sve } am = evalAddrMode s am := by
        cases am <;> rfl
      rw [hsp, ham]
      cases checkAddrSPAligned s am
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases s.mem.canWrite (evalAddrMode s am).1 sz.bytes
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases (evalAddrMode s am).2 <;> rfl
  | ldr _ sz _ _ am =>
      simp only [execInstPure, execLdr]
      have hsp : checkAddrSPAligned { s with sve := sve } am = checkAddrSPAligned s am := by
        cases am <;> rfl
      have ham : evalAddrMode { s with sve := sve } am = evalAddrMode s am := by
        cases am <;> rfl
      rw [hsp, ham]
      cases checkAddrSPAligned s am
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases s.mem.canRead (evalAddrMode s am).1 sz.bytes
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases (evalAddrMode s am).2 <;> rfl
  | _ => cases h

public theorem step_pure_mod_sve_of_indep {s s1 : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hSveIndep : IsSveIndepInst inst = true)
    (heq : execInstPure inst s = s1) :
    ∀ sve : SveState,
      Step Program.pureMem { s with sve := sve } { s1 with sve := sve } ∧
      ∀ s', Step Program.pureMem { s with sve := sve } s' →
        ∃ sve' : SveState, s' = { s1 with sve := sve' } := by
  have hnotSvc : inst ≠ .system false 0#16 := by
    intro h; subst h; cases hSveIndep
  exact step_pure_mod_sve hrun hfetch hnotSvc (fun sve => by
    rw [execInstPure_with_sve hSveIndep s sve, heq])

public theorem DetChain.steps_from {s0 sf : State} {n : Nat} (c : DetChain s0 sf n) :
    ∀ k (hk : k ≤ n) (sve : SveState),
      Steps Program.pureMem { c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve }
        { sf with sve := sve } := by
  intro k hk sve
  induction hd : n - k generalizing k with
  | zero =>
      have hkn : k = n := by omega
      subst hkn
      rw [c.hf]
      exact .refl _
  | succ d ih =>
      have hklt : k < n := by omega
      have h1 : Step Program.pureMem { c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve }
          { c.states ⟨k + 1, Nat.succ_lt_succ hklt⟩ with sve := sve } :=
        ((c.hstep ⟨k, hklt⟩).2 sve).1
      exact .step h1 (ih (k + 1) (by omega) (by omega))

public theorem DetChain.steps {s0 sf : State} {n : Nat} (c : DetChain s0 sf n)
    (hsve : sf.sve = s0.sve := by rfl) :
    Steps Program.pureMem s0 sf := by
  have h := c.steps_from 0 (Nat.zero_le n) s0.sve
  rw [c.h0] at h
  have h0 : { s0 with sve := s0.sve } = s0 := rfl
  have hf : { sf with sve := s0.sve } = sf := by rw [← hsve]
  rw [h0, hf] at h
  exact h

public theorem DetChain.reachable_mem {s0 sf : State} {n : Nat} (c : DetChain s0 sf n)
    (hTerm : ∀ sve s', ¬ Step Program.pureMem { sf with sve := sve } s') {u : State}
    (hSt : Steps Program.pureMem s0 u) :
    ∃ (i : Fin (n + 1)) (sve : SveState), u = { c.states i with sve := sve } := by
  have aux : ∀ k (hk : k ≤ n) (sve : SveState) (u : State),
      Steps Program.pureMem { c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve } u →
      ∃ (i : Fin (n + 1)) (sve' : SveState), u = { c.states i with sve := sve' } := by
    intro k hk sve u hS
    generalize hs : ({ c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve } : State) = s at hS
    induction hS generalizing k sve with
    | refl _ => exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, sve, hs.symm⟩
    | @step x y z hxy _ ih =>
        subst hs
        by_cases hlt : k < n
        · obtain ⟨sve', hy⟩ := ((c.hstep ⟨k, hlt⟩).2 sve).2 y hxy
          exact ih (k + 1) (by omega) sve' hy.symm
        · have hkn : k = n := by omega
          subst hkn
          rw [c.hf] at hxy
          exact absurd hxy (hTerm sve y)
  have h0 : ({ c.states ⟨0, Nat.zero_lt_succ n⟩ with sve := s0.sve } : State) = s0 := by
    rw [c.h0]
  rw [← h0] at hSt
  exact aux 0 (Nat.zero_le n) s0.sve u hSt

public theorem DetChain.noWrong {Ev Out : Type} {obs : Observer Ev Out}
    {s0 sf : State} {n : Nat} (c : DetChain s0 sf n)
    (hTerm : ∀ s', ¬ Step Program.pureMem sf s')
    (hNotW : ¬ IsWrongState sf) :
    ∀ tr, ¬ HasBehavior obs s0 (.wrong tr) := by
  have hNotRun : sf.status ≠ .Running := by
    intro hrun
    exact hNotW (Or.inr (Or.inr (Or.inr ⟨hrun, fun ⟨s', hs'⟩ => hTerm s' hs'⟩)))
  have hTermSve : ∀ sve s', ¬ Step Program.pureMem { sf with sve := sve } s' := by
    intro sve s' hStep
    cases hStep with
    | exec hrun _ _ => exact hNotRun hrun
    | exec_svc hrun _ _ => exact hNotRun hrun
    | halt_unmapped hrun _ => exact hNotRun hrun
  rintro tr ⟨u, hSt, hW, _⟩
  rcases c.reachable_mem hTermSve hSt with ⟨i, sve, rfl⟩
  by_cases hlt : i.1 < n
  · have hrun := (c.hstep ⟨i.1, hlt⟩).1
    rcases hW with hH | hP | ⟨_, hEx⟩ | ⟨_, hStuck⟩
    · rw [hrun] at hH; cases hH
    · rw [hrun] at hP; cases hP
    · rw [hrun] at hEx; cases hEx
    · exact hStuck ⟨_, ((c.hstep ⟨i.1, hlt⟩).2 sve).1⟩
  · have hi : i.1 = n := by have := i.2; omega
    have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
    rw [hin, c.hf] at hW
    rcases hW with hH | hP | ⟨e, hEx⟩ | ⟨hrun, _⟩
    · exact hNotW (Or.inl hH)
    · exact hNotW (Or.inr (Or.inl hP))
    · exact hNotW (Or.inr (Or.inr (Or.inl ⟨e, hEx⟩)))
    · exact hNotRun hrun

public theorem DetChain.hybridSim_terminating {Ev Out : Type} {obs : Observer Ev Out}
    {s0A s0B sfA sfB : State} {n : Nat} {outA outB : ProcessOutcome}
    (cB : DetChain s0B sfB n)
    (hTermB : ProcessTerminatedOutcome sfB outB)
    (hStepsA : Steps Program.pureMem s0A sfA)
    (hTermA : ProcessTerminatedOutcome sfA outA)
    (hTr : obs.projectTrace sfA.trace = obs.projectTrace sfB.trace)
    (hOut : obs.outcome outA = obs.outcome outB) :
    ∃ I : Nat → Bool → State → State → Prop,
      IsHybridSim (· < ·) Nat.lt_wfRel.wf obs I ∧ I n false s0A s0B := by
  let I : Nat → Bool → State → State → Prop := fun k _ sA sB =>
    sA = s0A ∧ ∃ (i : Fin (n + 1)) (sve : SveState), k = n - i.1 ∧ sB = { cB.states i with sve := sve }
  refine ⟨I, ?_, rfl, ⟨0, Nat.zero_lt_succ n⟩, s0B.sve, by simp, by rw [cB.h0]⟩
  refine {
    stepB_sub := fun _ _ h => h
    noWrongB := by
      rintro k _ sA sB ⟨rfl, i, sve, rfl, rfl⟩
      by_cases hlt : i.1 < n
      · exact Or.inl (cB.hstep ⟨i.1, hlt⟩).1
      · have hi : i.1 = n := by have := i.2; omega
        have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        rw [hin, cB.hf]
        exact Or.inr ⟨outB, by
          rcases hTermB with ⟨c, hS, rfl⟩ | ⟨sg, hS, rfl⟩
          · exact Or.inl ⟨c, hS, rfl⟩
          · exact Or.inr ⟨sg, hS, rfl⟩⟩
    termMatch := by
      rintro k _ sA sB outB' ⟨rfl, i, sve, rfl, rfl⟩ hTB'
      by_cases hlt : i.1 < n
      · have hrun : ({ cB.states i with sve := sve } : State).status = .Running :=
          (cB.hstep ⟨i.1, hlt⟩).1
        rcases hTB' with ⟨_, hS, _⟩ | ⟨_, hS, _⟩
        · change ({ cB.states i with sve := sve } : State).status = _ at hS; rw [hrun] at hS; cases hS
        · change ({ cB.states i with sve := sve } : State).status = _ at hS; rw [hrun] at hS; cases hS
      · have hi : i.1 = n := by have := i.2; omega
        have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        rw [hin, cB.hf] at hTB' ⊢
        have hEq : outB' = outB := by
          rcases hTB' with ⟨c1, hS1, rfl⟩ | ⟨sg1, hS1, rfl⟩
          · rcases hTermB with ⟨c2, hS2, rfl⟩ | ⟨_, hS2, _⟩
            · rw [hS1] at hS2; cases hS2; rfl
            · rw [hS1] at hS2; cases hS2
          · rcases hTermB with ⟨_, hS2, _⟩ | ⟨sg2, hS2, rfl⟩
            · rw [hS1] at hS2; cases hS2
            · rw [hS1] at hS2; cases hS2; rfl
        subst hEq
        exact ⟨sfA, outA, hStepsA, hTermA, hTr, hOut⟩
    stepMatch := by
      rintro k _ sA sB ⟨rfl, i, sve, rfl, rfl⟩ hrunB
      by_cases hlt : i.1 < n
      · refine ⟨⟨{ cB.states ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩ with sve := sve },
          ((cB.hstep ⟨i.1, hlt⟩).2 sve).1⟩, ?_⟩
        intro sB' hStep
        obtain ⟨sve', hsB'⟩ := ((cB.hstep ⟨i.1, hlt⟩).2 sve).2 sB' hStep
        subst hsB'
        refine Or.inr ⟨n - (i.1 + 1), _, sA, by omega, Or.inr ⟨rfl, rfl⟩,
          rfl, ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩, sve', rfl, rfl⟩
      · have hi : i.1 = n := by have := i.2; omega
        have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        rw [hin, cB.hf] at hrunB
        rcases hTermB with ⟨_, hS, _⟩ | ⟨_, hS, _⟩
        · change sfB.status = _ at hS; rw [hrunB] at hS; cases hS
        · change sfB.status = _ at hS; rw [hrunB] at hS; cases hS
  }

public def detChain_nil (s : State) : DetChain s s 0 :=
  { states := fun _ => s
    h0 := rfl
    hf := rfl
    hstep := fun i => absurd i.2 (Nat.not_lt_zero _) }

public def detChain_cons {s0 s1 sf : State} {n : Nat}
    (hrun : s0.status = .Running)
    (huniq : ∀ sve : SveState,
      Step Program.pureMem { s0 with sve := sve } { s1 with sve := sve } ∧
      ∀ s', Step Program.pureMem { s0 with sve := sve } s' →
        ∃ sve' : SveState, s' = { s1 with sve := sve' })
    (rest : DetChain s1 sf n) :
    DetChain s0 sf (n + 1) :=
  { states := fun i =>
      if h : i.1 = 0 then s0
      else rest.states ⟨i.1 - 1, by omega⟩
    h0 := by simp
    hf := by simp [rest.hf]
    hstep := by
      intro i
      by_cases hz : i.1 = 0
      · simp only [hz, ↓reduceDIte, Nat.zero_add, Nat.sub_self, rest.h0]
        exact ⟨hrun, huniq⟩
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hz
        have h1 : i.1 - 1 < n := by omega
        have hne1 : i.1 + 1 ≠ 0 := by omega
        have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨(i.1 - 1) + 1, Nat.succ_lt_succ h1⟩ :=
          Fin.ext (show i.1 + 1 - 1 = i.1 - 1 + 1 by omega)
        simp only [hz, hne1, ↓reduceDIte, heq]
        exact rest.hstep ⟨i.1 - 1, h1⟩ }

public theorem exited_no_step {s : State} {code : BitVec 64} (h : s.status = .Exited code) :
    ∀ s', ¬ Step Program.pureMem s s' := by
  intro s' hStep
  cases hStep with
  | exec hrun _ _ => rw [h] at hrun; cases hrun
  | exec_svc hrun _ _ => rw [h] at hrun; cases hrun
  | halt_unmapped hrun _ => rw [h] at hrun; cases hrun

public theorem oom_no_step {s : State} (h : s.status = .OutOfMemory) :
    ∀ s', ¬ Step Program.pureMem s s' := by
  intro s' hStep
  cases hStep with
  | exec hrun _ _ => rw [h] at hrun; cases hrun
  | exec_svc hrun _ _ => rw [h] at hrun; cases hrun
  | halt_unmapped hrun _ => rw [h] at hrun; cases hrun

public theorem not_isWrongState_exited {s : State} {code : BitVec 64} (h : s.status = .Exited code) :
    ¬ IsWrongState s := by
  rintro (hH | hP | ⟨_, hE⟩ | ⟨hR, _⟩)
  · rw [h] at hH; cases hH
  · rw [h] at hP; cases hP
  · rw [h] at hE; cases hE
  · rw [h] at hR; cases hR

public theorem not_isWrongState_oom {s : State} (h : s.status = .OutOfMemory) :
    ¬ IsWrongState s := by
  rintro (hH | hP | ⟨_, hE⟩ | ⟨hR, _⟩)
  · rw [h] at hH; cases hH
  · rw [h] at hP; cases hP
  · rw [h] at hE; cases hE
  · rw [h] at hR; cases hR

public theorem terminated_of_exited {s : State} {code : BitVec 64} (h : s.status = .Exited code) :
    ProcessTerminatedOutcome s (ProcessOutcome.ofOsState code s.os) :=
  Or.inl ⟨code, h, rfl⟩

public theorem exec_movz_x (s : State) (rd : Reg) (imm16 : BitVec 16) (shift : Nat) :
    execInstPure (.moveWide .W64 .MOVZ rd imm16 shift) s =
      (s.writeReg64 rd (imm16.zeroExtend 64 <<< shift)).advancePC := by
  simp [execInstPure, execMoveWide, CpuState.writeReg]

public theorem exec_movz_x_eq (s : State) (rd : Reg) (imm16 : BitVec 16) (shift : Nat)
    (v : BitVec 64) (hv : imm16.zeroExtend 64 <<< shift = v) :
    execInstPure (.moveWide .W64 .MOVZ rd imm16 shift) s =
      (s.writeReg64 rd v).advancePC := by
  rw [exec_movz_x, hv]

public theorem exec_strb_imm (s : State) (rt rn : Reg) (off : BitVec 64)
    (hrn : rn ≠ Reg.sp)
    (hwr : s.mem.canWrite (s.readReg64 rn + off) 1 = true) :
    execInstPure (.str .B8 rt (.Offset rn off)) s =
      (s.setMem (s.mem.write8 (s.readReg64 rn + off) ((s.readReg64 rt).setWidth 8))).advancePC := by
  have hsp : checkAddrSPAligned s (.Offset rn off) = true := by
    cases rn
    case sp => exact absurd rfl hrn
    all_goals rfl
  simp [execInstPure, execStr, evalAddrMode, hsp, hwr, Mem.writeSized]

public theorem exec_ldrb_imm (s : State) (rt rn : Reg) (off : BitVec 64)
    (hrn : rn ≠ Reg.sp)
    (hrd : s.mem.canRead (s.readReg64 rn + off) 1 = true) :
    execInstPure (.ldr .W32 .B8 false rt (.Offset rn off)) s =
      (s.writeReg64 rt ((s.mem.read8 (s.readReg64 rn + off)).zeroExtend 64)).advancePC := by
  have hsp : checkAddrSPAligned s (.Offset rn off) = true := by
    cases rn
    case sp => exact absurd rfl hrn
    all_goals rfl
  simp only [execInstPure, execLdr, evalAddrMode, hsp, hrd, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, CpuState.writeReg, Mem.readSized]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have hlt : (s.mem.read8 (s.readReg64 rn + off)).toNat < 2 ^ 64 :=
    Nat.lt_trans (s.mem.read8 _).isLt (by omega)
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

public theorem exec_and_x0_1 (s : State) :
    execInstPure (.logicalImm .W64 .AND Reg.x0 Reg.x0 1#64) s =
      (s.writeReg64 Reg.x0 (s.readReg64 Reg.x0 &&& 1#64)).advancePC := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.writeReg]

public theorem exec_add_imm_x (s : State) (rd rn : Reg) (imm12 : BitVec 12) (sh : Bool) :
    execInstPure (.addSubImm .W64 .ADD rd rn imm12 sh) s =
      (s.writeReg64 rd (s.readReg64 rn + (if sh then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64))).advancePC := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg]

public theorem exec_add_imm_x_eq (s : State) (rd rn : Reg) (imm12 : BitVec 12) (sh : Bool)
    (v : BitVec 64) (hv : (if sh then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v) :
    execInstPure (.addSubImm .W64 .ADD rd rn imm12 sh) s =
      (s.writeReg64 rd (s.readReg64 rn + v)).advancePC := by
  rw [exec_add_imm_x, hv]

public theorem exec_b_imm (s : State) (off : BitVec 64) :
    execInstPure (.b off) s = s.setPC (s.pc + off) := by
  simp [execInstPure]

public theorem read8_write8_eq (m : Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Mem.read8, Mem.write8]

public theorem read8_write8_ne (m : Memory) {a b : BitVec 64} (hne : a ≠ b) (v : BitVec 8) :
    (m.write8 b v).read8 a = m.read8 a := by
  simp [Mem.read8, Mem.write8, hne]

public theorem pc_writeReg64_adv (s : State) (r : Reg) (v : BitVec 64) :
    ((s.writeReg64 r v).advancePC).pc = s.pc + 4#64 := rfl

public theorem pc_setMem_adv (s : State) (m : Memory) :
    ((s.setMem m).advancePC).pc = s.pc + 4#64 := rfl

public theorem pc_wrapSvc_retVal (s : State) (m : Memory) (os : LinuxOsState) (ret : BitVec 64) :
    (wrapSvcState s (applySyscallResult s (.retVal m os ret))).pc = s.pc + 4#64 := rfl

public theorem readReg64_writeReg64_eq (s : State) {r : Reg}
    (hne : r ≠ Reg.xzr ∧ r ≠ Reg.gpr 31#5) (v : BitVec 64) :
    ((s.writeReg64 r v).advancePC).readReg64 r = v := by
  cases r with
  | gpr n =>
      have h31 : n ≠ 31#5 := fun h => hne.2 (congrArg Reg.gpr h)
      simp [CpuState.readReg64, CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write, h31]
  | sp => rfl
  | xzr => exact absurd rfl hne.1

public theorem readReg64_writeReg64_ne (s : State) {r1 r2 : Reg} (hne : r1 ≠ r2) (v : BitVec 64) :
    ((s.writeReg64 r2 v).advancePC).readReg64 r1 = s.readReg64 r1 := by
  cases r1 <;> cases r2
  case gpr.gpr n1 n2 =>
    have hne' : n1 ≠ n2 := fun h => hne (congrArg Reg.gpr h)
    by_cases h1 : n1 = 31#5 <;> by_cases h2 : n2 = 31#5 <;>
      simp [CpuState.readReg64, CpuState.writeReg64, CpuState.advancePC,
        RegFile.read, RegFile.write, h1, h2, hne']
  all_goals first | rfl | exact absurd rfl hne

public theorem readReg64_wrapSvc_retVal_ne (s : State) (m : Memory) (os : LinuxOsState)
    (ret : BitVec 64) {r : Reg} (hne : r ≠ Reg.x0) :
    (wrapSvcState s (applySyscallResult s (.retVal m os ret))).readReg64 r = s.readReg64 r := by
  cases r with
  | gpr n =>
      have hne' : n ≠ 0#5 := fun h => hne (congrArg Reg.gpr h)
      by_cases h31 : n = 31#5 <;>
        simp [wrapSvcState, CpuState.readReg64, RegFile.read, RegFile.write,
          SyscallResult.retVal, h31, hne']
  | sp => rfl
  | xzr => rfl

@[expose] public def pilotWitnessInputs : ProcessInputs :=
  { argv := [[0x70#8]]
    envp := []
    stdin := []
    dirs := []
    files := []
    init :=
      { stackTop := BitVec.ofNat 64 TASK_SIZE
        stackSize := 0x800000
        physMemAvail := 0x10000
        auxv := { randomBytes := List.replicate 16 0#8, hwcap := arm64Assumptions.hwcapMask } } }

public theorem pilotWitnessInputs_valid : pilotWitnessInputs.Valid := by
  decide +kernel

public theorem withPhysMem_valid {inputs : ProcessInputs} (hv : inputs.Valid) (m : Nat) :
    (withPhysMem m inputs).Valid := by
  rcases hv with ⟨⟨a1, a2, a3, a4, a5⟩, ⟨hAux, ⟨s1, s2, s3, s4, s5, s6⟩, hRlim⟩, ⟨f1, f2, f3, f4, f5⟩⟩
  exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨hAux, ⟨s1, s2, s3, s4, s5, s6⟩, hRlim⟩, ⟨f1, f2, f3, f4, f5⟩⟩

end Equivalence.Testing
