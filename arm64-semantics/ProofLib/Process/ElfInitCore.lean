/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Elf64
public import AsmCore.Process.Assumptions
public import ProofLib.Object.TypesCore
public import ProofLib.Pure.Bytes

/-!
# ISA-Agnostic ELF64 Process Initialization & `execve(2)` Stack Geometry (`ProofLib.Process.ElfInitCore`)

- **Layer / Role**: Untrusted, pure, ISA-agnostic process initialization infrastructure
  (`ProofLib.Process`, depending only on `AsmCore.Process.{Elf64,Assumptions}`,
  `ProofLib.Object.TypesCore`, and `ProofLib.Pure.Bytes` — zero ISA-specific and zero
  `Iris` imports).
- **Purpose & Key Exports**:
  1. Pure NUL-terminated C-string packing (`cstrTotalBytes`, `cstrFlatBytes`, `cstrAddrsFrom`,
     `packCStringList_eq`, `cstrFlatBytes_split_getElem`).
  2. Linux `execve(2)` initial stack geometry parameterized over `cfg : AsmCore.Process.ElfArchConfig`
     (`execveStackBaseNat`, `execveStackBase`, `execveUpperRawLenFor`, `execveInfoLenFor`,
     `execveInfoBaseNatFor`, `execveRandomAddrFor`, `execvePlatformAddrFor`, `execveArgvStrBaseFor`,
     `execveArgvAddrsFor`, `execveEnvpStrBaseFor`, `execveEnvpAddrsFor`, `execveExecfnAddrFor`,
     `execveFixedAuxvEntriesFor`, `execveAuxvEntriesFor`, `scanAuxvPairs`, `execveTableWordCount`,
     `execveInitialSpNatFor`, `execveInitialSpFor`, `execveStackCapFor`, `execveArgvPtr`,
     `execveEnvpPtr`, `execveAuxvPtr`, `execveTableWordsFor`, `execveInfoBytesFor`,
     `execveFrameBytesFor`).
  3. `buildInitialStackFor` arithmetic & non-vacuity (`execve_frame_budget_for`,
     `buildInitialStackFor_eq_ok`, `execve_nat_bounds_for`, `execveInitialSp_aligned16_for`,
     `execveRandomAddr_aligned16_for`, `sp_and_neg16_eq_self`, `execveStackCap_ge_0x5ff000_for`,
     `execveStackCap_ge_0x10000_for`, `argv_envp_count_bounds_for`).
  4. ELF64 header summary checkers (`computePhdrStep`, `computePhdrLoop`, `computePhdrAndBrk`,
     `parseFor_props`, `parseFor_hdr_summary`, `checkElfHeaderAndParseFor`,
     `checkElfHeaderAndParseFor_sound`).
  5. Auxiliary-vector scanning (`scanAuxvPairs_of_not_mem`, `scanAuxvPairs_of_mem_pairwise`,
     `execveAuxvEntries_pairwise_tags_for`, `execveAuxvEntries_tag_ne_zero_for`,
     `execveAuxvEntries_no_vdso_for`, `scanAuxvPairs_execveAuxvEntries_for`) and
     `loadCellAt_above_brk_for`.
-/

set_option autoImplicit false

public section

namespace ElfInitCore

open AsmCore AsmCore.Process

/-! ## 1. Pure C-String Packing & `execve(2)` Stack Geometry -/

/-- Total byte length of NUL-terminated byte strings in `strs`. -/
@[expose] def cstrTotalBytes : List (List (BitVec 8)) → Nat
  | [] => 0
  | s :: ss => (s.length + 1) + cstrTotalBytes ss

/-- Concatenated NUL-terminated byte strings for `strs`. -/
@[expose] def cstrFlatBytes : List (List (BitVec 8)) → List (BitVec 8)
  | [] => []
  | s :: ss => (s ++ [0#8]) ++ cstrFlatBytes ss

/-- Virtual addresses of each NUL-terminated string when packed sequentially from `baseAddr + off`. -/
@[expose] def cstrAddrsFrom (baseAddr : BitVec 64) (off : Nat) :
    List (List (BitVec 8)) → List (BitVec 64)
  | [] => []
  | s :: ss => (baseAddr + BitVec.ofNat 64 off) :: cstrAddrsFrom baseAddr (off + (s.length + 1)) ss

theorem foldl_cstr_len_paren (strs : List (List (BitVec 8))) (acc : Nat) :
    strs.foldl (fun n s => n + (s.length + 1)) acc = acc + cstrTotalBytes strs := by
  induction strs generalizing acc with
  | nil => simp [cstrTotalBytes]
  | cons s ss ih =>
    simp only [List.foldl_cons, cstrTotalBytes]
    rw [ih]; omega

theorem foldl_cstr_len_flat (strs : List (List (BitVec 8))) (acc : Nat) :
    strs.foldl (fun n s => n + s.length + 1) acc = acc + cstrTotalBytes strs := by
  induction strs generalizing acc with
  | nil => simp [cstrTotalBytes]
  | cons s ss ih =>
    simp only [List.foldl_cons, cstrTotalBytes]
    rw [ih]; omega

private theorem packCStringList_loop (baseAddr : BitVec 64) (strs : List (List (BitVec 8)))
    (off : Nat) (accBytes : List (BitVec 8)) (accAddrs : List (BitVec 64)) :
    strs.foldl
      (fun (off, accBytes, accAddrs) s =>
        let entry := s ++ [0#8]
        let addr := baseAddr + BitVec.ofNat 64 off
        (off + entry.length, accBytes ++ entry, accAddrs ++ [addr]))
      (off, accBytes, accAddrs) =
    (off + cstrTotalBytes strs,
     accBytes ++ cstrFlatBytes strs,
     accAddrs ++ cstrAddrsFrom baseAddr off strs) := by
  induction strs generalizing off accBytes accAddrs with
  | nil => simp [cstrTotalBytes, cstrFlatBytes, cstrAddrsFrom]
  | cons s ss ih =>
    rw [List.foldl_cons]
    dsimp only
    rw [ih]
    simp only [List.length_append, List.length_singleton, cstrTotalBytes, cstrFlatBytes,
      cstrAddrsFrom, List.append_assoc, List.singleton_append]
    congr 1
    omega

theorem packCStringList_eq (baseAddr : BitVec 64) (strs : List (List (BitVec 8))) :
    packCStringList baseAddr strs =
      (cstrTotalBytes strs, cstrFlatBytes strs, cstrAddrsFrom baseAddr 0 strs) := by
  unfold packCStringList
  rw [packCStringList_loop]
  simp

@[simp]
theorem length_cstrFlatBytes (strs : List (List (BitVec 8))) :
    (cstrFlatBytes strs).length = cstrTotalBytes strs := by
  induction strs with
  | nil => rfl
  | cons s ss ih =>
    simp only [cstrFlatBytes, cstrTotalBytes, List.length_append, List.length_singleton, ih]

@[simp]
theorem length_cstrAddrsFrom (baseAddr : BitVec 64) (off : Nat) (strs : List (List (BitVec 8))) :
    (cstrAddrsFrom baseAddr off strs).length = strs.length := by
  induction strs generalizing off with
  | nil => rfl
  | cons s ss ih => simp [cstrAddrsFrom, ih]

theorem cstrFlatBytes_split_getElem (baseAddr : BitVec 64) (off : Nat)
    (strs : List (List (BitVec 8))) {i : Nat} (hi : i < strs.length) :
    ∃ pre post : List (BitVec 8),
      cstrFlatBytes strs = pre ++ (strs[i] ++ [0#8]) ++ post ∧
      (cstrAddrsFrom baseAddr off strs)[i]'(by rw [length_cstrAddrsFrom]; exact hi) =
        baseAddr + BitVec.ofNat 64 (off + pre.length) ∧
      pre.length + (strs[i].length + 1) + post.length = cstrTotalBytes strs := by
  induction strs generalizing off i with
  | nil => cases hi
  | cons s ss ih =>
    cases i with
    | zero =>
      refine ⟨[], cstrFlatBytes ss, ?_, ?_, ?_⟩
      · simp [cstrFlatBytes]
      · simp [cstrAddrsFrom]
      · simp [cstrTotalBytes, length_cstrFlatBytes]
    | succ j =>
      have hj : j < ss.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨pre', post', hflat, haddr, hlen⟩ := ih (off + (s.length + 1)) hj
      refine ⟨(s ++ [0#8]) ++ pre', post', ?_, ?_, ?_⟩
      · simp only [cstrFlatBytes, List.getElem_cons_succ, List.append_assoc] at hflat ⊢
        rw [hflat]
      · simp only [cstrAddrsFrom, List.getElem_cons_succ]
        rw [haddr]
        congr 1
        apply congrArg (BitVec.ofNat 64)
        simp only [List.length_append, List.length_singleton]
        omega
      · simp only [List.getElem_cons_succ, cstrTotalBytes, List.length_append, List.length_singleton]
        omega

/-- Natural-number base address `stackTop - stackSize` of the initial user stack mapping. -/
@[expose] def execveStackBaseNat (inputs : ProcessInputs) : Nat :=
  inputs.init.stackTop.toNat - inputs.init.stackSize

/-- Virtual base address `stackTop - stackSize` of the initial user stack mapping. -/
@[expose] def execveStackBase (inputs : ProcessInputs) : BitVec 64 :=
  BitVec.ofNat 64 (execveStackBaseNat inputs)

/-- Byte length of the upper string/sentinel block (`argv` + `envp` + `execfn` + 8-byte sentinel). -/
@[expose] def execveStrBlockLen (inputs : ProcessInputs) : Nat :=
  inputs.argv.foldl (fun n s => n + s.length + 1) 0 +
  inputs.envp.foldl (fun n s => n + s.length + 1) 0 +
  (inputs.execfn ++ [0#8]).length + (List.replicate 8 0#8).length

/-- Zero padding bytes placed between `AT_RANDOM + 16` and `AT_PLATFORM` (`0` on Linux, `< 16` on QEMU). -/
@[expose] def execveInfoPadBelowFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : Nat :=
  (stackInfoPadding inputs.init.stackTop.toNat (execveStrBlockLen inputs)
    cfg.platformBytes.length inputs.init.stackLayout).1

/-- Zero padding bytes placed between `AT_PLATFORM + len` and `argv[0]` (`< 4112` on Linux, `0` on QEMU). -/
@[expose] def execveInfoPadAboveFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : Nat :=
  (stackInfoPadding inputs.init.stackTop.toNat (execveStrBlockLen inputs)
    cfg.platformBytes.length inputs.init.stackLayout).2

/-- Total byte length of the upper info block `[infoBase, stackTop)`. -/
@[expose] def execveInfoLenFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : Nat :=
  16 + execveInfoPadBelowFor cfg inputs + cfg.platformBytes.length +
    execveInfoPadAboveFor cfg inputs + execveStrBlockLen inputs

/-- Natural-number start `stackTop - execveInfoLenFor cfg inputs` of the upper info block. -/
@[expose] def execveInfoBaseNatFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : Nat :=
  inputs.init.stackTop.toNat - execveInfoLenFor cfg inputs

/-- Base address of the upper info block (also the `AT_RANDOM` 16-byte buffer address). -/
@[expose] def execveRandomAddrFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : BitVec 64 :=
  BitVec.ofNat 64 (execveInfoBaseNatFor cfg inputs)

/-- Address of the `AT_PLATFORM` string in the initial stack frame. -/
@[expose] def execvePlatformAddrFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : BitVec 64 :=
  execveRandomAddrFor cfg inputs + BitVec.ofNat 64 (16 + execveInfoPadBelowFor cfg inputs)

/-- Base address of the packed `argv` C-strings in the initial stack frame. -/
@[expose] def execveArgvStrBaseFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : BitVec 64 :=
  execvePlatformAddrFor cfg inputs +
    BitVec.ofNat 64 (cfg.platformBytes.length + execveInfoPadAboveFor cfg inputs)

/-- Deterministic `argv[0..argc-1]` C-string pointers placed on the initial stack. -/
@[expose] def execveArgvAddrsFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : List (BitVec 64) :=
  (packCStringList (execveArgvStrBaseFor cfg inputs) inputs.argv).2.2

/-- Base address of the packed `envp` C-strings in the initial stack frame. -/
@[expose] def execveEnvpStrBaseFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : BitVec 64 :=
  execveArgvStrBaseFor cfg inputs +
    BitVec.ofNat 64 (packCStringList (execveArgvStrBaseFor cfg inputs) inputs.argv).1

/-- Deterministic `envp[0..envc-1]` C-string pointers placed on the initial stack. -/
@[expose] def execveEnvpAddrsFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : List (BitVec 64) :=
  (packCStringList (execveEnvpStrBaseFor cfg inputs) inputs.envp).2.2

/-- Deterministic `AT_EXECFN` C-string pointer placed on the initial stack. -/
@[expose] def execveExecfnAddrFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : BitVec 64 :=
  execveEnvpStrBaseFor cfg inputs +
    BitVec.ofNat 64 (packCStringList (execveEnvpStrBaseFor cfg inputs) inputs.envp).1

/-- Fixed 18 non-null Linux auxiliary-vector `(tag, val)` entries emitted by `buildInitialStackFor`. -/
@[expose] def execveFixedAuxvEntriesFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  [ (AuxvTag.phdr,     phdrAddr)
  , (AuxvTag.phent,    BitVec.ofNat 64 phent)
  , (AuxvTag.phnum,    BitVec.ofNat 64 phnum)
  , (AuxvTag.pagesz,   BitVec.ofNat 64 Obj.pageSize)
  , (AuxvTag.base,     0#64)
  , (AuxvTag.flags,    0#64)
  , (AuxvTag.entry,    entryAddr)
  , (AuxvTag.uid,      inputs.init.auxv.uid)
  , (AuxvTag.euid,     inputs.init.auxv.euid)
  , (AuxvTag.gid,      inputs.init.auxv.gid)
  , (AuxvTag.egid,     inputs.init.auxv.egid)
  , (AuxvTag.platform, execvePlatformAddrFor cfg inputs)
  , (AuxvTag.hwcap,    inputs.init.auxv.hwcap)
  , (AuxvTag.clktck,   100#64)
  , (AuxvTag.secure,   inputs.init.auxv.secure)
  , (AuxvTag.random,   execveRandomAddrFor cfg inputs)
  , (AuxvTag.hwcap2,   inputs.init.auxv.hwcap2)
  , (AuxvTag.execfn,   execveExecfnAddrFor cfg inputs) ]

/-- All non-null `(tag, val)` auxiliary-vector entries preceding the terminal `(AT_NULL, 0)` pair. -/
@[expose] def execveAuxvEntriesFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  execveFixedAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++ inputs.init.auxv.extra

/-- Scan an auxiliary-vector `(tag, val)` list for `tag`, defaulting to `0#64` when absent
    (matching libc `aux[]` population loops over unique non-null tags). -/
@[expose] def scanAuxvPairs (pairs : List (BitVec 64 × BitVec 64)) (tag : BitVec 64) : BitVec 64 :=
  pairs.foldl (fun acc p => if p.1 == tag then p.2 else acc) 0#64

/-- Number of unpadded 64-bit descriptor words (`argc`, `argv`, `NULL`, `envp`, `NULL`, `auxv`, `AT_NULL`). -/
@[expose] def execveTableWordCount (inputs : ProcessInputs) : Nat :=
  3 + inputs.argv.length + inputs.envp.length +
    2 * (19 + inputs.init.auxv.extra.length)

/-- Zero alignment bytes (`< 16`) placed between `(AT_NULL, 0)` and `infoBase` so `sp % 16 == 0`. -/
@[expose] def execveTablePadLenFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : Nat :=
  (execveInfoBaseNatFor cfg inputs - 8 * execveTableWordCount inputs) % 16

/-- Total byte length of `[sp, infoBase)` (`8 * execveTableWordCount + execveTablePadLenFor`). -/
@[expose] def execveTableBytesLenFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : Nat :=
  8 * execveTableWordCount inputs + execveTablePadLenFor cfg inputs

/-- Natural-number initial stack pointer built by `buildInitialStackFor`. -/
@[expose] def execveInitialSpNatFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : Nat :=
  execveInfoBaseNatFor cfg inputs - execveTableBytesLenFor cfg inputs

/-- Initial 16-byte-aligned user stack pointer built by `buildInitialStackFor`. -/
@[expose] def execveInitialSpFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : BitVec 64 :=
  BitVec.ofNat 64 (execveInitialSpNatFor cfg inputs)

/-- Uninitialized RW stack headroom capacity `sp - stackBase` below the initial stack pointer. -/
@[expose] def execveStackCapFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : Nat :=
  (execveInitialSpFor cfg inputs).toNat - execveStackBaseNat inputs

/-- Pointer `sp + 8` to the `argv[0..argc]` pointer array on the initial stack. -/
@[expose] def execveArgvPtr (sp : BitVec 64) : BitVec 64 :=
  sp + 8#64

/-- Pointer `sp + 8 * (argc + 2)` to the `envp[0..envc]` pointer array on the initial stack. -/
@[expose] def execveEnvpPtr (sp : BitVec 64) (inputs : ProcessInputs) : BitVec 64 :=
  sp + BitVec.ofNat 64 (8 * (inputs.argv.length + 2))

/-- Pointer `sp + 8 * (argc + envc + 3)` to the `auxv` `(tag, val)` array on the initial stack. -/
@[expose] def execveAuxvPtr (sp : BitVec 64) (inputs : ProcessInputs) : BitVec 64 :=
  sp + BitVec.ofNat 64 (8 * (inputs.argv.length + inputs.envp.length + 3))

/-- Sequence of unpadded 64-bit descriptor table words starting at `sp`. -/
@[expose] def execveTableWordsFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 64) :=
  let hdr := [BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrsFor cfg inputs ++ [0#64] ++
    execveEnvpAddrsFor cfg inputs ++ [0#64]
  let auxPairs := execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++ [(AuxvTag.null, 0#64)]
  let auxWords := auxPairs.flatMap fun (t, v) => [t, v]
  hdr ++ auxWords

/-- Table bytes at `[sp, infoBase)` including the `< 16` trailing alignment zero bytes. -/
@[expose] def execveTableBytesFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 8) :=
  (execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8) ++
    List.replicate (execveTablePadLenFor cfg inputs) 0#8

/-- Upper info-block byte payload at `[infoBase, stackTop)`. -/
@[expose] def execveInfoBytesFor (cfg : ElfArchConfig) (inputs : ProcessInputs) : List (BitVec 8) :=
  let padBelow := execveInfoPadBelowFor cfg inputs
  let padAbove := execveInfoPadAboveFor cfg inputs
  let argvBytes := (packCStringList (execveArgvStrBaseFor cfg inputs) inputs.argv).2.1
  let envpBytes := (packCStringList (execveEnvpStrBaseFor cfg inputs) inputs.envp).2.1
  inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
    cfg.platformBytes ++ List.replicate padAbove 0#8 ++ argvBytes ++ envpBytes ++
    (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8

/-- Complete initialized byte payload at `[sp, stackTop)` built by `buildInitialStackFor`. -/
@[expose] def execveFrameBytesFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 8) :=
  execveTableBytesFor cfg inputs phdrAddr phent phnum entryAddr ++
    execveInfoBytesFor cfg inputs

/-! ## 2. `buildInitialStackFor` Arithmetic & Non-Vacuity -/

theorem alignUp16_bounds (n : Nat) :
    n ≤ alignUp16 n ∧ alignUp16 n ≤ n + 15 ∧ alignUp16 n % 16 = 0 := by
  unfold alignUp16; omega

theorem argLimit_le_quarter {stackSize : Nat} (hfloor : STK_LIM ≤ stackSize) :
    argLimit stackSize ≤ stackSize / 4 := by
  unfold argLimit ARG_MAX STK_LIM at *; omega

@[simp]
theorem length_execveArgvAddrsFor (cfg : ElfArchConfig) (inputs : ProcessInputs) :
    (execveArgvAddrsFor cfg inputs).length = inputs.argv.length := by
  unfold execveArgvAddrsFor
  rw [packCStringList_eq]
  exact length_cstrAddrsFrom _ _ _

@[simp]
theorem length_execveEnvpAddrsFor (cfg : ElfArchConfig) (inputs : ProcessInputs) :
    (execveEnvpAddrsFor cfg inputs).length = inputs.envp.length := by
  unfold execveEnvpAddrsFor
  rw [packCStringList_eq]
  exact length_cstrAddrsFrom _ _ _

@[simp]
theorem length_execveFixedAuxvEntriesFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveFixedAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr).length = 18 := rfl

@[simp]
theorem length_execveAuxvEntriesFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr).length =
      18 + inputs.init.auxv.extra.length := by
  simp [execveAuxvEntriesFor]

theorem length_flatMap_pair_words (ps : List (BitVec 64 × BitVec 64)) :
    (ps.flatMap fun (t, v) => [t, v]).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem length_flatMap_bytesLE8 (ws : List (BitVec 64)) :
    (ws.flatMap (Obj.bytesLE 8)).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, AtomSep.Pure.bytesLE_length, ih]
    omega

theorem length_execveTableWordsFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr).length =
      execveTableWordCount inputs := by
  unfold execveTableWordsFor execveTableWordCount
  have haux :
      (List.flatMap (fun (x : BitVec 64 × BitVec 64) => [x.1, x.2])
        (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++ [(AuxvTag.null, 0#64)])).length =
      2 * (19 + inputs.init.auxv.extra.length) := by
    rw [length_flatMap_pair_words, List.length_append, length_execveAuxvEntriesFor]
    simp; omega
  simp only [List.length_append, List.length_singleton, length_execveArgvAddrsFor,
    length_execveEnvpAddrsFor, haux]
  omega

theorem length_execveTableBytesFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveTableBytesFor cfg inputs phdrAddr phent phnum entryAddr).length =
      execveTableBytesLenFor cfg inputs := by
  unfold execveTableBytesFor execveTableBytesLenFor
  rw [List.length_append, length_flatMap_bytesLE8, length_execveTableWordsFor, List.length_replicate]

theorem execveTablePadLenFor_lt16 (cfg : ElfArchConfig) (inputs : ProcessInputs) :
    execveTablePadLenFor cfg inputs < 16 :=
  Nat.mod_lt _ (by decide)

theorem stackInfoPadding_bounds {top strBlockLen platformLen : Nat} {lay : StackInfoLayout}
    (hlay : lay.Valid) :
    (stackInfoPadding top strBlockLen platformLen lay).1 +
      (stackInfoPadding top strBlockLen platformLen lay).2 ≤ Obj.pageSize + 15 := by
  cases lay with
  | qemu =>
    unfold stackInfoPadding
    have := alignUp16_bounds (platformLen + strBlockLen)
    unfold Obj.pageSize
    dsimp only
    omega
  | linux s =>
    unfold StackInfoLayout.Valid Obj.pageSize at hlay
    unfold stackInfoPadding Obj.pageSize
    dsimp only
    omega

theorem length_execveInfoBytesFor (cfg : ElfArchConfig) {inputs : ProcessInputs}
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (execveInfoBytesFor cfg inputs).length = execveInfoLenFor cfg inputs := by
  unfold execveInfoBytesFor execveInfoLenFor execveStrBlockLen
  dsimp only
  rw [packCStringList_eq, packCStringList_eq]
  simp only [List.length_append, hrand, List.length_replicate,
    length_cstrFlatBytes, List.length_cons, List.length_nil]
  rw [foldl_cstr_len_flat, foldl_cstr_len_flat]
  omega

theorem length_execveFrameBytesFor (cfg : ElfArchConfig) {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (execveFrameBytesFor cfg inputs phdrAddr phent phnum entryAddr).length =
      execveTableBytesLenFor cfg inputs + execveInfoLenFor cfg inputs := by
  unfold execveFrameBytesFor
  rw [List.length_append, length_execveTableBytesFor, length_execveInfoBytesFor cfg hrand]

theorem execve_frame_budget_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (hplat : cfg.platformBytes.length ≤ 8)
    (hv : ProcessInputs.ValidFor assump inputs) :
    execveTableBytesLenFor cfg inputs + execveInfoLenFor cfg inputs ≤
      4600 + inputs.init.stackSize / 4 ∧
    4600 + inputs.init.stackSize / 4 + 0x5fe000 ≤ inputs.init.stackSize := by
  rcases hv with ⟨hargs, ⟨hauxv, hstk, _⟩, _⟩
  have htot := hargs.total
  have hextra := hauxv.extra_le
  have hfloor := hstk.size_floor
  have hlim := argLimit_le_quarter hfloor
  have harg_eq : argBytes inputs =
      (inputs.execfn.length + 1) + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp +
        8 * (inputs.argv.length + inputs.envp.length) := by
    unfold argBytes
    rw [foldl_cstr_len_paren, foldl_cstr_len_paren]
    omega
  have hstr : execveStrBlockLen inputs =
      8 + (inputs.execfn.length + 1) +
        cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp := by
    unfold execveStrBlockLen
    rw [foldl_cstr_len_flat, foldl_cstr_len_flat]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hpads : execveInfoPadBelowFor cfg inputs + execveInfoPadAboveFor cfg inputs ≤ Obj.pageSize + 15 :=
    stackInfoPadding_bounds hstk.layout_valid
  have hpage : Obj.pageSize = 4096 := rfl
  have hinfo : execveInfoLenFor cfg inputs ≤
      4143 + (inputs.execfn.length + 1) + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp := by
    unfold execveInfoLenFor; omega
  have htw : execveTableWordCount inputs ≤ 53 + inputs.argv.length + inputs.envp.length := by
    unfold execveTableWordCount; omega
  have htpad : execveTablePadLenFor cfg inputs < 16 := execveTablePadLenFor_lt16 cfg inputs
  have htbl : execveTableBytesLenFor cfg inputs ≤ 439 + 8 * (inputs.argv.length + inputs.envp.length) := by
    unfold execveTableBytesLenFor; omega
  unfold STK_LIM at hfloor
  omega

theorem inputPathValid_no_slash_dotdot {p : String} (hp : InputPathValid p) :
    (hasLeadingSlash p || hasDotDot p) = false := by
  rcases hp with ⟨hlead, _, hsegs⟩
  simp only [hlead, Bool.false_or, hasDotDot]
  cases hc : (splitSlash p).contains ".."
  · rfl
  · exfalso
    have hmem : ".." ∈ splitSlash p := List.contains_iff_mem.mp hc
    exact (hsegs ".." hmem).2.2.1 rfl

/-- Under `ProcessInputs.ValidFor assump inputs` and `img.brkStart.toNat ≤ execveStackBaseNat inputs`,
    `buildInitialStackFor cfg img inputs` succeeds with `(execveInitialSpFor cfg inputs, stackRegion)`. -/
theorem buildInitialStackFor_eq_ok {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {img : ElfImage} {inputs : ProcessInputs}
    (hplat : cfg.platformBytes.length ≤ 8)
    (hvalid : ProcessInputs.ValidFor assump inputs)
    (hbrk : img.brkStart.toNat ≤ execveStackBaseNat inputs) :
    buildInitialStackFor cfg img inputs =
      .ok (execveInitialSpFor cfg inputs,
        { start := execveInitialSpFor cfg inputs
          perm  := Perm.rw
          bytes := execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry }) := by
  rcases hvalid with ⟨hargs, ⟨hauxv, hstk, hrlim⟩, hfs⟩
  have hbud := execve_frame_budget_for hplat ⟨hargs, ⟨hauxv, hstk, hrlim⟩, hfs⟩
  have hrand : (inputs.init.auxv.randomBytes.length != 16) = false := by
    rw [hauxv.random16]; rfl
  have hargv_nul : inputs.argv.any (fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]
    intro s hs
    cases hc : s.contains 0#8
    · simp
    · exact False.elim (hargs.no_nul.1 s hs (List.contains_iff_mem.mp hc))
  have henvp_nul : inputs.envp.any (fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]
    intro s hs
    cases hc : s.contains 0#8
    · simp
    · exact False.elim (hargs.no_nul.2.1 s hs (List.contains_iff_mem.mp hc))
  have hexec_nul : inputs.execfn.contains 0#8 = false := by
    cases hc : inputs.execfn.contains 0#8
    · rfl
    · exact False.elim (hargs.no_nul.2.2 (List.contains_iff_mem.mp hc))
  have hstk_nz : inputs.init.stackSize ≠ 0 := by
    have := hstk.size_floor; unfold STK_LIM at this; omega
  have hpage : (inputs.init.stackTop.toNat % Obj.pageSize != 0 ||
      inputs.init.stackSize == 0 ||
      inputs.init.stackSize % Obj.pageSize != 0) = false := by
    rw [hstk.top_aligned.1, hstk.size_aligned.1]
    simp [hstk_nz]
  have hunder : ¬ (inputs.init.stackSize > inputs.init.stackTop.toNat) := by
    have := hstk.size_aligned.2; omega
  have hbrk_not : ¬ (img.brkStart.toNat > inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    unfold execveStackBaseNat at hbrk; omega
  have hshift_le : (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) < Obj.pageSize := by
    have hlv := hstk.layout_valid
    cases hlay : inputs.init.stackLayout with
    | qemu => unfold Obj.pageSize; decide
    | linux s => rw [hlay] at hlv; exact hlv
  have hstr_le : ¬ (execveStrBlockLen inputs +
      (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) > inputs.init.stackSize) := by
    have hinfo_ge : execveStrBlockLen inputs ≤ execveInfoLenFor cfg inputs := by
      unfold execveInfoLenFor; omega
    have hpage_val : Obj.pageSize = 4096 := rfl
    omega
  have hinfo_le : ¬ (execveInfoLenFor cfg inputs > inputs.init.stackSize) := by omega
  have hunp_len :
      ((execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
        (Obj.bytesLE 8)).length = 8 * execveTableWordCount inputs := by
    rw [length_flatMap_bytesLE8, length_execveTableWordsFor]
  have hunp_le :
      ¬ ((execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
          (Obj.bytesLE 8)).length + (execveInfoBytesFor cfg inputs).length >
        inputs.init.stackSize := by
    rw [hunp_len, length_execveInfoBytesFor cfg hauxv.random16]
    unfold execveTableBytesLenFor at hbud
    omega
  have htot_le :
      ¬ (execveTableBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).length +
          (execveInfoBytesFor cfg inputs).length >
        inputs.init.stackSize := by
    rw [length_execveTableBytesFor, length_execveInfoBytesFor cfg hauxv.random16]
    omega
  have hshift_not : ¬ ((match inputs.init.stackLayout with | .linux s => s | .qemu => 0) ≥ Obj.pageSize) := by
    omega
  unfold buildInitialStackFor
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [hrand, hargv_nul, henvp_nul, hexec_nul, hpage, hunder,
    Bool.false_eq_true, ↓reduceIte]
  have hshift_red :
      (if (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) ≥ Obj.pageSize then
        Except.error "buildInitialStack: linux aslrShift must be < pageSize"
      else if img.brkStart.toNat > inputs.init.stackTop.toNat - inputs.init.stackSize then
        Except.error "buildInitialStack: stack overlaps image or brkStart"
      else if execveStrBlockLen inputs +
          (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) > inputs.init.stackSize then
        Except.error "buildInitialStack: argv/envp strings exceed stackSize"
      else if execveInfoLenFor cfg inputs > inputs.init.stackSize then
        Except.error "buildInitialStack: argv/envp strings exceed stackSize"
      else
        if ((execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
              (Obj.bytesLE 8)).length + (execveInfoBytesFor cfg inputs).length >
            inputs.init.stackSize then
          Except.error "buildInitialStack: initial stack frame exceeds stackSize"
        else
          let spUnaligned := execveInfoBaseNatFor cfg inputs -
            ((execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
              (Obj.bytesLE 8)).length
          let tablePadLen := spUnaligned % 16
          let tableBytes :=
            (execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
              (Obj.bytesLE 8) ++ List.replicate tablePadLen 0#8
          if tableBytes.length + (execveInfoBytesFor cfg inputs).length > inputs.init.stackSize then
            Except.error "buildInitialStack: initial stack frame exceeds stackSize"
          else
            Except.ok (BitVec.ofNat 64 (spUnaligned - tablePadLen),
              ({ start := BitVec.ofNat 64 (spUnaligned - tablePadLen)
                 perm  := Perm.rw
                 bytes := tableBytes ++ execveInfoBytesFor cfg inputs } : Snapshot.Region))) =
      Except.ok (execveInitialSpFor cfg inputs,
        { start := execveInitialSpFor cfg inputs
          perm  := Perm.rw
          bytes := execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry }) := by
    simp only [hshift_not, hbrk_not, hstr_le, hinfo_le, hunp_le, ↓reduceIte]
    have hpad_eq :
        (execveInfoBaseNatFor cfg inputs -
          ((execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
            (Obj.bytesLE 8)).length) % 16 = execveTablePadLenFor cfg inputs := by
      rw [hunp_len]; rfl
    have htbl_eq :
        (execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap (Obj.bytesLE 8) ++
          List.replicate
            ((execveInfoBaseNatFor cfg inputs -
              ((execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
                (Obj.bytesLE 8)).length) % 16) 0#8 =
        execveTableBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry := by
      rw [hpad_eq]; rfl
    rw [htbl_eq]
    simp only [htot_le, ↓reduceIte]
    have hsp_eq :
        execveInfoBaseNatFor cfg inputs -
            ((execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
              (Obj.bytesLE 8)).length -
          (execveInfoBaseNatFor cfg inputs -
            ((execveTableWordsFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
              (Obj.bytesLE 8)).length) % 16 =
        execveInitialSpNatFor cfg inputs := by
      rw [hunp_len]
      unfold execveInitialSpNatFor execveTableBytesLenFor execveTablePadLenFor
      omega
    rw [hsp_eq]
    rfl
  exact hshift_red

/-! ## 3. ELF Header Summary Checkers & `ElfImage.parseFor` Properties -/

theorem except_ite_err_ok {ε α : Type} {P : Prop} [Decidable P]
    {msg : ε} {k : Except ε α} {v : α}
    (h : (if P then Except.error msg else k) = Except.ok v) :
    ¬ P ∧ k = Except.ok v := by
  split at h
  · cases h
  · rename_i hnp; exact ⟨hnp, h⟩

theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : (m >>= f) = Except.ok v) :
    ∃ x, m = Except.ok x ∧ f x = Except.ok v := by
  cases m with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

/-- Extract an `ElfImage` witness when `(ElfImage.parseFor cfg elfBytes).isOk = true`. -/
theorem parseFor_ok_of_isOk {cfg : ElfArchConfig} {elfBytes : List (BitVec 8)}
    (h : (ElfImage.parseFor cfg elfBytes).isOk = true) :
    ∃ img, ElfImage.parseFor cfg elfBytes = .ok img := by
  cases hp : ElfImage.parseFor cfg elfBytes with
  | ok img => exact ⟨img, rfl⟩
  | error _ => simp [hp, Except.isOk, Except.toBool] at h

/-- Single-entry `O(1)` program-header summary step matching `parseProgramHeaderFor`
    on `(phdrVaddr, maxEnd)`. -/
@[expose] def computePhdrStep (ePhoff ePhBytes : Nat) (ph : List (BitVec 8))
    (accPhdr : BitVec 64) (accMaxEnd : Nat) : BitVec 64 × Nat :=
  let pType   := listReadU32LE ph 0
  let pOffset := listReadU64LE ph 8
  let pVaddr  := listReadU64LE ph 16
  let pFilesz := listReadU64LE ph 32
  let pMemsz  := listReadU64LE ph 40
  if pType == 6 then
    (BitVec.ofNat 64 pVaddr, accMaxEnd)
  else if pType == 1 && pMemsz != 0 then
    let pageStart    := pageAlignDown pVaddr
    let lead         := pVaddr - pageStart
    let pageEnd      := pageAlignUp (pVaddr + pMemsz)
    let fileMapStart := if decide (pOffset ≥ lead) && decide (pFilesz > 0) then pOffset - lead else pOffset
    let fileMapEnd   := pOffset + pFilesz
    let phdr' :=
      if accPhdr != 0#64 then accPhdr
      else if decide (fileMapStart ≤ ePhoff) && decide (ePhoff + ePhBytes ≤ fileMapEnd) then
        BitVec.ofNat 64 (pageStart + (ePhoff - fileMapStart) +
          (if fileMapStart == pOffset then lead else 0))
      else 0#64
    (phdr', Nat.max accMaxEnd pageEnd)
  else
    (accPhdr, accMaxEnd)

/-- Structural program-header table fold computing `(img.phdrVaddr, maxEnd)`. -/
@[expose] def computePhdrLoop (ePhoff ePhBytes : Nat) :
    Nat → List (BitVec 8) → BitVec 64 → Nat → BitVec 64 × Nat
  | 0, _, phdr, mx => (phdr, mx)
  | n + 1, phTable, phdr, mx =>
    let (phdr', mx') := computePhdrStep ePhoff ePhBytes phTable phdr mx
    computePhdrLoop ePhoff ePhBytes n (phTable.drop 56) phdr' mx'

/-- Fast `O(ePhnum)` computation of `(img.phdrVaddr, img.brkStart)` from the `64 + 56 * ePhnum`
    ELF64 header prefix `hdrBytes` alone. -/
@[expose] def computePhdrAndBrk (hdrBytes : List (BitVec 8)) : BitVec 64 × BitVec 64 :=
  let ePhoff := listReadU64LE hdrBytes 32
  let ePhnum := listReadU16LE hdrBytes 56
  let (phdr, mx) := computePhdrLoop ePhoff (ePhnum * 56) ePhnum (hdrBytes.drop 64) 0#64 0
  (phdr, BitVec.ofNat 64 mx)

private theorem parseProgramHeaderFor_phdr_maxEnd {cfg : ElfArchConfig} {bytes ph : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat}
    {accRegs regs' : List Snapshot.Region} {accPhdr phdr' : BitVec 64} {accMx mx' : Nat}
    (h : parseProgramHeaderFor cfg bytes fileSize ph ePhoff ePhBytes accRegs accPhdr accMx =
      .ok (regs', phdr', mx')) :
    (phdr', mx') = computePhdrStep ePhoff ePhBytes ph accPhdr accMx := by
  unfold parseProgramHeaderFor at h
  unfold computePhdrStep
  dsimp only at h ⊢
  by_cases ht0 : (listReadU32LE ph 0 == 0) = true
  · rw [ht0] at h
    have ht0_eq : listReadU32LE ph 0 = 0 := beq_iff_eq.mp ht0
    simp only [↓reduceIte, Pure.pure] at h
    injection h with htuple
    injection htuple with _ h1
    injection h1 with hphdr hmx
    subst hphdr hmx
    have h6 : (listReadU32LE ph 0 == 6) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h1_ne : (listReadU32LE ph 0 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [h6, h1_ne]
  · simp only [Bool.not_eq_true] at ht0
    rw [ht0] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases ht2 : (listReadU32LE ph 0 == 2) = true
    · rw [ht2] at h; cases h
    · simp only [Bool.not_eq_true] at ht2; rw [ht2] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht3 : (listReadU32LE ph 0 == 3) = true
      · rw [ht3] at h; cases h
      · simp only [Bool.not_eq_true] at ht3; rw [ht3] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases ht6 : (listReadU32LE ph 0 == 6) = true
        · rw [ht6] at h ⊢
          simp only [↓reduceIte, Pure.pure] at h ⊢
          injection h with htuple
          injection htuple with _ h1
          injection h1 with hphdr hmx
          subst hphdr hmx; rfl
        · simp only [Bool.not_eq_true] at ht6; rw [ht6] at h ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases htgs : (listReadU32LE ph 0 == 0x6474e551) = true
          · rw [htgs] at h
            have htgs_eq : listReadU32LE ph 0 = 0x6474e551 := beq_iff_eq.mp htgs
            simp only [↓reduceIte] at h
            obtain ⟨_, h⟩ := except_ite_err_ok h
            injection h with htuple
            injection htuple with _ h1
            injection h1 with hphdr hmx
            subst hphdr hmx
            have h1_ne : (listReadU32LE ph 0 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
            simp [h1_ne]
          · simp only [Bool.not_eq_true] at htgs; rw [htgs] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases hother :
                (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
                 listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
                 listReadU32LE ph 0 == 0x6474e553 ||
                 (cfg.acceptArmExidx && listReadU32LE ph 0 == 0x70000002)) = true
            · rw [hother] at h
              simp only [↓reduceIte, Pure.pure] at h
              injection h with htuple
              injection htuple with _ h1
              injection h1 with hphdr hmx
              subst hphdr hmx
              have hne1 : listReadU32LE ph 0 ≠ 1 := by
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hother
                rcases hother with ((((h4 | h7) | h50) | h52) | h53) | ⟨_, hex⟩ <;> omega
              simp [beq_eq_false_iff_ne.mpr hne1]
            · simp only [Bool.not_eq_true] at hother
              rw [hother] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases ht1 : (listReadU32LE ph 0 == 1) = true
              · rw [ht1] at h ⊢
                simp only [↓reduceIte] at h
                by_cases hmsz0 : (listReadU64LE ph 40 == 0) = true
                · rw [hmsz0] at h
                  have hmsz_ne : (listReadU64LE ph 40 != 0) = false := by
                    simp [bne, hmsz0]
                  simp only [↓reduceIte, Pure.pure] at h
                  injection h with htuple
                  injection htuple with _ h1
                  injection h1 with hphdr hmx
                  subst hphdr hmx
                  simp [hmsz_ne]
                · simp only [Bool.not_eq_true] at hmsz0
                  rw [hmsz0] at h
                  have hmsz_ne : (listReadU64LE ph 40 != 0) = true := by
                    simp [bne, hmsz0]
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨_, h⟩ := except_ite_err_ok h
                  obtain ⟨_, h⟩ := except_ite_err_ok h
                  obtain ⟨_, h⟩ := except_ite_err_ok h
                  obtain ⟨_, h⟩ := except_ite_err_ok h
                  obtain ⟨_, h⟩ := except_ite_err_ok h
                  obtain ⟨_, h⟩ := except_ite_err_ok h
                  obtain ⟨_, h⟩ := except_ite_err_ok h
                  obtain ⟨_, h⟩ := except_ite_err_ok h
                  injection h with htuple
                  injection htuple with _ h1
                  injection h1 with hphdr hmx
                  subst hphdr hmx
                  simp [hmsz_ne]
              · simp only [Bool.not_eq_true] at ht1
                rw [ht1] at h
                cases h

private theorem parseProgramHeadersFor_phdr_maxEnd {cfg : ElfArchConfig}
    (bytes : List (BitVec 8)) (fileSize ePhoff ePhBytes : Nat) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (regs outRegs : List Snapshot.Region)
      (phdr outPhdr : BitVec 64) (mx outMx : Nat),
      parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes n phTable regs phdr mx =
        .ok (outRegs, outPhdr, outMx) →
      (outPhdr, outMx) = computePhdrLoop ePhoff ePhBytes n phTable phdr mx
  | 0, _, _, _, phdr, outPhdr, mx, outMx, h => by
    simp only [parseProgramHeadersFor, computePhdrLoop, Pure.pure] at h ⊢
    injection h with htuple
    injection htuple with _ h1
    injection h1 with hp hm
    subst hp hm; rfl
  | n + 1, phTable, regs, outRegs, phdr, outPhdr, mx, outMx, h => by
    unfold parseProgramHeadersFor at h
    unfold computePhdrLoop
    obtain ⟨⟨regs', phdr', mx'⟩, hstep, hrest⟩ := except_bind_ok h
    have hstep_eq := parseProgramHeaderFor_phdr_maxEnd hstep
    rw [← hstep_eq]
    exact parseProgramHeadersFor_phdr_maxEnd bytes fileSize ePhoff ePhBytes n (phTable.drop 56)
      regs' outRegs phdr' outPhdr mx' outMx hrest

private theorem computePhdrStep_take (ePhoff ePhBytes : Nat) (ph : List (BitVec 8))
    (phdr : BitVec 64) (mx : Nat) {m : Nat} (hm : 56 ≤ m) :
    computePhdrStep ePhoff ePhBytes (ph.take m) phdr mx =
      computePhdrStep ePhoff ePhBytes ph phdr mx := by
  unfold computePhdrStep
  rw [AtomSep.Pure.listReadU32LE_take ph (by omega),
    AtomSep.Pure.listReadU64LE_take ph (by omega),
    AtomSep.Pure.listReadU64LE_take ph (by omega),
    AtomSep.Pure.listReadU64LE_take ph (by omega),
    AtomSep.Pure.listReadU64LE_take ph (by omega)]

private theorem computePhdrLoop_take (ePhoff ePhBytes : Nat) :
    ∀ (n : Nat) (tbl : List (BitVec 8)) (phdr : BitVec 64) (mx : Nat),
      computePhdrLoop ePhoff ePhBytes n (tbl.take (56 * n)) phdr mx =
        computePhdrLoop ePhoff ePhBytes n tbl phdr mx
  | 0, _, _, _ => rfl
  | n + 1, tbl, phdr, mx => by
    unfold computePhdrLoop
    rw [computePhdrStep_take ePhoff ePhBytes tbl phdr mx (by omega)]
    have hdrop : (tbl.take (56 * (n + 1))).drop 56 = (tbl.drop 56).take (56 * n) := by
      rw [List.drop_take]
      exact congrArg (List.take · (tbl.drop 56)) (by omega)
    rcases computePhdrStep ePhoff ePhBytes tbl phdr mx with ⟨phdr', mx'⟩
    dsimp only
    rw [hdrop, computePhdrLoop_take ePhoff ePhBytes n (tbl.drop 56)]

/-- Structural properties guaranteed by `ElfImage.parseFor cfg elfBytes = .ok img`. -/
theorem parseFor_props {cfg : ElfArchConfig} {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img) :
    img.WellFormedFor cfg = true ∧
    img.phent = 56 ∧
    img.phnum = listReadU16LE elfBytes 56 ∧
    img.entry = BitVec.ofNat 64 (listReadU64LE elfBytes 24) := by
  unfold ElfImage.parseFor at hparse
  dsimp only at hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_err_ok hparse
  obtain ⟨⟨regs, phdrVaddr, maxEnd⟩, _, hparse⟩ := except_bind_ok hparse
  obtain ⟨syms, _, hparse⟩ := except_bind_ok hparse
  dsimp only at hparse
  obtain ⟨hnwf, hok⟩ := except_ite_err_ok hparse
  injection hok with himg
  subst himg
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hnwf
  exact ⟨hnwf, rfl, rfl, rfl⟩

/-- Fast header-only summary of `img` (`entry`, `phdrVaddr`, `phent`, `phnum`, `brkStart`) computed
    solely from `hdrBytes = elfBytes.take (64 + 56 * ePhnum)` (`e_phoff = 64`). -/
theorem parseFor_hdr_summary {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes hdrBytes : List (BitVec 8)} {img : ElfImage} {ePhnum : Nat}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhdr_ok : AtomSep.ObjLink.elf64HeaderOkFor eMachine hdrBytes ePhnum = true) :
    img.WellFormedFor cfg = true ∧
    img.entry = BitVec.ofNat 64 (listReadU64LE hdrBytes 24) ∧
    img.phent = 56 ∧
    img.phnum = ePhnum ∧
    (img.phdrVaddr, img.brkStart) = computePhdrAndBrk hdrBytes := by
  have hp := hparse
  unfold ElfImage.parseFor at hp
  dsimp only at hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨_, hp⟩ := except_ite_err_ok hp
  obtain ⟨⟨regs, phdrVaddr, maxEnd⟩, hphdrs, hp⟩ := except_bind_ok hp
  obtain ⟨syms, _, hp⟩ := except_bind_ok hp
  dsimp only at hp
  obtain ⟨hnwf, hok⟩ := except_ite_err_ok hp
  injection hok with himg
  subst himg
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hnwf
  have hok_u := hhdr_ok
  simp only [AtomSep.ObjLink.elf64HeaderOkFor, Bool.and_eq_true, and_assoc, beq_iff_eq,
    decide_eq_true_eq] at hok_u
  rcases hok_u with ⟨_, _, _, _, _, _, _, _, _, _, hphoff_hdr, _, hphnum_hdr⟩
  have hentry_eq : listReadU64LE hdrBytes 24 = listReadU64LE elfBytes 24 := by
    rw [hhdr, AtomSep.Pure.listReadU64LE_take elfBytes (by omega)]
  have hphoff_eq : listReadU64LE elfBytes 32 = 64 := by
    rw [← hphoff_hdr, hhdr, AtomSep.Pure.listReadU64LE_take elfBytes (by omega)]
  have hphnum_eq : listReadU16LE elfBytes 56 = ePhnum := by
    rw [← hphnum_hdr, hhdr, AtomSep.Pure.listReadU16LE_take elfBytes (by omega)]
  have hloop := parseProgramHeadersFor_phdr_maxEnd elfBytes elfBytes.length
    (listReadU64LE elfBytes 32) (listReadU16LE elfBytes 56 * 56)
    (listReadU16LE elfBytes 56) (elfBytes.drop (listReadU64LE elfBytes 32))
    [] regs 0#64 phdrVaddr 0 maxEnd hphdrs
  rw [hphoff_eq, hphnum_eq] at hloop
  refine ⟨hnwf, by simp [hentry_eq], rfl, hphnum_eq, ?_⟩
  unfold computePhdrAndBrk
  dsimp only
  rw [hphoff_hdr, hphnum_hdr]
  have hdrop : hdrBytes.drop 64 = (elfBytes.drop 64).take (56 * ePhnum) := by
    rw [hhdr, List.drop_take]
    congr 1; omega
  rw [hdrop, computePhdrLoop_take, ← hloop]

/-- Computable whole-binary header + parse checker keeping `img : ElfImage` existential. -/
@[expose] def checkElfHeaderAndParseFor (cfg : ElfArchConfig) (elfBytes : List (BitVec 8))
    (entry phdrVaddr : BitVec 64) (phnum : Nat) (maxBrk : Nat := STACK_BASE_MIN) : Bool :=
  match ElfImage.parseFor cfg elfBytes with
  | .ok img =>
    (img.entry == entry) &&
    (img.phdrVaddr == phdrVaddr) &&
    (img.phent == 56) &&
    (img.phnum == phnum) &&
    decide (img.brkStart.toNat ≤ maxBrk)
  | .error _ => false

/-- Soundness of `checkElfHeaderAndParseFor`. -/
theorem checkElfHeaderAndParseFor_sound {cfg : ElfArchConfig} {elfBytes : List (BitVec 8)}
    {entry phdrVaddr : BitVec 64} {phnum maxBrk : Nat}
    (h : checkElfHeaderAndParseFor cfg elfBytes entry phdrVaddr phnum maxBrk = true) :
    ∃ img,
      ElfImage.parseFor cfg elfBytes = .ok img ∧
      img.WellFormedFor cfg = true ∧
      img.entry = entry ∧
      img.phdrVaddr = phdrVaddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ maxBrk := by
  unfold checkElfHeaderAndParseFor at h
  cases hp : ElfImage.parseFor cfg elfBytes with
  | error _ => simp [hp] at h
  | ok img =>
    rw [hp] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hentry, hphdr⟩, hphent⟩, hphnum⟩, hbrk⟩
    have hwf := (parseFor_props hp).1
    exact ⟨img, rfl, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩

/-! ## 4. Stack Bounds, Alignment, `scanAuxvPairs`, & Region Helpers -/

theorem bv_toNat_ofNat_lt {w x : Nat} (hx : x < 2 ^ w) :
    (BitVec.ofNat w x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem bv_sub_toNat_of_le {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  rw [BitVec.toNat_sub]
  omega

theorem bv_sub_toNat_of_lt {a b : BitVec 64} (hlt : a.toNat < b.toNat) :
    (a - b).toNat = 2 ^ 64 + a.toNat - b.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  rw [BitVec.toNat_sub]
  omega

/-- Exact natural-number address ordering and `BitVec.toNat` identities across the initial stack
    mapping `[stackBase, sp, infoBase, stackTop)` under `ProcessInputs.ValidFor assump inputs`. -/
theorem execve_nat_bounds_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (hplat : cfg.platformBytes.length ≤ 8)
    (hv : ProcessInputs.ValidFor assump inputs) :
    STACK_BASE_MIN ≤ execveStackBaseNat inputs ∧
    execveStackBaseNat inputs + inputs.init.stackSize = inputs.init.stackTop.toNat ∧
    inputs.init.stackTop.toNat ≤ assump.taskSize ∧
    execveStackBaseNat inputs + 0x5fe000 ≤ execveInitialSpNatFor cfg inputs ∧
    execveInitialSpNatFor cfg inputs + execveTableBytesLenFor cfg inputs = execveInfoBaseNatFor cfg inputs ∧
    execveInfoBaseNatFor cfg inputs + execveInfoLenFor cfg inputs = inputs.init.stackTop.toNat ∧
    (execveInitialSpFor cfg inputs).toNat = execveInitialSpNatFor cfg inputs ∧
    (execveStackBase inputs).toNat = execveStackBaseNat inputs ∧
    (execveRandomAddrFor cfg inputs).toNat = execveInfoBaseNatFor cfg inputs := by
  have hbud := execve_frame_budget_for hplat hv
  rcases hv with ⟨_, ⟨_, hstk, _⟩, _⟩
  have hbase_fl := hstk.base_floor
  have hsz_le := hstk.size_aligned.2
  have htop_le : inputs.init.stackTop.toNat ≤ assump.taskSize := hstk.top_aligned.2
  have htop_lt : inputs.init.stackTop.toNat < 2 ^ 64 := inputs.init.stackTop.isLt
  unfold execveInitialSpFor execveStackBase execveRandomAddrFor
  unfold execveStackBaseNat execveInitialSpNatFor execveInfoBaseNatFor at *
  refine ⟨hbase_fl, by omega, htop_le, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · exact bv_toNat_ofNat_lt (by omega)
  · exact bv_toNat_ofNat_lt (by omega)
  · exact bv_toNat_ofNat_lt (by omega)

/-- The initial user stack pointer `execveInitialSpFor cfg inputs` is 16-byte aligned for both
    Linux (`arch_align_stack` + `STACK_ROUND`) and QEMU (`linux-user/elfload.c`) layouts. -/
theorem execveInitialSp_aligned16_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (hplat : cfg.platformBytes.length ≤ 8)
    (hv : ProcessInputs.ValidFor assump inputs) :
    (execveInitialSpFor cfg inputs).toNat % 16 = 0 := by
  have hb := execve_nat_bounds_for hplat hv
  rw [hb.2.2.2.2.2.2.1]
  unfold execveInitialSpNatFor execveTableBytesLenFor execveTablePadLenFor
  omega

/-- Under `StackInfoLayout.qemu`, `execveRandomAddrFor cfg inputs` is 16-byte aligned. -/
theorem execveRandomAddr_aligned16_of_qemu {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (hplat : cfg.platformBytes.length ≤ 8)
    (hv : ProcessInputs.ValidFor assump inputs)
    (hqemu : inputs.init.stackLayout = .qemu) :
    (execveRandomAddrFor cfg inputs).toNat % 16 = 0 := by
  have hb := execve_nat_bounds_for hplat hv
  have htop_al : inputs.init.stackTop.toNat % Obj.pageSize = 0 := hv.2.1.2.1.top_aligned.1
  have hpage : Obj.pageSize = 4096 := rfl
  rw [hpage] at htop_al
  have hal16 : execveInfoLenFor cfg inputs % 16 = 0 := by
    unfold execveInfoLenFor execveInfoPadBelowFor execveInfoPadAboveFor
    rw [hqemu]
    unfold stackInfoPadding
    dsimp only
    have := alignUp16_bounds (cfg.platformBytes.length + execveStrBlockLen inputs)
    omega
  omega

/-- `_start` stack-alignment mask identity: `sp &&& ~15 = sp` when `sp.toNat % 16 = 0`. -/
theorem sp_and_neg16_eq_self {sp : BitVec 64} (h : sp.toNat % 16 = 0) :
    sp &&& 0xfffffffffffffff0#64 = sp := by
  let q : BitVec 60 := BitVec.ofNat 60 (sp.toNat / 16)
  have hsp : sp = q ++ 0#4 := by
    apply BitVec.eq_of_toNat_eq
    have hlt : sp.toNat < 2 ^ 64 := sp.isLt
    have hq : q.toNat = sp.toNat / 16 := bv_toNat_ofNat_lt (by omega)
    rw [BitVec.toNat_append, hq]
    change sp.toNat = ((sp.toNat / 16) <<< 4) ||| 0
    rw [Nat.or_zero, Nat.shiftLeft_eq]
    omega
  rw [hsp]
  change (q ++ 0#4) &&& (BitVec.allOnes 60 ++ 0#4) = q ++ 0#4
  ext i hi
  rw [BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_append]
  split
  · exact Bool.and_self _
  · rw [BitVec.getElem_allOnes, Bool.and_true]

/-- At least `0x5fe000` bytes (`> 5.99 MiB`, `6 MiB - 8 KiB`) of uninitialized RW stack headroom
    lie below `sp` across all Linux ASLR (`< 4096`) and QEMU layouts. -/
theorem execveStackCap_ge_0x5fe000_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (hplat : cfg.platformBytes.length ≤ 8)
    (hv : ProcessInputs.ValidFor assump inputs) :
    0x5fe000 ≤ execveStackCapFor cfg inputs := by
  have hb := execve_nat_bounds_for hplat hv
  unfold execveStackCapFor
  omega

/-- Generous `64 KiB` stack-headroom lower bound under `ProcessInputs.ValidFor`. -/
theorem execveStackCap_ge_0x10000_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (hplat : cfg.platformBytes.length ≤ 8)
    (hv : ProcessInputs.ValidFor assump inputs) :
    0x10000 ≤ execveStackCapFor cfg inputs := by
  have := execveStackCap_ge_0x5fe000_for hplat hv
  omega

/-- Under `ProcessInputs.ValidFor`, `argc ≥ 1` and `argc + envc ≤ 786432` (`< 2 ^ 31`). -/
theorem argv_envp_count_bounds_for {assump : ArchAssumptions} {inputs : ProcessInputs}
    (hv : ProcessInputs.ValidFor assump inputs) :
    1 ≤ inputs.argv.length ∧
    inputs.argv.length + inputs.envp.length ≤ 786432 ∧
    inputs.argv.length < 2 ^ 31 ∧
    inputs.argv.length + 1 < 2 ^ 31 ∧
    inputs.envp.length < 2 ^ 31 := by
  rcases hv with ⟨hargs, _, _⟩
  have hpos : 1 ≤ inputs.argv.length := List.length_pos_iff.mpr hargs.argc_pos
  have htot := hargs.total
  have harg_ge : 8 * (inputs.argv.length + inputs.envp.length) ≤ argBytes inputs := by
    unfold argBytes; omega
  have hlim_le : argLimit inputs.init.stackSize ≤ 6291456 := by
    unfold argLimit ARG_MAX STK_LIM; omega
  refine ⟨hpos, by omega, by omega, by omega, by omega⟩

theorem execveEnvpPtr_eq_argvPtr_add (sp : BitVec 64) (inputs : ProcessInputs) :
    execveEnvpPtr sp inputs =
      execveArgvPtr sp + BitVec.ofNat 64 (8 * (inputs.argv.length + 1)) := by
  unfold execveEnvpPtr execveArgvPtr
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (8 * (inputs.argv.length + 2)) =
    BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * (inputs.argv.length + 1))
  rw [← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem execveAuxvPtr_eq_envpPtr_add (sp : BitVec 64) (inputs : ProcessInputs) :
    execveAuxvPtr sp inputs =
      execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * (inputs.envp.length + 1)) := by
  unfold execveAuxvPtr execveEnvpPtr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)

private theorem scanAuxv_foldl_not_mem (pairs : List (BitVec 64 × BitVec 64))
    (tag init : BitVec 64) (h : ∀ p ∈ pairs, p.1 ≠ tag) :
    pairs.foldl (fun acc p => if p.1 == tag then p.2 else acc) init = init := by
  induction pairs generalizing init with
  | nil => rfl
  | cons p ps ih =>
    have hne : (p.1 == tag) = false := beq_eq_false_iff_ne.mpr (h p (List.mem_cons_self ..))
    rw [List.foldl_cons, hne]
    exact ih init fun q hq => h q (List.mem_cons_of_mem p hq)

private theorem scanAuxv_foldl_mem_pairwise (pairs : List (BitVec 64 × BitVec 64))
    (tag val init : BitVec 64)
    (hpw : (pairs.map Prod.fst).Pairwise (· ≠ ·))
    (hmem : (tag, val) ∈ pairs) :
    pairs.foldl (fun acc p => if p.1 == tag then p.2 else acc) init = val := by
  induction pairs generalizing init with
  | nil => cases hmem
  | cons p ps ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rcases hpw with ⟨hhead, htail⟩
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem_ps
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact scanAuxv_foldl_not_mem ps tag val fun q hq heq =>
        hhead q.1 (List.mem_map_of_mem hq) heq.symm
    · exact ih _ htail hmem_ps

theorem scanAuxvPairs_of_not_mem {pairs : List (BitVec 64 × BitVec 64)} {tag : BitVec 64}
    (h : ∀ p ∈ pairs, p.1 ≠ tag) :
    scanAuxvPairs pairs tag = 0#64 :=
  scanAuxv_foldl_not_mem pairs tag 0#64 h

theorem scanAuxvPairs_of_mem_pairwise {pairs : List (BitVec 64 × BitVec 64)} {tag val : BitVec 64}
    (hpw : (pairs.map Prod.fst).Pairwise (· ≠ ·))
    (hmem : (tag, val) ∈ pairs) :
    scanAuxvPairs pairs tag = val :=
  scanAuxv_foldl_mem_pairwise pairs tag val 0#64 hpw hmem

private theorem fixedTags_pairwise : AuxvTag.fixedTags.Pairwise (· ≠ ·) := by decide

private theorem fixedTags_ne_zero : ∀ t ∈ AuxvTag.fixedTags, t ≠ 0#64 := by
  have h : AuxvTag.fixedTags.all (· != 0#64) = true := by decide
  intro t ht
  exact bne_iff_ne.mp (List.all_eq_true.mp h t ht)

private theorem fixedTags_ne_vdso : ∀ t ∈ AuxvTag.fixedTags, t ≠ 33#64 := by
  have h : AuxvTag.fixedTags.all (· != 33#64) = true := by decide
  intro t ht
  exact bne_iff_ne.mp (List.all_eq_true.mp h t ht)

theorem execveAuxvEntries_pairwise_tags_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValidFor assump inputs.init.auxv) :
    ((execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr).map Prod.fst).Pairwise (· ≠ ·) := by
  have hmap : (execveFixedAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr).map Prod.fst =
      AuxvTag.fixedTags := rfl
  rw [execveAuxvEntriesFor, List.map_append, hmap, List.pairwise_append]
  refine ⟨fixedTags_pairwise, hauxv.extra_fresh.1, ?_⟩
  intro x hx y hy hxy
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  exact (hauxv.extra_fresh.2 e he).1 (hxy ▸ hx)

theorem execveAuxvEntries_tag_ne_zero_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValidFor assump inputs.init.auxv) :
    ∀ p ∈ execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr, p.1 ≠ 0#64 := by
  have hmap : (execveFixedAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr).map Prod.fst =
      AuxvTag.fixedTags := rfl
  intro p hp
  rcases List.mem_append.mp hp with hfix | hext
  · exact fixedTags_ne_zero p.1 (hmap ▸ List.mem_map_of_mem hfix)
  · exact (hauxv.extra_fresh.2 p hext).2

theorem execveAuxvEntries_no_vdso_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValidFor assump inputs.init.auxv) :
    ∀ p ∈ execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr, p.1 ≠ 33#64 := by
  have hmap : (execveFixedAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr).map Prod.fst =
      AuxvTag.fixedTags := rfl
  intro p hp
  rcases List.mem_append.mp hp with hfix | hext
  · exact fixedTags_ne_vdso p.1 (hmap ▸ List.mem_map_of_mem hfix)
  · exact hauxv.no_vdso p hext

/-- Exact auxiliary-vector tag lookups in `execveAuxvEntriesFor` under `AuxvValidFor`. -/
theorem scanAuxvPairs_execveAuxvEntries_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValidFor assump inputs.init.auxv) :
    let pairs := execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr
    scanAuxvPairs pairs AuxvTag.null     = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.phdr     = phdrAddr ∧
    scanAuxvPairs pairs AuxvTag.phent    = BitVec.ofNat 64 phent ∧
    scanAuxvPairs pairs AuxvTag.phnum    = BitVec.ofNat 64 phnum ∧
    scanAuxvPairs pairs AuxvTag.pagesz   = 4096#64 ∧
    scanAuxvPairs pairs AuxvTag.base     = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.flags    = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.entry    = entryAddr ∧
    scanAuxvPairs pairs AuxvTag.uid      = inputs.init.auxv.uid ∧
    scanAuxvPairs pairs AuxvTag.euid     = inputs.init.auxv.euid ∧
    scanAuxvPairs pairs AuxvTag.gid      = inputs.init.auxv.gid ∧
    scanAuxvPairs pairs AuxvTag.egid     = inputs.init.auxv.egid ∧
    scanAuxvPairs pairs AuxvTag.platform = execvePlatformAddrFor cfg inputs ∧
    scanAuxvPairs pairs AuxvTag.hwcap    = inputs.init.auxv.hwcap ∧
    scanAuxvPairs pairs AuxvTag.clktck   = 100#64 ∧
    scanAuxvPairs pairs AuxvTag.secure   = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.random   = execveRandomAddrFor cfg inputs ∧
    scanAuxvPairs pairs AuxvTag.hwcap2   = inputs.init.auxv.hwcap2 ∧
    scanAuxvPairs pairs AuxvTag.execfn   = execveExecfnAddrFor cfg inputs ∧
    scanAuxvPairs pairs 33#64            = 0#64 ∧
    inputs.init.auxv.uid = inputs.init.auxv.euid ∧
    inputs.init.auxv.gid = inputs.init.auxv.egid := by
  have hpw := execveAuxvEntries_pairwise_tags_for (cfg := cfg) phdrAddr phent phnum entryAddr hauxv
  have hnz := execveAuxvEntries_tag_ne_zero_for (cfg := cfg) phdrAddr phent phnum entryAddr hauxv
  have hvd := execveAuxvEntries_no_vdso_for (cfg := cfg) phdrAddr phent phnum entryAddr hauxv
  have hsec := hauxv.nonsecure
  dsimp only
  refine ⟨scanAuxvPairs_of_not_mem hnz,
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor, Obj.pageSize]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    hsec ▸ scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [execveAuxvEntriesFor, execveFixedAuxvEntriesFor]),
    scanAuxvPairs_of_not_mem hvd,
    hauxv.no_setugid.1, hauxv.no_setugid.2⟩

theorem findSome_append_of_none {α β : Type} (xs ys : List α) (f : α → Option β)
    (h : ∀ x ∈ xs, f x = none) :
    (xs ++ ys).findSome? f = ys.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.findSome?_cons, h x (List.mem_cons_self ..)]
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

theorem loadCellAt_above_brk_for {cfg : ElfArchConfig} {img : ElfImage}
    (ys : List Snapshot.Region) {a : BitVec 64}
    (hwf : img.WellFormedFor cfg = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (ha : STACK_BASE_MIN ≤ a.toNat) :
    Snapshot.loadCellAt (img.segments ++ ys) a = Snapshot.loadCellAt ys a := by
  have hwf_u := hwf
  unfold ElfImage.WellFormedFor at hwf_u
  simp only [Bool.and_eq_true, and_assoc] at hwf_u
  rcases hwf_u with ⟨_, _, _, _, _, hall_seg⟩
  unfold Snapshot.loadCellAt
  apply findSome_append_of_none
  intro r hr
  have hr_le : r.start.toNat + r.bytes.length ≤ img.brkStart.toNat :=
    of_decide_eq_true (List.all_eq_true.mp hall_seg r hr)
  have hsub : (a - r.start).toNat = a.toNat - r.start.toNat := bv_sub_toNat_of_le (by omega)
  have hnlt : ¬ ((a - r.start).toNat < r.bytes.length) := by omega
  simp only [hnlt, ↓reduceDIte]

end ElfInitCore

end
