/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Object.ElfSlice
public import ProofLib.Pure.Bytes
public import ProofLib.Process.ElfInitCore
public import ProofLib.Process.ElfInitWorldCore
import ProofLib.Core.ModelReactiveServer
import ProofLib.IPM.Arm64
import ProofLib.Core.Model

/-!
# Whole-Binary ELF Process Initialization & `execve(2)` Stack Layout (`ProofLib.Process.ElfInit`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, whole-binary process bridge).
- **Purpose & Key Exports**:
  1. Static ELF64 header summary extractors (`computePhdrAndBrk`,
     `checkElfHeaderAndParse`), `ElfImage.loadState` non-vacuity (`loadState_ok_of_valid`), and
     whole-binary `ElfRunsTo` / `ElfCorrect` / `ElfSafe` adequacy bridges
     (`elfRunsTo_of_loadState_reaches`, `elfRunsTo_of_loadState_execAt`), and server
     `ElfPartialRunsTo (always := ...)` bridges (`elfPartialRunsTo_always_of_inv`,
     `elfPartialRunsTo_responsive_of_reaches`).
  2. Batch disjoint `memPool` carving (`memPool_split_at_bound`, `memPool_carve_below`,
     `memPool_carve_ranges`, `memPool_carve_above`) and `ObjLink` ELF slice bridges to `codeAt` and
     `ptsTo`.
  3. Binary-independent persistent Linux AArch64 `execve(2)` initial stack layout
     (`ExecveStackLayout`, `scanAuxvPairs`) and whole-state extraction (`loadState_stack_extract`,
     `loadState_world_init`).
-/

public section

namespace AtomSep.Process

open Arm64 Arm64.Process

/-! ## 1–3. Shared `ElfInitCore` Re-Exports & AArch64 `arm64ElfCfg` Instantiations -/

export ElfInitCore (
  cstrTotalBytes cstrFlatBytes cstrAddrsFrom
  packCStringList_eq length_cstrFlatBytes length_cstrAddrsFrom cstrFlatBytes_split_getElem
  execveStackBaseNat execveStackBase
  scanAuxvPairs scanAuxvPairs_of_not_mem scanAuxvPairs_of_mem_pairwise
  execveTableWordCount
  execveArgvPtr execveEnvpPtr execveAuxvPtr
  execveEnvpPtr_eq_argvPtr_add execveAuxvPtr_eq_envpPtr_add
  sp_and_neg16_eq_self
  computePhdrStep computePhdrLoop computePhdrAndBrk
)

open ElfInitCore

/-- Canonical NUL-terminated `"aarch64\0"` platform string placed at `AT_PLATFORM`. -/
abbrev platformCStringBytes : List (BitVec 8) :=
  arm64ElfCfg.platformBytes

/-- Initial architectural register bank after `ELF_PLAT_INIT`: `sp` set, all GPRs/SIMD/flags zero. -/
@[expose] def initMachineRegs (sp : BitVec 64) : MachineRegs :=
  { sp := sp }

/-- Byte length of the packed `argv`/`envp`/`execfn` C-string block plus final 8-byte NUL terminator. -/
abbrev execveStrBlockLen (inputs : ProcessInputs) : Nat :=
  ElfInitCore.execveStrBlockLen inputs

/-- Total byte length of `[infoBase, stackTop)`. -/
abbrev execveInfoLen (inputs : ProcessInputs) : Nat :=
  execveInfoLenFor arm64ElfCfg inputs

/-- Table alignment padding bytes (`0` or `8`) between the `AT_NULL` word and `infoBase`. -/
abbrev execveTablePadLen (inputs : ProcessInputs) : Nat :=
  execveTablePadLenFor arm64ElfCfg inputs

/-- Total byte length `8 * execveTableWordCount inputs + execveTablePadLen inputs` of `[sp, infoBase)`. -/
abbrev execveTableBytesLen (inputs : ProcessInputs) : Nat :=
  execveTableBytesLenFor arm64ElfCfg inputs

/-- Natural-number start `stackTop - execveInfoLen inputs` of the upper info block. -/
abbrev execveInfoBaseNat (inputs : ProcessInputs) : Nat :=
  execveInfoBaseNatFor arm64ElfCfg inputs

/-- Base address of the upper info block (also the `AT_RANDOM` 16-byte buffer address). -/
abbrev execveRandomAddr (inputs : ProcessInputs) : BitVec 64 :=
  execveRandomAddrFor arm64ElfCfg inputs

/-- Address of the `"aarch64\0"` `AT_PLATFORM` string in the initial stack frame. -/
abbrev execvePlatformAddr (inputs : ProcessInputs) : BitVec 64 :=
  execvePlatformAddrFor arm64ElfCfg inputs

/-- Base address of the packed `argv` C-strings in the initial stack frame. -/
abbrev execveArgvStrBase (inputs : ProcessInputs) : BitVec 64 :=
  execveArgvStrBaseFor arm64ElfCfg inputs

/-- Deterministic `argv[0..argc-1]` C-string pointers placed on the initial stack. -/
abbrev execveArgvAddrs (inputs : ProcessInputs) : List (BitVec 64) :=
  execveArgvAddrsFor arm64ElfCfg inputs

/-- Base address of the packed `envp` C-strings in the initial stack frame. -/
abbrev execveEnvpStrBase (inputs : ProcessInputs) : BitVec 64 :=
  execveEnvpStrBaseFor arm64ElfCfg inputs

/-- Deterministic `envp[0..envc-1]` C-string pointers placed on the initial stack. -/
abbrev execveEnvpAddrs (inputs : ProcessInputs) : List (BitVec 64) :=
  execveEnvpAddrsFor arm64ElfCfg inputs

/-- Deterministic `AT_EXECFN` C-string pointer placed on the initial stack. -/
abbrev execveExecfnAddr (inputs : ProcessInputs) : BitVec 64 :=
  execveExecfnAddrFor arm64ElfCfg inputs

/-- Fixed 18 non-null Linux AArch64 auxiliary-vector `(tag, val)` entries emitted by `Loader`. -/
@[expose] def execveFixedAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  [ (AuxvTag.phdr,     phdrAddr)
  , (AuxvTag.phent,    BitVec.ofNat 64 phent)
  , (AuxvTag.phnum,    BitVec.ofNat 64 phnum)
  , (AuxvTag.pagesz,   BitVec.ofNat 64 AsmCore.Obj.pageSize)
  , (AuxvTag.base,     0#64)
  , (AuxvTag.flags,    0#64)
  , (AuxvTag.entry,    entryAddr)
  , (AuxvTag.uid,      inputs.init.auxv.uid)
  , (AuxvTag.euid,     inputs.init.auxv.euid)
  , (AuxvTag.gid,      inputs.init.auxv.gid)
  , (AuxvTag.egid,     inputs.init.auxv.egid)
  , (AuxvTag.platform, execvePlatformAddr inputs)
  , (AuxvTag.hwcap,    inputs.init.auxv.hwcap)
  , (AuxvTag.clktck,   100#64)
  , (AuxvTag.secure,   inputs.init.auxv.secure)
  , (AuxvTag.random,   execveRandomAddr inputs)
  , (AuxvTag.hwcap2,   inputs.init.auxv.hwcap2)
  , (AuxvTag.execfn,   execveExecfnAddr inputs) ]

/-- All non-null `(tag, val)` auxiliary-vector entries preceding the terminal `(AT_NULL, 0)` pair. -/
@[expose] def execveAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  execveFixedAuxvEntries inputs phdrAddr phent phnum entryAddr ++ inputs.init.auxv.extra

/-- Natural-number initial stack pointer `sp` built by `buildInitialStack`. -/
abbrev execveInitialSpNat (inputs : ProcessInputs) : Nat :=
  execveInitialSpNatFor arm64ElfCfg inputs

/-- Initial 16-byte-aligned user stack pointer `sp` built by `buildInitialStack`. -/
abbrev execveInitialSp (inputs : ProcessInputs) : BitVec 64 :=
  execveInitialSpFor arm64ElfCfg inputs

/-- Uninitialized RW stack headroom capacity `sp - stackBase` below the initial `sp`. -/
abbrev execveStackCap (inputs : ProcessInputs) : Nat :=
  execveStackCapFor arm64ElfCfg inputs

/-- Sequence of 64-bit table words at `[sp, infoBase)`. -/
abbrev execveTableWords (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 64) :=
  execveTableWordsFor arm64ElfCfg inputs phdrAddr phent phnum entryAddr

/-- Upper info-block byte payload at `[infoBase, stackTop)`. -/
abbrev execveInfoBytes (inputs : ProcessInputs) : List (BitVec 8) :=
  execveInfoBytesFor arm64ElfCfg inputs

/-- Complete initialized byte payload at `[sp, stackTop)` built by `buildInitialStack`. -/
abbrev execveFrameBytes (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 8) :=
  execveFrameBytesFor arm64ElfCfg inputs phdrAddr phent phnum entryAddr

private theorem arm64_platformBytes_le : arm64ElfCfg.platformBytes.length ≤ 8 := by decide

@[simp]
theorem length_execveArgvAddrs (inputs : ProcessInputs) :
    (execveArgvAddrs inputs).length = inputs.argv.length :=
  length_execveArgvAddrsFor arm64ElfCfg inputs

@[simp]
theorem length_execveEnvpAddrs (inputs : ProcessInputs) :
    (execveEnvpAddrs inputs).length = inputs.envp.length :=
  length_execveEnvpAddrsFor arm64ElfCfg inputs

@[simp]
theorem length_execveFixedAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveFixedAuxvEntries inputs phdrAddr phent phnum entryAddr).length = 18 := rfl

@[simp]
theorem length_execveAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length =
      18 + inputs.init.auxv.extra.length :=
  length_execveAuxvEntriesFor arm64ElfCfg inputs phdrAddr phent phnum entryAddr

theorem length_execveTableWords (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveTableWords inputs phdrAddr phent phnum entryAddr).length =
      execveTableWordCount inputs :=
  length_execveTableWordsFor arm64ElfCfg inputs phdrAddr phent phnum entryAddr

theorem length_execveInfoBytes {inputs : ProcessInputs}
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (execveInfoBytes inputs).length = execveInfoLen inputs :=
  length_execveInfoBytesFor arm64ElfCfg hrand

theorem length_execveFrameBytes {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (execveFrameBytes inputs phdrAddr phent phnum entryAddr).length =
      execveTableBytesLen inputs + execveInfoLen inputs :=
  length_execveFrameBytesFor arm64ElfCfg phdrAddr phent phnum entryAddr hrand

private theorem execve_frame_budget {inputs : ProcessInputs} (hv : inputs.Valid) :
    execveTableBytesLen inputs + execveInfoLen inputs ≤
      4600 + inputs.init.stackSize / 4 ∧
    4600 + inputs.init.stackSize / 4 + 0x5fe000 ≤ inputs.init.stackSize :=
  execve_frame_budget_for arm64_platformBytes_le hv

/-- Extract `inputs.init.rlimits = {}` from `inputs.Valid`. -/
theorem rlimits_eq_default_of_valid {inputs : ProcessInputs} (hv : inputs.Valid) :
    inputs.init.rlimits = {} := by
  obtain ⟨hr1, hr2, hr3⟩ := hv.2.1.2.2
  cases h : inputs.init.rlimits with
  | mk a d f =>
    simp only [h] at hr1 hr2 hr3
    subst hr1; subst hr2; subst hr3; rfl

/-- Under `inputs.Valid` and `img.brkStart.toNat ≤ execveStackBaseNat inputs`,
    `buildInitialStack img inputs` succeeds with `(execveInitialSp inputs, stackRegion)`. -/
theorem buildInitialStack_eq_ok {img : ElfImage} {inputs : ProcessInputs}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ execveStackBaseNat inputs) :
    buildInitialStack img inputs =
      .ok (execveInitialSp inputs,
        { start := execveInitialSp inputs
          perm  := Perm.rw
          bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }) :=
  buildInitialStackFor_eq_ok arm64_platformBytes_le hvalid hbrk

/-- Non-vacuity of `ElfImage.loadState`: for any `WellFormed` image with
    `img.brkStart.toNat ≤ STACK_BASE_MIN` and any `inputs` satisfying `inputs.Valid`,
    `img.loadState inputs` succeeds with `.ok s0`. -/
theorem loadState_ok_of_valid {img : ElfImage} {inputs : ProcessInputs}
    (hwf : img.WellFormed = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid) :
    ∃ s0, img.loadState inputs = .ok s0 := by
  have hbase_ge : STACK_BASE_MIN ≤ execveStackBaseNat inputs := hvalid.2.1.2.1.base_floor
  have hbrk' : img.brkStart.toNat ≤ execveStackBaseNat inputs := Nat.le_trans hbrk hbase_ge
  have hbld := buildInitialStack_eq_ok hvalid hbrk'
  have hrlim := rlimits_eq_default_of_valid hvalid
  rcases hvalid with ⟨_, _, hfs⟩
  have hdirs : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) = false := by
    rw [List.any_eq_false]
    intro d hd
    simp [inputPathValid_no_slash_dotdot (hfs.paths.1 d hd)]
  have hfiles : inputs.files.any (fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false := by
    rw [List.any_eq_false]
    intro f hf
    have hp := inputPathValid_no_slash_dotdot (hfs.paths.2 f hf)
    have hsz : decide (f.2.length ≤ MAX_LFS_FILESIZE) = true := decide_eq_true (hfs.file_size f hf)
    rcases f with ⟨p, bs⟩
    simp [hp, hsz]
  have heval : (img.loadState inputs).isOk = true := by
    unfold ElfImage.loadState
    dsimp only
    simp only [hwf, Bool.not_true, hdirs, hfiles, hrlim, Bool.false_eq_true, ↓reduceIte, hbld]
    rfl
  cases hls : img.loadState inputs with
  | ok s0 => exact ⟨s0, rfl⟩
  | error _ => simp [hls, Except.isOk, Except.toBool] at heval

/-- Derive `MMAP_MIN_ADDR ≤ img.brkStart.toNat` and `img.brkStart.toNat + 2 ^ 40 ≤ USER_VA_LIMIT`
    from `img.WellFormed = true`, an entry point at or above `MMAP_MIN_ADDR`, and
    `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem brk_bounds_of_wellFormed {img : ElfImage} {entryAddr : BitVec 64}
    (hwf : img.WellFormed = true)
    (hentry : img.entry = entryAddr)
    (hmin : MMAP_MIN_ADDR ≤ entryAddr.toNat)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN) :
    MMAP_MIN_ADDR ≤ img.brkStart.toNat ∧
    img.brkStart.toNat + 2 ^ 40 ≤ USER_VA_LIMIT := by
  unfold ElfImage.WellFormed ElfImage.WellFormedFor entryInExecRegionFor arm64ElfCfg at hwf
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨r, hr_mem, hr_props⟩⟩⟩, _⟩, hall⟩
  have hr_brk := hall r hr_mem
  rw [hentry] at hr_props
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hva : USER_VA_LIMIT = 2 ^ 48 := rfl
  exact ⟨by omega, by omega⟩

/-- Extract an `ElfImage` witness when `(ElfImage.parse elfBytes).isOk = true`. -/
theorem elfImage_parse_ok_of_isOk {elfBytes : List (BitVec 8)}
    (h : (ElfImage.parse elfBytes).isOk = true) :
    ∃ img, ElfImage.parse elfBytes = .ok img :=
  parseFor_ok_of_isOk h

/-- Structural properties guaranteed by `ElfImage.parse elfBytes = .ok img`. -/
theorem elfImage_parse_props {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img) :
    img.WellFormed = true ∧
    img.phent = 56 ∧
    img.phnum = listReadU16LE elfBytes 56 ∧
    img.entry = BitVec.ofNat 64 (listReadU64LE elfBytes 24) :=
  parseFor_props hparse

/-- Fast header-only summary of `img` (`entry`, `phdrVaddr`, `phent`, `phnum`, `brkStart`) computed
    solely from `hdrBytes = elfBytes.take (64 + 56 * ePhnum)` (`e_phoff = 64`). -/
theorem elfImage_parse_hdr_summary {elfBytes hdrBytes : List (BitVec 8)} {img : ElfImage}
    {ePhnum : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhdr_ok : ObjLink.elf64HeaderOk hdrBytes ePhnum = true) :
    img.WellFormed = true ∧
    img.entry = BitVec.ofNat 64 (listReadU64LE hdrBytes 24) ∧
    img.phent = 56 ∧
    img.phnum = ePhnum ∧
    (img.phdrVaddr, img.brkStart) = computePhdrAndBrk hdrBytes :=
  parseFor_hdr_summary (eMachine := 183) hparse hhdr hhdr_ok

/-- Computable whole-binary header + parse checker keeping `img : ElfImage` existential. -/
@[expose] def checkElfHeaderAndParse (elfBytes : List (BitVec 8))
    (entry phdrVaddr : BitVec 64) (phnum : Nat) (maxBrk : Nat := STACK_BASE_MIN) : Bool :=
  checkElfHeaderAndParseFor arm64ElfCfg elfBytes entry phdrVaddr phnum maxBrk

/-- Soundness of `checkElfHeaderAndParse`. -/
theorem checkElfHeaderAndParse_sound {elfBytes : List (BitVec 8)}
    {entry phdrVaddr : BitVec 64} {phnum maxBrk : Nat}
    (h : checkElfHeaderAndParse elfBytes entry phdrVaddr phnum maxBrk = true) :
    ∃ img,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entry ∧
      img.phdrVaddr = phdrVaddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ maxBrk :=
  checkElfHeaderAndParseFor_sound h

/-- Raw `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`. -/
theorem elfRunsTo_of_loadState_execAt_raw_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem := by
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hs0⟩ := hload_ok inputs hpre
  exact ⟨s0, hs0, elf_loadState_adequacy_at g (htop inputs hpre) (hrlim inputs hpre) hs0 (hexec inputs s0 hpre hs0)⟩

/-- Raw `ElfRunsTo` adequacy from `ExecAt` when `loadState` non-vacuity is supplied directly. -/
theorem elfRunsTo_of_loadState_execAt_raw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem :=
  elfRunsTo_of_loadState_execAt_raw_at .gib64 hparse htop hrlim hload_ok fun inputs s0 hpre hs0 => by
    rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0

/-- Raw `ElfRunsTo` adequacy at VA slot granularity `g` from `Reaches ... (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_raw_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem :=
  elfRunsTo_of_loadState_execAt_raw_at g hparse htop hrlim hload_ok fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Raw `ElfRunsTo` adequacy from `Reaches ... (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_raw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem :=
  elfRunsTo_of_loadState_execAt_raw hparse htop hrlim hload_ok fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`. -/
theorem elfRunsTo_of_loadState_execAt_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem :=
  elfRunsTo_of_loadState_execAt_raw_at g hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec

/-- Whole-binary `ElfRunsTo` adequacy from `ExecAt`: automatically discharges `loadState`
    existence via `loadState_ok_of_valid`. -/
theorem elfRunsTo_of_loadState_execAt {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem :=
  elfRunsTo_of_loadState_execAt_raw hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec

/-- Whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `Reaches ... ⌜False⌝`. -/
theorem elfRunsTo_of_loadState_reaches_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem :=
  elfRunsTo_of_loadState_execAt_at g hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfRunsTo` adequacy from `Reaches (post inputs) img.entry (fullStateWorld s0)
    (fun _ => ⌜False⌝)`: automatically discharges `loadState` existence under `inputs.Valid` and
    `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem elfRunsTo_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem :=
  elfRunsTo_of_loadState_execAt hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Direct OOM-mode raw `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`:
    discharges `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem` directly from
    `oomAllowed ∗ fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry` with zero `physMemAvail`
    shifting or `minPhysMem` headroom hypothesis. -/
theorem elfRunsTo_of_loadState_execAt_oom_raw_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem := by
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hs0⟩ := hload_ok inputs hpre
  exact ⟨s0, hs0, elf_loadState_adequacy_oom_at g (htop inputs hpre) (hrlim inputs hpre) hs0
    (hexec inputs s0 hpre hs0)⟩

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`. -/
theorem elfRunsTo_of_loadState_execAt_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_of_loadState_execAt_oom_raw_at g hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from `ExecAt`. -/
theorem elfRunsTo_of_loadState_execAt_oom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_of_loadState_execAt_oom_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... (oomAllowed ∗ fullStateWorldAt g s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_of_loadState_execAt_oom_at g hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... (oomAllowed ∗ fullStateWorld s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_oom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_of_loadState_execAt_oom hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Raw `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g` from
    `ExecAtProg`. -/
theorem elfRunsTo_of_loadState_execAt_prog_raw_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom prog := by
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hs0⟩ := hload_ok inputs hpre
  exact ⟨s0, hs0, elf_loadState_adequacy_prog_at prog hstep g (htop inputs hpre) (hrlim inputs hpre) hs0
    (hexec inputs s0 hpre hs0)⟩

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g`
    from `ExecAtProg`. -/
theorem elfRunsTo_of_loadState_execAt_prog_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom prog :=
  elfRunsTo_of_loadState_execAt_prog_raw_at prog hstep g hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` from `ExecAtProg`. -/
theorem elfRunsTo_of_loadState_execAt_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom prog := by
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre)
  exact ⟨s0, hs0, elf_loadState_adequacy_prog prog hstep
    (hvalid inputs hpre).2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid (hvalid inputs hpre))
    hs0 (hexec inputs s0 hpre hs0)⟩

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g`
    from `ReachesProg ... ⌜False⌝`. -/
theorem elfRunsTo_of_loadState_reaches_prog_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg prog hstep (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom prog :=
  elfRunsTo_of_loadState_execAt_prog_at prog hstep g hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` from
    `ReachesProg ... ⌜False⌝`. -/
theorem elfRunsTo_of_loadState_reaches_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg prog hstep (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom prog :=
  elfRunsTo_of_loadState_execAt_prog prog hstep hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary ELF adequacy with excused stop (`onStop inputs`) at VA slot granularity `g`:
    under `inputs.Valid` and `img.brkStart.toNat ≤ STACK_BASE_MIN`, loading `img` succeeds and
    execution either satisfies `ProcessRunsTo Program.pureMem s0 (post inputs) (oom inputs)` or
    reaches a `.Running` state `u` satisfying `onStop inputs u`. -/
theorem elf_loadState_runsTo_or_stop_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry) :
    ∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = .ok s0 ∧
        (ProcessRunsTo Program.pureMem s0 (post inputs) (oom inputs) ∨
          (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop inputs u)) := by
  intro inputs hpre
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  exact ⟨s0, hs0, elf_loadState_adequacy_or_stop_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec inputs s0 hpre hs0)⟩

/-- Whole-binary ELF adequacy with excused stop (`onStop inputs`) from `ExecAt`. -/
theorem elf_loadState_runsTo_or_stop {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry) :
    ∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = .ok s0 ∧
        (ProcessRunsTo Program.pureMem s0 (post inputs) (oom inputs) ∨
          (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop inputs u)) :=
  elf_loadState_runsTo_or_stop_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0

/-- Whole-binary ELF adequacy with excused stop (`onStop inputs`) from `Reaches ... ⌜False⌝`. -/
theorem elf_loadState_runsTo_or_stop_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowed (onStop inputs)) (fun _ => ⌜False⌝)) :
    ∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = .ok s0 ∧
        (ProcessRunsTo Program.pureMem s0 (post inputs) (oom inputs) ∨
          (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop inputs u)) :=
  elf_loadState_runsTo_or_stop hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from `ExecAt` with
    excused non-terminating stops (`onStop`). -/
theorem elfPartialRunsTo_of_loadState_execAt_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs u, pre inputs → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem u (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem := by
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec inputs s0 hpre hs0) (hstop_part inputs · hpre)⟩

/-- Whole-binary `ElfPartialRunsTo` adequacy from `ExecAt` with excused non-terminating stops. -/
theorem elfPartialRunsTo_of_loadState_execAt {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs u, pre inputs → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem u (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem :=
  elfPartialRunsTo_of_loadState_execAt_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)
    hstop_part

/-- Whole-binary `ElfPartialRunsTo` adequacy from `Reaches ... ⌜False⌝` with excused stops. -/
theorem elfPartialRunsTo_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowed (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs u, pre inputs → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem u (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem :=
  elfPartialRunsTo_of_loadState_execAt hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Whole-binary `ElfPartialRunsTo` adequacy from `ExecAt` under `stopAllowed (partialStop _)`,
    discharging the `onStop` obligation automatically via `partialStop_to_processPartialRunsTo`. -/
theorem elfPartialRunsTo_of_loadState_execAt_partialStop {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem :=
  elfPartialRunsTo_of_loadState_execAt hparse hbrk hvalid hexec
    (fun _ _ _ _ h => partialStop_to_processPartialRunsTo h)

/-- Whole-binary `ElfPartialRunsTo` adequacy from `Reaches ... ⌜False⌝` under
    `stopAllowed (partialStop _)`, discharging the `onStop` obligation automatically via
    `partialStop_to_processPartialRunsTo`. -/
theorem elfPartialRunsTo_of_loadState_reaches_partialStop {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs))) (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem :=
  elfPartialRunsTo_of_loadState_reaches hparse hbrk hvalid hrun
    (fun _ _ _ _ h => partialStop_to_processPartialRunsTo h)

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `ExecAt` with simultaneous `oomAllowed` and excused non-terminating stops (`onStop`). -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs u, pre inputs → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem u (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem := by
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_oom_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec inputs s0 hpre hs0) (hstop_part inputs · hpre)⟩

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `ExecAt` with simultaneous `oomAllowed` and excused non-terminating stops. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs u, pre inputs → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem u (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfPartialRunsTo_of_loadState_execAt_oom_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)
    hstop_part

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` with simultaneous `oomAllowed` and excused stops. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs u, pre inputs → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem u (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfPartialRunsTo_of_loadState_execAt_oom_at g hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` with simultaneous `oomAllowed` and excused stops. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs u, pre inputs → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem u (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfPartialRunsTo_of_loadState_execAt_oom hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `ExecAt` under simultaneous `oomAllowed` and `stopAllowed (partialStop _)`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStop_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfPartialRunsTo_of_loadState_execAt_oom_at g hparse hbrk hvalid hexec
    (fun _ _ _ _ h => partialStop_to_processPartialRunsTo h)

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `ExecAt` under simultaneous `oomAllowed` and `stopAllowed (partialStop _)`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStop
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfPartialRunsTo_of_loadState_execAt_oom hparse hbrk hvalid hexec
    (fun _ _ _ _ h => partialStop_to_processPartialRunsTo h)

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` under simultaneous `oomAllowed` and `stopAllowed (partialStop _)`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStop_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (partialStop (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfPartialRunsTo_of_loadState_reaches_oom_at g hparse hbrk hvalid hrun
    (fun _ _ _ _ h => partialStop_to_processPartialRunsTo h)

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` under simultaneous `oomAllowed` and `stopAllowed (partialStop _)`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStop
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfPartialRunsTo_of_loadState_reaches_oom hparse hbrk hvalid hrun
    (fun _ _ _ _ h => partialStop_to_processPartialRunsTo h)

/-- AArch64 `AtomSep.elfPartialRunsTo_and_inv`: add a state-only `always` to a whole-binary
    `ElfPartialRunsTo` proof (for example one from `elfPartialRunsTo_of_loadState_reaches_partialStop`)
    from an inductive invariant `Inv inputs` that holds at every loaded initial state and is
    preserved by `Step prog`. -/
theorem elfPartialRunsTo_always_of_inv {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop} {prog : Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {always₀ : ProcessInputs → State → List Effect → Prop}
    {Inv always : ProcessInputs → State → Prop}
    (h : ElfPartialRunsTo elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs = .ok s0 → Inv inputs s0)
    (hstep : ∀ inputs s s', Inv inputs s → Step prog s s' → Inv inputs s')
    (himp : ∀ inputs s, Inv inputs s → always inputs s) :
    ElfPartialRunsTo elfBytes pre post oom prog tracePost (fun inputs s _ => always inputs s) :=
  AtomSep.elfPartialRunsTo_and_inv arm64MachineOpLaws h h0 hstep himp

/-- AArch64 `AtomSep.elfPartialRunsTo_and_responsive`: add state-only `Responsive` at every
    reachable point to a whole-binary `ElfPartialRunsTo` proof, from an inductive invariant and,
    at every invariant state, demonic reachability (`StepReachesTrace` from the empty trace) of
    `requestHandled s req` for each request `req` accepted by `requestReady s`. -/
theorem elfPartialRunsTo_responsive_of_reaches {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop} {prog : Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {always₀ : ProcessInputs → State → List Effect → Prop}
    {Inv : ProcessInputs → State → Prop} {Request : Type}
    {requestReady : State → Request → Prop} {requestHandled : State → Request → State → Prop}
    (h : ElfPartialRunsTo elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs = .ok s0 → Inv inputs s0)
    (hstep : ∀ inputs s s', Inv inputs s → Step prog s s' → Inv inputs s')
    (hresp : ∀ inputs s, Inv inputs s → ∀ req, requestReady s req →
      StepReachesTrace prog (fun s' _ => requestHandled s req s') s []) :
    ElfPartialRunsTo elfBytes pre post oom prog tracePost
      (fun _ => Responsive prog (fun s _ req => requestReady s req)
        (fun s _ req s' _ => requestHandled s req s')) :=
  AtomSep.elfPartialRunsTo_and_responsive arm64MachineOpLaws h h0 hstep hresp

/-! ### Physical-Memory Shift Simulation (`processRunsTo_of_physMem_shift`, `elfRunsTo_universal_of_budgeted`) -/

private def PhysMemInv (f : State → State) : Prop :=
  ∀ s n, f (s.setPhysMemAvail n) = (f s).setPhysMemAvail n

private def SvcSimRel (rel : Syscall.SyscallRel) : Prop :=
  ∀ s1 s1' m2, rel s1 s1' →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', rel (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', rel (s1.setPhysMemAvail m2) s2' ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta)

private theorem setPhysMemAvail_idem (s : State) (m n : Nat) :
    (s.setPhysMemAvail m).setPhysMemAvail n = s.setPhysMemAvail n := rfl

private theorem setPhysMemAvail_self (s : State) :
    s.setPhysMemAvail s.physMemAvail = s := rfl

private theorem physMemInv_physMemAvail {f : State → State} (hf : PhysMemInv f) (s : State) :
    (f s).physMemAvail = s.physMemAvail := by
  have h := congrArg CpuState.physMemAvail (hf s s.physMemAvail)
  simpa [CpuState.setPhysMemAvail, CpuState.physMemAvail] using h

private theorem svcSimRel_of_physMemInv {f : State → State} (hf : PhysMemInv f) :
    SvcSimRel (SvcRel.ofFn f) := by
  intro s1 s1' m2 h
  rw [SvcRel.ofFn] at h
  subst h
  refine Or.inr ⟨f (s1.setPhysMemAvail m2), rfl, Or.inr ⟨m2, hf s1 m2, ?_⟩⟩
  intro delta hdelta
  rw [physMemInv_physMemAvail hf s1, hdelta]

private theorem setPhysMemAvail_readReg64 (s : State) (n : Nat) (r : Reg) :
    (s.setPhysMemAvail n).readReg64 r = s.readReg64 r := rfl
private theorem setPhysMemAvail_readReg32 (s : State) (n : Nat) (r : Reg) :
    (s.setPhysMemAvail n).readReg32 r = s.readReg32 r := rfl
private theorem setPhysMemAvail_readReg (s : State) (n : Nat) (w : Width) (r : Reg) :
    (s.setPhysMemAvail n).readReg w r = s.readReg w r := rfl
private theorem setPhysMemAvail_readVReg128_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readVReg128 = s.readVReg128 := rfl
private theorem setPhysMemAvail_readVReg64 (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readVReg64 i = s.readVReg64 i := rfl
private theorem setPhysMemAvail_readVReg32 (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readVReg32 i = s.readVReg32 i := rfl
private theorem setPhysMemAvail_readVReg16 (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readVReg16 i = s.readVReg16 i := rfl
private theorem setPhysMemAvail_getSigAction (s : State) (n : Nat) (sig : BitVec 32) :
    (s.setPhysMemAvail n).getSigAction sig = s.getSigAction sig := rfl
private theorem setPhysMemAvail_exclWillFail (s : State) (n : Nat) :
    (s.setPhysMemAvail n).exclWillFail = s.exclWillFail := rfl
private theorem setPhysMemAvail_checkRegSPAligned (s : State) (n : Nat) (r : Reg) :
    checkRegSPAligned (s.setPhysMemAvail n) r = checkRegSPAligned s r := rfl
private theorem setPhysMemAvail_checkAddrSPAligned (s : State) (n : Nat) (a : AddrMode) :
    checkAddrSPAligned (s.setPhysMemAvail n) a = checkAddrSPAligned s a := rfl
private theorem setPhysMemAvail_evalAddrMode (s : State) (n : Nat) (a : AddrMode) :
    evalAddrMode (s.setPhysMemAvail n) a = evalAddrMode s a := rfl
private theorem setPhysMemAvail_mem (s : State) (n : Nat) :
    (s.setPhysMemAvail n).mem = s.mem := rfl
private theorem setPhysMemAvail_fs (s : State) (n : Nat) :
    (s.setPhysMemAvail n).fs = s.fs := rfl
private theorem setPhysMemAvail_pc (s : State) (n : Nat) :
    (s.setPhysMemAvail n).pc = s.pc := rfl
private theorem setPhysMemAvail_sp (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sp = s.sp := rfl
private theorem setPhysMemAvail_regs (s : State) (n : Nat) :
    (s.setPhysMemAvail n).regs = s.regs := rfl
private theorem setPhysMemAvail_pstate (s : State) (n : Nat) :
    (s.setPhysMemAvail n).pstate = s.pstate := rfl
private theorem setPhysMemAvail_fpsr (s : State) (n : Nat) :
    (s.setPhysMemAvail n).fpsr = s.fpsr := rfl
private theorem setPhysMemAvail_tpidrEl0 (s : State) (n : Nat) :
    (s.setPhysMemAvail n).tpidrEl0 = s.tpidrEl0 := rfl
private theorem setPhysMemAvail_brkStart (s : State) (n : Nat) :
    (s.setPhysMemAvail n).brkStart = s.brkStart := rfl
private theorem setPhysMemAvail_brk (s : State) (n : Nat) :
    (s.setPhysMemAvail n).brk = s.brk := rfl
private theorem setPhysMemAvail_trace (s : State) (n : Nat) :
    (s.setPhysMemAvail n).trace = s.trace := rfl
private theorem setPhysMemAvail_status (s : State) (n : Nat) :
    (s.setPhysMemAvail n).status = s.status := rfl
private theorem setPhysMemAvail_sigAltStack (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sigAltStack = s.sigAltStack := rfl
private theorem setPhysMemAvail_sigMask (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sigMask = s.sigMask := rfl
private theorem setPhysMemAvail_sigPending (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sigPending = s.sigPending := rfl
private theorem setPhysMemAvail_dit (s : State) (n : Nat) :
    (s.setPhysMemAvail n).dit = s.dit := rfl
private theorem setPhysMemAvail_writeReg64 (s : State) (n : Nat) (r : Reg) (v : BitVec 64) :
    (s.setPhysMemAvail n).writeReg64 r v = (s.writeReg64 r v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeReg32 (s : State) (n : Nat) (r : Reg) (v : BitVec 32) :
    (s.setPhysMemAvail n).writeReg32 r v = (s.writeReg32 r v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeReg (s : State) (n : Nat) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.setPhysMemAvail n).writeReg w r v = (s.writeReg w r v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeVReg128 (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 128) :
    (s.setPhysMemAvail n).writeVReg128 i v = (s.writeVReg128 i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeVReg64 (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 64) :
    (s.setPhysMemAvail n).writeVReg64 i v = (s.writeVReg64 i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeVReg32 (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 32) :
    (s.setPhysMemAvail n).writeVReg32 i v = (s.writeVReg32 i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeVReg16 (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 16) :
    (s.setPhysMemAvail n).writeVReg16 i v = (s.writeVReg16 i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_advancePC (s : State) (n : Nat) :
    (s.setPhysMemAvail n).advancePC = s.advancePC.setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setPC (s : State) (n : Nat) (pc : BitVec 64) :
    (s.setPhysMemAvail n).setPC pc = (s.setPC pc).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setPState (s : State) (n : Nat) (ps : PState) :
    (s.setPhysMemAvail n).setPState ps = (s.setPState ps).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setFpsr (s : State) (n : Nat) (f : BitVec 32) :
    (s.setPhysMemAvail n).setFpsr f = (s.setFpsr f).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_orFpsr (s : State) (n : Nat) (f : BitVec 32) :
    (s.setPhysMemAvail n).orFpsr f = (s.orFpsr f).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setMem (s : State) (n : Nat) (m : Memory) :
    (s.setPhysMemAvail n).setMem m = (s.setMem m).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setStatus (s : State) (n : Nat) (st : ExecStatus) :
    (s.setPhysMemAvail n).setStatus st = (s.setStatus st).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setBrk (s : State) (n : Nat) (b : BitVec 64) :
    (s.setPhysMemAvail n).setBrk b = (s.setBrk b).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setFs (s : State) (n : Nat) (fs : FsState) :
    (s.setPhysMemAvail n).setFs fs = (s.setFs fs).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSigAction (s : State) (n : Nat) (sig : BitVec 32) (act : SigAction) :
    (s.setPhysMemAvail n).setSigAction sig act = (s.setSigAction sig act).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSigAltStack (s : State) (n : Nat) (sas : SigAltStack) :
    (s.setPhysMemAvail n).setSigAltStack sas = (s.setSigAltStack sas).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSigMask (s : State) (n : Nat) (m : BitVec 64) :
    (s.setPhysMemAvail n).setSigMask m = (s.setSigMask m).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSigPending (s : State) (n : Nat) (p : BitVec 64) :
    (s.setPhysMemAvail n).setSigPending p = (s.setSigPending p).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setDit (s : State) (n : Nat) (d : Bool) :
    (s.setPhysMemAvail n).setDit d = (s.setDit d).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_stepExclOracle (s : State) (n : Nat) :
    (s.setPhysMemAvail n).stepExclOracle = s.stepExclOracle.setPhysMemAvail n := rfl
private theorem setPhysMemAvail_appendTrace (s : State) (n : Nat) (evs : List TraceEvent) :
    (s.setPhysMemAvail n).appendTrace evs = (s.appendTrace evs).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_vregs (s : State) (n : Nat) :
    (s.setPhysMemAvail n).vregs = s.vregs := rfl
private theorem setPhysMemAvail_exclFails (s : State) (n : Nat) :
    (s.setPhysMemAvail n).exclFails = s.exclFails := rfl
private theorem setPhysMemAvail_spAligned (s : State) (n : Nat) :
    (s.setPhysMemAvail n).spAligned = s.spAligned := rfl
private theorem setPhysMemAvail_readVReg128 (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readVReg128 i = s.readVReg128 i := rfl
private theorem setPhysMemAvail_readReg64_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readReg64 = s.readReg64 := rfl
private theorem setPhysMemAvail_readReg32_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readReg32 = s.readReg32 := rfl
private theorem setPhysMemAvail_readReg_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readReg = s.readReg := rfl
private theorem setPhysMemAvail_readVReg64_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readVReg64 = s.readVReg64 := rfl
private theorem setPhysMemAvail_readVReg32_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readVReg32 = s.readVReg32 := rfl
private theorem setPhysMemAvail_readVReg16_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readVReg16 = s.readVReg16 := rfl
private theorem setPhysMemAvail_checkRegSPAligned_fn (s : State) (n : Nat) :
    checkRegSPAligned (s.setPhysMemAvail n) = checkRegSPAligned s := rfl
private theorem setPhysMemAvail_setPhysMemAvail (s : State) (m n : Nat) :
    (s.setPhysMemAvail m).setPhysMemAvail n = s.setPhysMemAvail n := rfl
private theorem ite_eq_cond {α : Sort _} (b : Bool) (t e : α) :
    (if b = true then t else e) = cond b t e := by
  cases b <;> rfl
private theorem cond_setPhysMemAvail (b : Bool) (t e : State) (n : Nat) :
    (cond b t e).setPhysMemAvail n = cond b (t.setPhysMemAvail n) (e.setPhysMemAvail n) := by
  cases b <;> rfl
private theorem cond_writeReg (b : Bool) (t e : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (cond b t e).writeReg w r v = cond b (t.writeReg w r v) (e.writeReg w r v) := by
  cases b <;> rfl
private theorem cond_advancePC (b : Bool) (t e : State) :
    (cond b t e).advancePC = cond b t.advancePC e.advancePC := by
  cases b <;> rfl
private theorem ite_setPhysMemAvail {c : Prop} [Decidable c] (a b : State) (n : Nat) :
    (if c then a else b).setPhysMemAvail n =
      if c then a.setPhysMemAvail n else b.setPhysMemAvail n := by
  split <;> rfl
private theorem setPhysMemAvail_sve (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sve = s.sve := rfl
private theorem setPhysMemAvail_readZReg (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readZReg i = s.readZReg i := rfl
private theorem setPhysMemAvail_readPReg (s : State) (n : Nat) (i : BitVec 4) :
    (s.setPhysMemAvail n).readPReg i = s.readPReg i := rfl
private theorem setPhysMemAvail_readFfr (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readFfr = s.readFfr := rfl
private theorem setPhysMemAvail_writeZReg (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 2048) :
    (s.setPhysMemAvail n).writeZReg i v = (s.writeZReg i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writePReg (s : State) (n : Nat) (i : BitVec 4) (v : BitVec 256) :
    (s.setPhysMemAvail n).writePReg i v = (s.writePReg i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeFfr (s : State) (n : Nat) (v : BitVec 256) :
    (s.setPhysMemAvail n).writeFfr v = (s.writeFfr v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSve (s : State) (n : Nat) (sve : SveState) :
    (s.setPhysMemAvail n).setSve sve = (s.setSve sve).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_mk (regs : RegFile) (vregs : VRegFile) (sp pc : BitVec 64)
    (pstate : PState) (mem : Memory) (tpidrEl0 : BitVec 64) (fpsr : BitVec 32)
    (dit : Bool) (exclFails : List Bool) (sve : SveState) (status : ExecStatus) (s : State) (n : Nat) :
    (CpuState.mk regs vregs sp pc pstate mem tpidrEl0 fpsr dit exclFails sve status
      (s.setPhysMemAvail n).os) =
    (CpuState.mk regs vregs sp pc pstate mem tpidrEl0 fpsr dit exclFails sve status
      s.os).setPhysMemAvail n := rfl

private theorem simdLoadRegs_setPhysMemAvail (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State) (n : Nat),
      simdLoadRegs sz m k vt ea (s.setPhysMemAvail n) =
        (simdLoadRegs sz m k vt ea s).setPhysMemAvail n
  | 0, _, _, _, _ => rfl
  | k + 1, vt, ea, s, n => by
    unfold simdLoadRegs
    rw [setPhysMemAvail_writeVReg128]
    exact simdLoadRegs_setPhysMemAvail sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _ n

private def srSetPhys (r : AsmCore.SyscallResult) (n : Nat) : AsmCore.SyscallResult :=
  { r with os := r.os.setPhysMemAvail n }

private theorem setPhysMemAvail_os (s : State) (n : Nat) : (s.setPhysMemAvail n).os = s.os.setPhysMemAvail n := rfl
private theorem osSetPhys_fs (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).fs = os.fs := rfl
private theorem osSetPhys_physMemAvail (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).physMemAvail = n := rfl
private theorem osSetPhys_brk (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).brk = os.brk := rfl
private theorem osSetPhys_brkStart (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).brkStart = os.brkStart := rfl
private theorem osSetPhys_sigMask (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).sigMask = os.sigMask := rfl
private theorem osSetPhys_sigPending (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).sigPending = os.sigPending := rfl
private theorem osSetPhys_sigAltStack (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).sigAltStack = os.sigAltStack := rfl
private theorem osSetPhys_rlimits (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).rlimits = os.rlimits := rfl
private theorem osSetPhys_totalVm (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).totalVm = os.totalVm := rfl
private theorem osSetPhys_dataVm (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).dataVm = os.dataVm := rfl
private theorem osSetPhys_dataSegBytes (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).dataSegBytes = os.dataSegBytes := rfl
private theorem osSetPhys_isStackByte (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).isStackByte = os.isStackByte := rfl
private theorem osSetPhys_rlimitAsExceeded (os : LinuxOsState) (n add : Nat) :
    (os.setPhysMemAvail n).rlimitAsExceeded add = os.rlimitAsExceeded add := rfl
private theorem osSetPhys_rlimitDataExceeded (os : LinuxOsState) (n add : Nat) :
    (os.setPhysMemAvail n).rlimitDataExceeded add = os.rlimitDataExceeded add := rfl
private theorem osSetPhys_checkBrkDataRlimit (os : LinuxOsState) (n : Nat) (a : BitVec 64) :
    (os.setPhysMemAvail n).checkBrkDataRlimit a = os.checkBrkDataRlimit a := rfl
private theorem osSetPhys_getSigAction (os : LinuxOsState) (n : Nat) (sig : BitVec 32) :
    (os.setPhysMemAvail n).getSigAction sig = os.getSigAction sig := rfl
private theorem osSetPhys_fsizeExceededResult (mem : Memory) (os : LinuxOsState) (n : Nat) :
    AsmCore.fsizeExceededResult mem (os.setPhysMemAvail n) =
      srSetPhys (AsmCore.fsizeExceededResult mem os) n := by
  unfold AsmCore.fsizeExceededResult
  dsimp only [LinuxOsState.setPhysMemAvail, LinuxOsState.getSigAction]
  split
  · rfl
  · split <;> rfl

private theorem applySyscallResult_srSetPhys (s : State) (r : AsmCore.SyscallResult) (n : Nat) :
    applySyscallResult (s.setPhysMemAvail n) (srSetPhys r n) =
      (applySyscallResult s r).setPhysMemAvail n := by
  cases r.status <;> rfl

private theorem physMemInv_of_os
    {f : AsmCore.SyscallAbi → AsmCore.SyscallArgs → Memory → LinuxOsState → AsmCore.SyscallResult}
    (hf : ∀ args mem os n,
      f arm64Abi args mem (os.setPhysMemAvail n) = srSetPhys (f arm64Abi args mem os) n) :
    PhysMemInv (fun s => applySyscallResult s (f arm64Abi (arm64Args s) s.mem s.os)) := by
  intro s n
  have hargs : arm64Args (s.setPhysMemAvail n) = arm64Args s := rfl
  change applySyscallResult (s.setPhysMemAvail n)
      (f arm64Abi (arm64Args (s.setPhysMemAvail n)) s.mem (s.os.setPhysMemAvail n)) = _
  rw [hargs, hf, applySyscallResult_srSetPhys]

private theorem eq_of_ite_sr {c : Prop} [inst : Decidable c]
    {a1 b1 a2 b2 : AsmCore.SyscallResult} {n : Nat}
    (ht : a1 = srSetPhys a2 n) (hf : b1 = srSetPhys b2 n) :
    (if c then a1 else b1) = srSetPhys (if c then a2 else b2) n := by
  cases inst <;> assumption

private theorem applyOpenVerdict_os_setPhysMemAvail (mem : Memory) (os : LinuxOsState) (n : Nat)
    (v : OpenVerdict) :
    AsmCore.applyOpenVerdict mem (os.setPhysMemAvail n) v =
      srSetPhys (AsmCore.applyOpenVerdict mem os v) n := by
  cases v with
  | opened _ _ ch => cases ch <;> rfl
  | errno _ => rfl
  | trap _ => rfl

private theorem eq_of_ite_physMem {c : Prop} [inst : Decidable c] {a1 b1 a2 b2 : State} {n : Nat}
    (ht : a1 = a2.setPhysMemAvail n) (hf : b1 = b2.setPhysMemAvail n) :
    (if c then a1 else b1) = (if c then a2 else b2).setPhysMemAvail n := by
  cases inst
  · exact hf
  · exact ht

private theorem eq_of_ite_writeReg_adv_physMem {c : Prop} [inst : Decidable c]
    {a1 b1 a2 b2 : State} {w : Width} {r : Reg} {v1 v2 : BitVec 64} {n : Nat}
    (hv : v1 = v2) (ht : a1 = a2.setPhysMemAvail n) (hf : b1 = b2.setPhysMemAvail n) :
    ((if c then a1 else b1).writeReg w r v1).advancePC =
      ((if c then a2 else b2).writeReg w r v2).advancePC.setPhysMemAvail n := by
  subst hv
  cases inst
  · change (b1.writeReg w r v1).advancePC = (b2.writeReg w r v1).advancePC.setPhysMemAvail n
    rw [hf]; rfl
  · change (a1.writeReg w r v1).advancePC = (a2.writeReg w r v1).advancePC.setPhysMemAvail n
    rw [ht]; rfl

private theorem eq_of_ite_writeReg2_adv_physMem {c : Prop} [inst : Decidable c]
    {a1 b1 a2 b2 : State} {w : Width} {r1 r2 : Reg} {u1 u2 v1 v2 : BitVec 64} {n : Nat}
    (hu : u1 = u2) (hv : v1 = v2)
    (ht : a1 = a2.setPhysMemAvail n) (hf : b1 = b2.setPhysMemAvail n) :
    (((if c then a1 else b1).writeReg w r1 u1).writeReg w r2 v1).advancePC =
      (((if c then a2 else b2).writeReg w r1 u2).writeReg w r2 v2).advancePC.setPhysMemAvail n := by
  subst hu; subst hv
  cases inst
  · change ((b1.writeReg w r1 u1).writeReg w r2 v1).advancePC =
      ((b2.writeReg w r1 u1).writeReg w r2 v1).advancePC.setPhysMemAvail n
    rw [hf]; rfl
  · change ((a1.writeReg w r1 u1).writeReg w r2 v1).advancePC =
      ((a2.writeReg w r1 u1).writeReg w r2 v1).advancePC.setPhysMemAvail n
    rw [ht]; rfl

private theorem readIovecs_os_setPhysMemAvail (mem : Memory) (os : LinuxOsState) (n : Nat) :
    ∀ (k : Nat) (vec : BitVec 64),
      AsmCore.readIovecs mem (os.setPhysMemAvail n) vec k =
        match AsmCore.readIovecs mem os vec k with
        | .ok segs => .ok segs
        | .error e => .error (srSetPhys e n)
  | 0, _ => rfl
  | k + 1, vec => by
    unfold AsmCore.readIovecs
    cases !mem.allPerm (·.r) vec 16
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases !mem.canRead vec 16
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (mem.read64 (vec + 8#64)).slt 0#64
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [readIovecs_os_setPhysMemAvail mem os n k (vec + 16#64)]
          cases AsmCore.readIovecs mem os (vec + 16#64) k <;> rfl
        · simp only [↓reduceIte]; rfl
      · simp only [↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl

private theorem execIovLoop_os_setPhysMemAvail
    {step : AsmCore.SyscallHandler}
    (hstep : ∀ args mem os n,
      step arm64Abi args mem (os.setPhysMemAvail n) = srSetPhys (step arm64Abi args mem os) n)
    (args : AsmCore.SyscallArgs) (n : Nat) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat),
      AsmCore.execIovLoop step arm64Abi args mem (os.setPhysMemAvail n) acc segs =
        srSetPhys (AsmCore.execIovLoop step arm64Abi args mem os acc segs) n
  | [], _, _, _ => rfl
  | (base, len) :: rest, mem, os, acc => by
    unfold AsmCore.execIovLoop
    rw [hstep]
    generalize step arm64Abi { args with a1 := base, a2 := len } mem os = r
    cases r with
    | mk m o st rt wr ap =>
      cases st
      · dsimp only [srSetPhys]
        cases rt.slt 0#64
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact eq_of_ite_sr rfl (execIovLoop_os_setPhysMemAvail hstep args n rest m o _)
        · simp only [↓reduceIte]
          exact eq_of_ite_sr rfl rfl
      all_goals rfl
    all_goals rfl

private theorem applySimdResult_setPhysMemAvail (s : State) (n : Nat)
    (rd : BitVec 5) (r : Except String (BitVec 128)) :
    applySimdResult (s.setPhysMemAvail n) rd r = (applySimdResult s rd r).setPhysMemAvail n := by
  cases r <;> rfl

private theorem applySimdSatResult_setPhysMemAvail (s : State) (n : Nat)
    (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    applySimdSatResult (s.setPhysMemAvail n) rd r f =
      (applySimdSatResult s rd r f).setPhysMemAvail n := by
  cases r <;> cases f <;> rfl

private theorem physMemInv_execAddSubImm (w : Width) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) :
    PhysMemInv (execAddSubImm w op rd rn imm12 shift12) := by
  intro s n; dsimp only [execAddSubImm]; repeat rw [setPhysMemAvail_readReg]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem physMemInv_execAddSubExt (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (ext : ExtendType) (amount : Nat) :
    PhysMemInv (execAddSubExt w op rd rn rm ext amount) := by
  intro s n; dsimp only [execAddSubExt]
  repeat rw [setPhysMemAvail_readReg]
  repeat rw [setPhysMemAvail_readReg64]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem physMemInv_execAddSubShift (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) :
    PhysMemInv (execAddSubShift w op rd rn rm shift amount) := by
  intro s n; dsimp only [execAddSubShift]; repeat rw [setPhysMemAvail_readReg]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem physMemInv_execAddSubCarry (w : Width) (op : AddSubOp) (rd rn rm : Reg) :
    PhysMemInv (execAddSubCarry w op rd rn rm) := by
  intro s n; dsimp only [execAddSubCarry]
  repeat rw [setPhysMemAvail_readReg]
  repeat rw [setPhysMemAvail_pstate]
  cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;> rfl

private theorem physMemInv_execLogicalImm (w : Width) (op : LogicalOp) (rd rn : Reg)
    (mask : BitVec 64) : PhysMemInv (execLogicalImm w op rd rn mask) := by
  intro s n; dsimp only [execLogicalImm]
  repeat rw [setPhysMemAvail_readReg]
  repeat rw [setPhysMemAvail_pstate]
  cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;> rfl

private theorem physMemInv_execLogicalShift (w : Width) (op : LogicalOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) :
    PhysMemInv (execLogicalShift w op rd rn rm shift amount) := by
  intro s n; dsimp only [execLogicalShift]
  repeat rw [setPhysMemAvail_readReg]
  repeat rw [setPhysMemAvail_pstate]
  cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;> rfl

private theorem physMemInv_execCondCompare (w : Width) (isSub isImm : Bool)
    (rn : Reg) (rhs : BitVec 64) (rm : Reg) (nzcv : BitVec 4) (cond : CondCode) :
    PhysMemInv (execCondCompare w isSub isImm rn rhs rm nzcv cond) := by
  intro s n; dsimp only [execCondCompare]
  repeat rw [setPhysMemAvail_pstate]
  repeat rw [setPhysMemAvail_readReg]
  apply eq_of_ite_physMem
  · cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> rfl
  · rfl

private theorem physMemInv_execLdr (w : Width) (sz : MemWidth) (signed : Bool)
    (rt : Reg) (addr : AddrMode) : PhysMemInv (execLdr w sz signed rt addr) := by
  intro s n
  dsimp only [execLdr]
  rw [setPhysMemAvail_evalAddrMode]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]

private theorem physMemInv_execStr (sz : MemWidth) (rt : Reg) (addr : AddrMode) :
    PhysMemInv (execStr sz rt addr) := by
  intro s n
  dsimp only [execStr]
  rw [setPhysMemAvail_evalAddrMode]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_setStatus,
      setPhysMemAvail_setMem, setPhysMemAvail_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_setStatus,
      setPhysMemAvail_setMem, setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]

private theorem physMemInv_execLdp (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode) :
    PhysMemInv (execLdp w signed rt1 rt2 addr) := by
  intro s n
  dsimp only [execLdp]
  rw [setPhysMemAvail_evalAddrMode]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]

private theorem physMemInv_execStp (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) :
    PhysMemInv (execStp w rt1 rt2 addr) := by
  intro s n
  dsimp only [execStp]
  rw [setPhysMemAvail_evalAddrMode]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_setStatus,
      setPhysMemAvail_setMem, setPhysMemAvail_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_setStatus,
      setPhysMemAvail_setMem, setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]

private theorem physMemInv_ldarStlr (sz : MemWidth) (isLoad : Bool) (rn rt : Reg) :
    PhysMemInv (execInstPure (.ldarStlr sz isLoad rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
    setPhysMemAvail_setMem, setPhysMemAvail_advancePC]

private theorem physMemInv_ldxr (sz : MemWidth) (acq : Bool) (rn rt : Reg) :
    PhysMemInv (execInstPure (.ldxr sz acq rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
    setPhysMemAvail_advancePC]

private theorem physMemInv_stxr (sz : MemWidth) (rel : Bool) (rs rn rt : Reg) :
    PhysMemInv (execInstPure (.stxr sz rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_exclWillFail, setPhysMemAvail_stepExclOracle,
    setPhysMemAvail_setStatus, setPhysMemAvail_writeReg, setPhysMemAvail_setMem,
    setPhysMemAvail_advancePC]

private theorem physMemInv_ldxp (sz : MemWidth) (acq : Bool) (rn rt rt2 : Reg) :
    PhysMemInv (execInstPure (.ldxp sz acq rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
    setPhysMemAvail_advancePC]

private theorem physMemInv_stxp (sz : MemWidth) (rel : Bool) (rs rn rt rt2 : Reg) :
    PhysMemInv (execInstPure (.stxp sz rel rs rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_exclWillFail, setPhysMemAvail_stepExclOracle,
    setPhysMemAvail_setStatus, setPhysMemAvail_writeReg, setPhysMemAvail_setMem,
    setPhysMemAvail_advancePC]

private theorem physMemInv_cas (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) :
    PhysMemInv (execInstPure (.cas sz acq rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, cond_writeReg, cond_advancePC,
    setPhysMemAvail_setStatus, setPhysMemAvail_setMem, setPhysMemAvail_writeReg,
    setPhysMemAvail_advancePC]

private theorem physMemInv_casp (sz : MemWidth) (acq rel : Bool) (rs rs2 rn rt rt2 : Reg) :
    PhysMemInv (execInstPure (.casp sz acq rel rs rs2 rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_readReg_fn,
    setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, cond_writeReg, cond_advancePC,
    setPhysMemAvail_setStatus, setPhysMemAvail_setMem, setPhysMemAvail_writeReg,
    setPhysMemAvail_advancePC]

private theorem physMemInv_atomicRmw (op : AtomicOp) (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) :
    PhysMemInv (execInstPure (.atomicRmw op sz acq rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_setMem,
    setPhysMemAvail_writeReg, setPhysMemAvail_advancePC]

private theorem physMemInv_ldapr (sz : MemWidth) (rn rt : Reg) :
    PhysMemInv (execInstPure (.ldapr sz rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
    setPhysMemAvail_advancePC]

private theorem physMemInv_ldapurStlur (sz : MemWidth) (opc : BitVec 2) (rn rt : Reg) (offset : BitVec 64) :
    PhysMemInv (execInstPure (.ldapurStlur sz opc rn rt offset)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_setMem,
    setPhysMemAvail_writeReg, setPhysMemAvail_advancePC]

private theorem physMemInv_simdLdSt1Single (isLoad q postIdx : Bool) (rm : VReg)
    (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) :
    PhysMemInv (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_readVReg128_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail,
    setPhysMemAvail_regs, setPhysMemAvail_vregs, setPhysMemAvail_sp, setPhysMemAvail_pc,
    setPhysMemAvail_pstate, setPhysMemAvail_tpidrEl0, setPhysMemAvail_fpsr,
    setPhysMemAvail_dit, setPhysMemAvail_exclFails, setPhysMemAvail_sve,
    setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128, setPhysMemAvail_writeReg64,
    setPhysMemAvail_setMem, setPhysMemAvail_advancePC, setPhysMemAvail_mk]

private theorem physMemInv_postIdx_finish (n : Nat) (postIdx : Bool)
    (rn : Reg) (eaInc : BitVec 64) {s1 s1' : State} (h1 : s1' = s1.setPhysMemAvail n) :
    (if postIdx then (s1'.writeReg64 rn eaInc).advancePC else s1'.advancePC) =
    (if postIdx then (s1.writeReg64 rn eaInc).advancePC else s1.advancePC).setPhysMemAvail n := by
  subst h1; cases postIdx <;> rfl

private theorem physMemInv_simdLdStSingle (isLoad q postIdx : Bool) (selem : Nat) (rm : VReg)
    (scale : BitVec 2) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) :
    PhysMemInv (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_readVReg128_fn, setPhysMemAvail_mem]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  dsimp only
  apply eq_of_ite_physMem
  · apply eq_of_ite_physMem; · rfl
    refine physMemInv_postIdx_finish n postIdx rn _ ?_
    by_cases h3 : selem >= 3 <;> by_cases h4 : selem >= 4 <;>
      simp only [h3, h4, ↓reduceIte, setPhysMemAvail_writeVReg128]
  · apply eq_of_ite_physMem; · rfl
    exact physMemInv_postIdx_finish n postIdx rn _ (setPhysMemAvail_setMem _ _ _)

private theorem physMemInv_simdLdStMulti (isLoad q : Bool) (size : BitVec 2) (selem : Nat)
    (rn : Reg) (postIdx : Bool) (rm vt : VReg) :
    PhysMemInv (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_readVReg128_fn, setPhysMemAvail_mem]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  dsimp only
  apply eq_of_ite_physMem
  · apply eq_of_ite_physMem; · rfl
    refine physMemInv_postIdx_finish n postIdx rn _ ?_
    by_cases h3 : selem >= 3 <;> by_cases h4 : selem >= 4 <;>
      simp only [h3, h4, ↓reduceIte, setPhysMemAvail_writeVReg128]
  · apply eq_of_ite_physMem; · rfl
    exact physMemInv_postIdx_finish n postIdx rn _ (setPhysMemAvail_setMem _ _ _)

private theorem physMemInv_simdLd1r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : PhysMemInv (execInstPure (.simdLd1r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  exact physMemInv_postIdx_finish n postIdx rn _ (setPhysMemAvail_writeVReg128 _ _ _ _)

private theorem setPhysMemAvail_writeVReg128_2 (s : State) (n : Nat)
    (i1 i2 : VReg) (v1 v2 : BitVec 128) :
    ((s.setPhysMemAvail n).writeVReg128 i1 v1).writeVReg128 i2 v2 =
      ((s.writeVReg128 i1 v1).writeVReg128 i2 v2).setPhysMemAvail n := rfl

private theorem setPhysMemAvail_writeVReg128_3 (s : State) (n : Nat)
    (i1 i2 i3 : VReg) (v1 v2 v3 : BitVec 128) :
    (((s.setPhysMemAvail n).writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3 =
      (((s.writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3).setPhysMemAvail n := rfl

private theorem setPhysMemAvail_writeVReg128_4 (s : State) (n : Nat)
    (i1 i2 i3 i4 : VReg) (v1 v2 v3 v4 : BitVec 128) :
    ((((s.setPhysMemAvail n).writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3).writeVReg128 i4 v4 =
      ((((s.writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3).writeVReg128 i4 v4).setPhysMemAvail n := rfl

private theorem physMemInv_simdLd2r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : PhysMemInv (execInstPure (.simdLd2r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  exact physMemInv_postIdx_finish n postIdx rn _
    (setPhysMemAvail_writeVReg128_2 s n _ _ _ _)

private theorem physMemInv_simdLd3r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : PhysMemInv (execInstPure (.simdLd3r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  exact physMemInv_postIdx_finish n postIdx rn _
    (setPhysMemAvail_writeVReg128_3 s n _ _ _ _ _ _)

private theorem physMemInv_simdLd4r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : PhysMemInv (execInstPure (.simdLd4r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_mem]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  exact physMemInv_postIdx_finish n postIdx rn _
    (setPhysMemAvail_writeVReg128_4 s n _ _ _ _ _ _ _ _)

private theorem physMemInv_simdThreeSame (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 5) (rn rd : VReg) :
    PhysMemInv (execInstPure (.simdThreeSame q u size rm opcode rn rd)) := by
  intro s n
  dsimp only [execInstPure]
  rw [setPhysMemAvail_readVReg128_fn]
  apply eq_of_ite_physMem
  · rcases u with _ | _ <;> rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩ <;>
      first | rfl | exact applySimdSatResult_setPhysMemAvail s n rd _ _ | omega
  · repeat (first | apply eq_of_ite_physMem | rw [applySimdSatResult_setPhysMemAvail] | rfl)

private theorem sve_ite_congr_eq {α : Sort _} {c : Prop} [inst : Decidable c] {a1 a2 b1 b2 : α}
    (ha : a1 = a2) (hb : b1 = b2) : (if c then a1 else b1) = (if c then a2 else b2) := by
  cases inst <;> assumption

private theorem sve_ite_opt_map {α β : Type _} {c : Prop} [inst : Decidable c] (f : α → β)
    {a1 b1 : Option β} {a2 b2 : Option α}
    (ha : a1 = a2.map f) (hb : b1 = b2.map f) :
    (if c then a1 else b1) = (if c then a2 else b2).map f := by
  cases inst <;> assumption

private theorem setPhysMemAvail_execLd1Normal_go (es msz : SveElemSize) (signed : Bool)
    (s : State) (n : Nat) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 2048),
      Sve.execLd1Normal.go es msz signed (s.setPhysMemAvail n) pgVal step rem e curAddr acc =
        Sve.execLd1Normal.go es msz signed s pgVal step rem e curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, acc => by
    unfold Sve.execLd1Normal.go; dsimp only
    simp only [setPhysMemAvail_mem]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execLd1Normal_go ..))
      (setPhysMemAvail_execLd1Normal_go ..)

private theorem setPhysMemAvail_execLd1Normal (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execLd1Normal es msz signed pg zt addr (s.setPhysMemAvail n) =
      (Sve.execLd1Normal es msz signed pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execLd1Normal]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_execLd1Normal_go]
  cases Sve.execLd1Normal.go es msz signed s (s.readPReg (pg.zeroExtend 4))
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr 0#2048 <;> rfl

private theorem setPhysMemAvail_execLd1 (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execLd1 kind es msz signed pg zt addr (s.setPhysMemAvail n) =
      (Sve.execLd1 kind es msz signed pg zt addr s).setPhysMemAvail n := by
  cases kind with
  | normal | nonTemporal => exact setPhysMemAvail_execLd1Normal ..
  | firstFault | nonFault => rfl

private theorem setPhysMemAvail_execSt1 (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execSt1 es msz pg zt addr (s.setPhysMemAvail n) =
      (Sve.execSt1 es msz pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execSt1]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_readZReg, setPhysMemAvail_mem]
  cases Sve.execSt1.go es msz (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem setPhysMemAvail_execLd1rq_goQuad (es : SveElemSize) (s : State) (n : Nat)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 128),
      Sve.execLd1rq.goQuad es (s.setPhysMemAvail n) pgVal step rem e curAddr acc =
        Sve.execLd1rq.goQuad es s pgVal step rem e curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, acc => by
    unfold Sve.execLd1rq.goQuad; dsimp only
    simp only [setPhysMemAvail_mem]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execLd1rq_goQuad ..))
      (setPhysMemAvail_execLd1rq_goQuad ..)

private theorem setPhysMemAvail_execLd1rq (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execLd1rq es pg zt addr (s.setPhysMemAvail n) =
      (Sve.execLd1rq es pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execLd1rq]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_execLd1rq_goQuad]
  cases Sve.execLd1rq.goQuad es s (s.readPReg (pg.zeroExtend 4)) (BitVec.ofNat 64 es.bytes)
      (16 / es.bytes) 0 addr 0#128 <;> rfl

private theorem setPhysMemAvail_execLdN_goLane (nreg : Nat) (es : SveElemSize) (addr : BitVec 64)
    (s : State) (n : Nat) (pgVal : BitVec 256) (r : Nat) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execLdN.goLane nreg es addr (s.setPhysMemAvail n) pgVal r rem e acc =
        Sve.execLdN.goLane nreg es addr s pgVal r rem e acc
  | 0, _, _ => rfl
  | k + 1, e, acc => by
    unfold Sve.execLdN.goLane; dsimp only
    simp only [setPhysMemAvail_mem]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execLdN_goLane ..))
      (setPhysMemAvail_execLdN_goLane ..)

private theorem setPhysMemAvail_execLdN_goRegs (zt : BitVec 5)
    (loadOneReg : Nat → Option (BitVec 2048)) (n : Nat) :
    ∀ (rem r : Nat) (cur : State),
      Sve.execLdN.goRegs zt loadOneReg rem r (cur.setPhysMemAvail n) =
        (Sve.execLdN.goRegs zt loadOneReg rem r cur).map (·.setPhysMemAvail n)
  | 0, _, _ => rfl
  | k + 1, r, cur => by
    unfold Sve.execLdN.goRegs
    cases loadOneReg r with
    | none => rfl
    | some zVal =>
      exact setPhysMemAvail_execLdN_goRegs zt loadOneReg n k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal)

private theorem setPhysMemAvail_execLdN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execLdN nreg es pg zt addr (s.setPhysMemAvail n) =
      (Sve.execLdN nreg es pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execLdN]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg]
  have hload : (fun r => Sve.execLdN.goLane nreg es addr (s.setPhysMemAvail n) (s.readPReg (pg.zeroExtend 4)) r
        (es.lanes s.sve.vlBytes) 0 0#2048) =
      (fun r => Sve.execLdN.goLane nreg es addr s (s.readPReg (pg.zeroExtend 4)) r
        (es.lanes s.sve.vlBytes) 0 0#2048) := by
    funext r; exact setPhysMemAvail_execLdN_goLane ..
  rw [hload, setPhysMemAvail_execLdN_goRegs]
  cases Sve.execLdN.goRegs zt _ nreg 0 s <;> rfl

private theorem setPhysMemAvail_execStN_goReg (es : SveElemSize) (zt : BitVec 5) (s : State) (n : Nat)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remR r e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execStN.goReg es zt (s.setPhysMemAvail n) pgVal step remR r e curAddr curMem =
        Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem
  | 0, _, _, _, _ => rfl
  | k + 1, r, e, curAddr, curMem => by
    unfold Sve.execStN.goReg; dsimp only
    simp only [setPhysMemAvail_readZReg]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execStN_goReg ..))
      (setPhysMemAvail_execStN_goReg ..)

private theorem setPhysMemAvail_execStN_goLane (nreg : Nat) (es : SveElemSize) (zt : BitVec 5)
    (s : State) (n : Nat) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execStN.goLane nreg es zt (s.setPhysMemAvail n) pgVal step remE e curAddr curMem =
        Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, curMem => by
    unfold Sve.execStN.goLane
    rw [setPhysMemAvail_execStN_goReg]
    cases Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rfl
    | some p => exact setPhysMemAvail_execStN_goLane nreg es zt s n pgVal step k (e + 1) p.2 p.1

private theorem setPhysMemAvail_execStN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execStN nreg es pg zt addr (s.setPhysMemAvail n) =
      (Sve.execStN nreg es pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execStN]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_mem,
    setPhysMemAvail_execStN_goLane]
  cases Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4)) (BitVec.ofNat 64 es.bytes)
      (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem setPhysMemAvail_goGatherSV (s : State) (n : Nat)
    (msz : SveElemSize) (signed offSigned offIs64 : Bool)
    (es : SveElemSize) (pgVal : BitVec 256) (base : BitVec 64)
    (zmVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execMemOrCtrl?.goGatherSV (s.setPhysMemAvail n) msz signed offSigned offIs64
          es pgVal base zmVal scale rem e acc =
        Sve.execMemOrCtrl?.goGatherSV s msz signed offSigned offIs64
          es pgVal base zmVal scale rem e acc
  | 0, _, _ => rfl
  | k + 1, e, acc => by
    unfold Sve.execMemOrCtrl?.goGatherSV; dsimp only
    simp only [setPhysMemAvail_mem]
    exact sve_ite_congr_eq
      (sve_ite_congr_eq rfl (setPhysMemAvail_goGatherSV ..))
      (setPhysMemAvail_goGatherSV ..)

private theorem setPhysMemAvail_goGatherVI (s : State) (n : Nat)
    (is64 : Bool) (msz : SveElemSize) (signed : Bool)
    (es : SveElemSize) (pgVal : BitVec 256)
    (znVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execMemOrCtrl?.goGatherVI (s.setPhysMemAvail n) is64 msz signed
          es pgVal znVal immOff rem e acc =
        Sve.execMemOrCtrl?.goGatherVI s is64 msz signed
          es pgVal znVal immOff rem e acc
  | 0, _, _ => rfl
  | k + 1, e, acc => by
    unfold Sve.execMemOrCtrl?.goGatherVI; dsimp only
    simp only [setPhysMemAvail_mem]
    exact sve_ite_congr_eq
      (sve_ite_congr_eq rfl (setPhysMemAvail_goGatherVI ..))
      (setPhysMemAvail_goGatherVI ..)

private theorem setPhysMemAvail_execMemOrCtrl? (op : SveInstr) (s : State) (n : Nat) :
    Sve.execMemOrCtrl? op (s.setPhysMemAvail n) =
      (Sve.execMemOrCtrl? op s).map (·.setPhysMemAvail n) := by
  cases op with
  | ld1Imm kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    cases kind with
    | firstFault | nonFault => rfl
    | normal | nonTemporal =>
      simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64]
      exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLd1 ..))
  | ld1Reg kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    cases kind with
    | firstFault | nonFault => rfl
    | normal | nonTemporal =>
      simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
      exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLd1 ..))
  | st1Imm _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execSt1 ..))
  | st1Reg _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execSt1 ..))
  | ld1rqImm _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLd1rq ..))
  | ld1rqReg _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLd1rq ..))
  | ldNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLdN ..))
  | ldNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLdN ..))
  | stNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execStN ..))
  | stNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execStN ..))
  | ld1GatherScalarVec _ _ _ firstFault _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    cases firstFault with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, setPhysMemAvail_spAligned, setPhysMemAvail_sve,
        setPhysMemAvail_readReg64, setPhysMemAvail_readPReg, setPhysMemAvail_readZReg,
        setPhysMemAvail_goGatherSV]
      refine sve_ite_opt_map _ rfl ?_
      cases Sve.execMemOrCtrl?.goGatherSV s _ _ _ _ _ _ _ _ _ _ _ _ <;> rfl
  | ld1GatherVecImm _ _ _ firstFault _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    cases firstFault with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, setPhysMemAvail_sve, setPhysMemAvail_readPReg,
        setPhysMemAvail_readZReg, setPhysMemAvail_goGatherVI]
      cases Sve.execMemOrCtrl?.goGatherVI s _ _ _ _ _ _ _ _ _ _ <;> rfl
  | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64,
      setPhysMemAvail_readPReg, setPhysMemAvail_readZReg, setPhysMemAvail_mem]
    refine sve_ite_opt_map _ rfl ?_
    cases Sve.execMemOrCtrl?.goScatterSV _ _ _ _ _ _ _ _ _ _ _ s.mem <;> rfl
  | st1ScatterVecImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_readZReg, setPhysMemAvail_mem]
    cases Sve.execMemOrCtrl?.goScatterVI _ _ _ _ _ _ _ _ _ s.mem <;> rfl
  | _ =>
    dsimp only [Sve.execMemOrCtrl?]
    try simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_pstate,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_readPReg,
      setPhysMemAvail_readZReg, setPhysMemAvail_readFfr]
    repeat (first | rfl | apply sve_ite_opt_map _ | (split <;> try rfl))

private theorem setPhysMemAvail_execArith? (op : SveInstr) (s : State) (n : Nat) :
    Sve.execArith? op (s.setPhysMemAvail n) =
      (Sve.execArith? op s).map (·.setPhysMemAvail n) := by
  cases op <;> (
    dsimp only [Sve.execArith?]
    try simp only [setPhysMemAvail_sve, setPhysMemAvail_readReg64, setPhysMemAvail_readVReg64,
      setPhysMemAvail_readZReg, setPhysMemAvail_readPReg]
    repeat (first | rfl | apply sve_ite_opt_map _ | (split <;> try rfl)))

private theorem setPhysMemAvail_execFp? (op : SveInstr) (s : State) (n : Nat) :
    Sve.execFp? op (s.setPhysMemAvail n) =
      (Sve.execFp? op s).map (·.setPhysMemAvail n) := by
  cases op <;> (
    dsimp only [Sve.execFp?]
    repeat (first | rfl | apply sve_ite_opt_map _ | (split <;> try rfl)))

private theorem physMemInv_execSveInst (op : SveInstr) : PhysMemInv (execSveInst op) := by
  intro s n
  unfold execSveInst
  rw [setPhysMemAvail_execMemOrCtrl?, setPhysMemAvail_execArith?, setPhysMemAvail_execFp?]
  cases Sve.execMemOrCtrl? op s with
  | some s' => rfl
  | none =>
    cases Sve.execArith? op s with
    | some s' => rfl
    | none =>
      cases Sve.execFp? op s with
      | some s' => rfl
      | none => rfl

private theorem physMemInv_execInst_noSyscalls (inst : Instr) :
    PhysMemInv (execInstPure inst) := by
  intro s n
  cases inst with
  | ldarStlr sz isLoad rn rt => exact physMemInv_ldarStlr sz isLoad rn rt s n
  | ldxr sz acq rn rt => exact physMemInv_ldxr sz acq rn rt s n
  | stxr sz rel rs rn rt => exact physMemInv_stxr sz rel rs rn rt s n
  | ldxp sz acq rn rt rt2 => exact physMemInv_ldxp sz acq rn rt rt2 s n
  | stxp sz rel rs rn rt rt2 => exact physMemInv_stxp sz rel rs rn rt rt2 s n
  | cas sz acq rel rs rn rt => exact physMemInv_cas sz acq rel rs rn rt s n
  | casp sz acq rel rs rs2 rn rt rt2 => exact physMemInv_casp sz acq rel rs rs2 rn rt rt2 s n
  | atomicRmw op sz acq rel rs rn rt => exact physMemInv_atomicRmw op sz acq rel rs rn rt s n
  | ldapr sz rn rt => exact physMemInv_ldapr sz rn rt s n
  | ldapurStlur sz opc rn rt offset => exact physMemInv_ldapurStlur sz opc rn rt offset s n
  | addSubImm w op rd rn imm12 shift12 => exact physMemInv_execAddSubImm w op rd rn imm12 shift12 s n
  | addSubExt w op rd rn rm ext amount => exact physMemInv_execAddSubExt w op rd rn rm ext amount s n
  | addSubShift w op rd rn rm shift amount => exact physMemInv_execAddSubShift w op rd rn rm shift amount s n
  | addSubCarry w op rd rn rm => exact physMemInv_execAddSubCarry w op rd rn rm s n
  | logicalImm w op rd rn mask => exact physMemInv_execLogicalImm w op rd rn mask s n
  | logicalShift w op rd rn rm shift amount => exact physMemInv_execLogicalShift w op rd rn rm shift amount s n
  | condCompareReg w isSub rn rm nzcv cond =>
    exact physMemInv_execCondCompare w isSub false rn 0#64 rm nzcv cond s n
  | condCompareImm w isSub rn imm5 nzcv cond =>
    exact physMemInv_execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s n
  | ldr w sz signed rt addr => exact physMemInv_execLdr w sz signed rt addr s n
  | str sz rt addr => exact physMemInv_execStr sz rt addr s n
  | ldp w signed rt1 rt2 addr => exact physMemInv_execLdp w signed rt1 rt2 addr s n
  | stp w rt1 rt2 addr => exact physMemInv_execStp w rt1 rt2 addr s n
  | ldnp sz rn rt rt2 offset =>
    exact physMemInv_execLdp (match sz with | .X64 => .W64 | _ => .W32) false rt rt2 (.Offset rn offset) s n
  | stnp sz rn rt rt2 offset =>
    exact physMemInv_execStp (match sz with | .X64 => .W64 | _ => .W32) rt rt2 (.Offset rn offset) s n
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_evalAddrMode]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128,
        setPhysMemAvail_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128,
        setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_evalAddrMode]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_readVReg128,
        setPhysMemAvail_setStatus, setPhysMemAvail_setMem, setPhysMemAvail_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_readVReg128,
        setPhysMemAvail_setStatus, setPhysMemAvail_setMem, setPhysMemAvail_writeReg64,
        setPhysMemAvail_advancePC]
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_evalAddrMode]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128,
        setPhysMemAvail_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128,
        setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_evalAddrMode]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_readVReg128,
        setPhysMemAvail_setStatus, setPhysMemAvail_setMem, setPhysMemAvail_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_readVReg128,
        setPhysMemAvail_setStatus, setPhysMemAvail_setMem, setPhysMemAvail_writeReg64,
        setPhysMemAvail_advancePC]
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact physMemInv_simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt s n
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    exact physMemInv_simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt s n
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact physMemInv_simdLdStMulti isLoad q size selem rn postIdx rm vt s n
  | simdLd1r q size rn postIdx rm vt => exact physMemInv_simdLd1r q size rn postIdx rm vt s n
  | simdLd2r q size rn postIdx rm vt => exact physMemInv_simdLd2r q size rn postIdx rm vt s n
  | simdLd3r q size rn postIdx rm vt => exact physMemInv_simdLd3r q size rn postIdx rm vt s n
  | simdLd4r q size rn postIdx rm vt => exact physMemInv_simdLd4r q size rn postIdx rm vt s n
  | simdThreeSame q u size rm opcode rn rd =>
    exact physMemInv_simdThreeSame q u size rm opcode rn rd s n
  | sve op =>
    exact physMemInv_execSveInst op s n
  | _ =>
    dsimp only [execInstPure]
    try dsimp only [execLdrLit, execMoveWide, execBitfield,
      execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    try rw [setPhysMemAvail_readVReg128_fn]
    try rw [setPhysMemAvail_readVReg64_fn]
    try rw [setPhysMemAvail_readVReg32_fn]
    try rw [setPhysMemAvail_readVReg16_fn]
    try rw [setPhysMemAvail_readReg64_fn]
    try rw [setPhysMemAvail_readReg32_fn]
    try rw [setPhysMemAvail_readReg_fn]
    try rw [setPhysMemAvail_checkRegSPAligned_fn]
    try rw [setPhysMemAvail_mem]
    try simp only [ite_eq_cond]
    simp only [
      cond_setPhysMemAvail, ite_setPhysMemAvail,
      setPhysMemAvail_pc, setPhysMemAvail_sp,
      setPhysMemAvail_regs, setPhysMemAvail_vregs, setPhysMemAvail_pstate,
      setPhysMemAvail_fpsr, setPhysMemAvail_tpidrEl0, setPhysMemAvail_status,
      setPhysMemAvail_dit, setPhysMemAvail_exclFails, setPhysMemAvail_sve,
      setPhysMemAvail_writeReg64, setPhysMemAvail_writeReg32, setPhysMemAvail_writeReg,
      setPhysMemAvail_writeVReg128, setPhysMemAvail_writeVReg64, setPhysMemAvail_writeVReg32,
      setPhysMemAvail_writeVReg16,
      setPhysMemAvail_advancePC, setPhysMemAvail_setPC, setPhysMemAvail_setPState,
      setPhysMemAvail_setFpsr, setPhysMemAvail_orFpsr, setPhysMemAvail_setMem,
      setPhysMemAvail_setStatus, setPhysMemAvail_setDit,
      applySimdResult_setPhysMemAvail, applySimdSatResult_setPhysMemAvail,
      simdLoadRegs_setPhysMemAvail, setPhysMemAvail_mk]
    try with_reducible rfl

private theorem physMemInv_os_execReadCommon (b : Bool) :
    ∀ args mem os n,
      AsmCore.execReadCommon arm64Abi args mem (os.setPhysMemAvail n) b =
        srSetPhys (AsmCore.execReadCommon arm64Abi args mem os b) n := by
  intro args mem os n
  dsimp only [AsmCore.execReadCommon]
  simp only [osSetPhys_fs]
  apply eq_of_ite_sr; · rfl
  apply eq_of_ite_sr; · rfl
  cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
  | none => exact eq_of_ite_sr rfl rfl
  | some desc =>
    cases b <;> cases os.fs.stdinQueue <;> (try dsimp only; repeat (first | apply eq_of_ite_sr | rfl))

private theorem physMemInv_execRead : PhysMemInv execRead :=
  physMemInv_of_os (physMemInv_os_execReadCommon false)

private theorem physMemInv_execPread64 : PhysMemInv execPread64 :=
  physMemInv_of_os (physMemInv_os_execReadCommon true)

private theorem physMemInv_os_execWrite :
    ∀ args mem os n,
      AsmCore.execWrite arm64Abi args mem (os.setPhysMemAvail n) =
        srSetPhys (AsmCore.execWrite arm64Abi args mem os) n := by
  intro args mem os n
  dsimp only [AsmCore.execWrite, LinuxOsState.setPhysMemAvail]
  apply eq_of_ite_sr; · rfl
  cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
  | none => exact eq_of_ite_sr rfl rfl
  | some desc =>
    dsimp only
    apply eq_of_ite_sr
    · repeat (first | apply eq_of_ite_sr | rfl)
    · apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      cases os.rlimits.rlimFsize with
      | none =>
        dsimp only
        repeat (first | apply eq_of_ite_sr | rfl)
      | some lim =>
        by_cases hlim : decide (os.fs.writePos desc ≥ lim) = true
        · simp only [hlim, ↓reduceIte]
          exact osSetPhys_fsizeExceededResult mem os n
        · simp only [hlim, Bool.false_eq_true, ↓reduceIte]
          repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execWrite : PhysMemInv execWrite :=
  physMemInv_of_os physMemInv_os_execWrite

private theorem physMemInv_execLseek : PhysMemInv execLseek :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execLseek]
    simp only [osSetPhys_fs]
    apply eq_of_ite_sr; · rfl
    cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
    | none => exact eq_of_ite_sr rfl rfl
    | some desc =>
      try dsimp only
      cases desc.kind <;> cases os.fs.stdioKindOf ((args.a0.truncate 32).zeroExtend 64) desc <;>
        repeat (first | apply eq_of_ite_sr | split | rfl)

private theorem physMemInv_os_execRwvCommon {step : AsmCore.SyscallHandler}
    (hstep : ∀ args mem os n,
      step arm64Abi args mem (os.setPhysMemAvail n) = srSetPhys (step arm64Abi args mem os) n)
    (isRead : Bool) :
    ∀ args mem os n,
      AsmCore.execRwvCommon step isRead arm64Abi args mem (os.setPhysMemAvail n) =
        srSetPhys (AsmCore.execRwvCommon step isRead arm64Abi args mem os) n := by
  intro args mem os n
  unfold AsmCore.execRwvCommon
  dsimp only
  rw [hstep]
  generalize step arm64Abi { args with a1 := 0#64, a2 := 0#64 } mem os = probe
  cases probe with
  | mk m o st rt wr ap =>
    cases st
    · dsimp only [srSetPhys]
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      rw [readIovecs_os_setPhysMemAvail]
      cases AsmCore.readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
      | error _ => rfl
      | ok segs =>
        dsimp only
        simp only [osSetPhys_fs, osSetPhys_rlimits]
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr
        · cases os.rlimits.rlimFsize with
          | none => exact execIovLoop_os_setPhysMemAvail hstep args n segs mem os 0
          | some lim =>
            cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
            | none => exact execIovLoop_os_setPhysMemAvail hstep args n segs mem os 0
            | some desc =>
              dsimp only
              apply eq_of_ite_sr
              · apply eq_of_ite_sr
                · exact osSetPhys_fsizeExceededResult mem os n
                · exact execIovLoop_os_setPhysMemAvail hstep args n
                    (AsmCore.truncateIovecs segs (lim - os.fs.writePos desc)) mem os 0
              · exact execIovLoop_os_setPhysMemAvail hstep args n segs mem os 0
        · exact execIovLoop_os_setPhysMemAvail hstep args n segs mem os 0
    all_goals rfl

private theorem physMemInv_execReadv : PhysMemInv execReadv :=
  physMemInv_of_os (physMemInv_os_execRwvCommon (physMemInv_os_execReadCommon false) true)

private theorem physMemInv_execWritev : PhysMemInv execWritev :=
  physMemInv_of_os (physMemInv_os_execRwvCommon physMemInv_os_execWrite false)

private theorem physMemInv_execOpenat : PhysMemInv execOpenat :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execOpenat]
    simp only [osSetPhys_fs]
    cases AsmCore.checkOpenFlags arm64Abi (args.a2.truncate 32) with
    | some v => exact applyOpenVerdict_os_setPhysMemAvail mem os n v
    | none =>
      apply eq_of_ite_sr; · rfl
      cases readCString mem args.a1 with
      | trap _ => rfl
      | errno _ => cases os.fs.allocFd <;> rfl
      | ok _ => exact applyOpenVerdict_os_setPhysMemAvail mem os n _

private theorem physMemInv_execClose : PhysMemInv execClose :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execClose]
    simp only [osSetPhys_fs]
    apply eq_of_ite_sr; · rfl
    cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
    | none => exact eq_of_ite_sr rfl rfl
    | some desc => try dsimp only; repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execFstat : PhysMemInv execFstat :=
  physMemInv_of_os fun args mem os n => by
    unfold AsmCore.execFstat
    dsimp only
    simp only [osSetPhys_fs]
    generalize encodeLinuxStat = enc
    apply eq_of_ite_sr; · rfl
    cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
    | none => exact eq_of_ite_sr rfl rfl
    | some desc =>
      dsimp only
      repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execFcntl : PhysMemInv execFcntl :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFcntl]
    simp only [osSetPhys_fs]
    apply eq_of_ite_sr; · rfl
    cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
    | none => exact eq_of_ite_sr rfl rfl
    | some desc =>
      try dsimp only
      repeat (first | apply eq_of_ite_sr | split | rfl)

private theorem physMemInv_execIoctl : PhysMemInv execIoctl :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execIoctl]
    simp only [osSetPhys_fs]
    generalize os.fs.ttyWinsize.toBytes = wb
    generalize os.fs.ttyTermios.toBytes = tb
    apply eq_of_ite_sr; · rfl
    cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
    | none => exact eq_of_ite_sr rfl rfl
    | some desc =>
      try dsimp only
      cases desc.kind <;> cases os.fs.stdioKindOf ((args.a0.truncate 32).zeroExtend 64) desc <;>
        repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execPpoll : PhysMemInv execPpoll :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execPpoll]
    simp only [osSetPhys_fs]
    repeat (first | apply eq_of_ite_sr | rfl)
    cases evalPpollEntries os.fs mem args.a0 (args.a1.truncate 32).toNat 0 0 with
    | none => rfl
    | some p =>
      rcases p with ⟨_, _⟩
      try dsimp only
      repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execExit : PhysMemInv execExit := fun _ _ => rfl
private theorem physMemInv_execSetTidAddress : PhysMemInv execSetTidAddress := fun _ _ => rfl
private theorem physMemInv_execGetpid : PhysMemInv execGetpid := fun _ _ => rfl

private theorem physMemInv_execFutex : PhysMemInv execFutex :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFutex]
    repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execRtSigprocmask : PhysMemInv execRtSigprocmask :=
  physMemInv_of_os fun args mem os n => by
    unfold AsmCore.execRtSigprocmask
    dsimp only
    simp only [osSetPhys_sigMask]
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    cases args.a1 == 0#64 <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, osSetPhys_sigMask, osSetPhys_sigPending];
       repeat (first | apply eq_of_ite_sr | rfl))

private theorem physMemInv_execSigaltstack : PhysMemInv execSigaltstack :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execSigaltstack]
    simp only [osSetPhys_sigAltStack]
    generalize SigAltStack.toBytes os.sigAltStack args.sp = oldBs
    cases args.a0 == 0#64
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (mem.read32 (args.a0 + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; repeat (first | apply eq_of_ite_sr | rfl))
    · simp only [↓reduceIte]
      repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execRtSigaction : PhysMemInv execRtSigaction :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execRtSigaction]
    simp only [osSetPhys_getSigAction]
    generalize SigAction.toBytes (os.getSigAction (args.a0.truncate 32)) = oldBs
    cases args.a1 == 0#64
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (args.a0.truncate 32 == LINUX_SIGABRT && mem.read64 args.a1 == SIG_IGN) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; repeat (first | apply eq_of_ite_sr | rfl))
    · simp only [↓reduceIte]
      repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execTkill : PhysMemInv execTkill :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execTkill]
    simp only [osSetPhys_sigMask, osSetPhys_sigPending, osSetPhys_getSigAction]
    repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execTgkill : PhysMemInv execTgkill :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execTgkill]
    simp only [osSetPhys_sigMask, osSetPhys_sigPending, osSetPhys_getSigAction]
    repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execMadvise : PhysMemInv execMadvise :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execMadvise]
    repeat (first | apply eq_of_ite_sr | rfl)

private def SrSim (delta : Nat) (rHi rLo : AsmCore.SyscallResult) : Prop :=
  rLo.status = .OutOfMemory ∨ rHi = srSetPhys rLo (rLo.os.physMemAvail + delta)

private theorem svcSimRel_eq_id {s1 s1' a1 a2 : State} {m2 : Nat}
    (h : s1' = a1) (heq : a2 = a1.setPhysMemAvail m2)
    (hpm : a1.physMemAvail = s1.physMemAvail) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', s2' = a2 ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', s2' = a2 ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) := by
  subst h
  exact Or.inr ⟨a2, rfl, Or.inr ⟨m2, heq, fun _ hd => by rw [hpm, hd]⟩⟩

private theorem svcSimRel_eq_shift {s1 s1' a1 a2 : State} {m2 m2' : Nat}
    (h : s1' = a1) (heq : a2 = a1.setPhysMemAvail m2')
    (hshift : ∀ delta, s1.physMemAvail = m2 + delta → a1.physMemAvail = m2' + delta) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', s2' = a2 ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', s2' = a2 ∧
      (s2'.status = .OutOfMemory ∨
        ∃ k, s2' = s1'.setPhysMemAvail k ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = k + delta) := by
  subst h
  exact Or.inr ⟨a2, rfl, Or.inr ⟨m2', heq, hshift⟩⟩

private theorem svcSimRel_of_ite {c : Prop} [inst : Decidable c]
    {s1 s1' : State} {m2 : Nat} {P1 P2 : Prop} {Q1 Q2 : State → Prop}
    (h : if c then P1 else P2)
    (ht : P1 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q1 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q1 s2' ∧
        (s2'.status = .OutOfMemory ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta))
    (hf : P2 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q2 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q2 s2' ∧
        (s2'.status = .OutOfMemory ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta)) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', (if c then Q1 s2' else Q2 s2') ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', (if c then Q1 s2' else Q2 s2') ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) := by
  cases inst with
  | isFalse hc => simp only [hc, ↓reduceIte] at h ⊢; exact hf h
  | isTrue hc => simp only [hc, ↓reduceIte] at h ⊢; exact ht h

private theorem svcSimRel_of_or {s1 s1' : State} {m2 : Nat} {P1 P2 : Prop} {Q1 Q2 : State → Prop}
    (h : P1 ∨ P2)
    (hl : P1 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q1 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q1 s2' ∧
        (s2'.status = .OutOfMemory ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta))
    (hr : P2 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q2 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q2 s2' ∧
        (s2'.status = .OutOfMemory ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta)) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', (Q1 s2' ∨ Q2 s2') ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', (Q1 s2' ∨ Q2 s2') ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) := by
  rcases h with h1 | h2
  · rcases hl h1 with ⟨hoom, hback⟩ | ⟨s2', hq, hrest⟩
    · exact Or.inl ⟨hoom, fun hle => let ⟨s2', hq, h2⟩ := hback hle; ⟨s2', Or.inl hq, h2⟩⟩
    · exact Or.inr ⟨s2', Or.inl hq, hrest⟩
  · rcases hr h2 with ⟨hoom, hback⟩ | ⟨s2', hq, hrest⟩
    · exact Or.inl ⟨hoom, fun hle => let ⟨s2', hq, h2⟩ := hback hle; ⟨s2', Or.inr hq, h2⟩⟩
    · exact Or.inr ⟨s2', Or.inr hq, hrest⟩

private theorem svcSimRel_budget_eq {need avail1 avail2 : Nat} {s1 s1' ok1 ok2 : State} {m2 : Nat}
    (h : s1' = if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1)
    (hmon : m2 ≤ s1.physMemAvail → avail2 ≤ avail1)
    (hshift : ∀ delta, s1.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hok_eq : ok2 = ok1.setPhysMemAvail (avail2 - need))
    (hok_pm : ok1.physMemAvail = avail1 - need) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', s2' = (if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2) ∧
          s2'.status = .OutOfMemory)) ∨
    ∃ s2', s2' = (if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2) ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) := by
  subst h
  by_cases h1ok : need ≤ avail1
  · simp only [h1ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine Or.inr ⟨_, rfl, ?_⟩
    by_cases h2ok : need ≤ avail2
    · simp only [h2ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Or.inr ⟨avail2 - need, hok_eq, fun delta hd => ?_⟩
      have ha := hshift delta hd
      rw [hok_pm]; omega
    · simp only [h2ok, decide_false, Bool.not_false, ↓reduceIte]
      exact Or.inl rfl
  · simp only [h1ok, decide_false, Bool.not_false, ↓reduceIte]
    refine Or.inl ⟨rfl, fun hle => ?_⟩
    have ha := hmon hle
    have h2bad : ¬ need ≤ avail2 := by omega
    simp only [h2bad, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩

private theorem svcSimRel_budget_prop {need avail1 avail2 : Nat} {s1 s1' ok1 ok2 : State} {m2 : Nat}
    (h : if !decide (need ≤ avail1) then s1' = s1.setStatus .OutOfMemory else s1' = ok1)
    (hmon : m2 ≤ s1.physMemAvail → avail2 ≤ avail1)
    (hshift : ∀ delta, s1.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hok_eq : ok2 = ok1.setPhysMemAvail (avail2 - need))
    (hok_pm : ok1.physMemAvail = avail1 - need) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', (if !decide (need ≤ avail2) then s2' = (s1.setPhysMemAvail m2).setStatus .OutOfMemory else s2' = ok2) ∧
          s2'.status = .OutOfMemory)) ∨
    ∃ s2', (if !decide (need ≤ avail2) then s2' = (s1.setPhysMemAvail m2).setStatus .OutOfMemory else s2' = ok2) ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) := by
  by_cases h1ok : need ≤ avail1
  · simp only [h1ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    subst h
    refine Or.inr ?_
    by_cases h2ok : need ≤ avail2
    · simp only [h2ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ok2, rfl, Or.inr ⟨avail2 - need, hok_eq, fun delta hd => ?_⟩⟩
      have ha := hshift delta hd
      rw [hok_pm]; omega
    · simp only [h2ok, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨(s1.setPhysMemAvail m2).setStatus .OutOfMemory, rfl, Or.inl rfl⟩
  · simp only [h1ok, decide_false, Bool.not_false, ↓reduceIte] at h
    subst h
    refine Or.inl ⟨rfl, fun hle => ?_⟩
    have ha := hmon hle
    have h2bad : ¬ need ≤ avail2 := by omega
    simp only [h2bad, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨(s1.setPhysMemAvail m2).setStatus .OutOfMemory, rfl, rfl⟩

private def SvcSimDet (f : State → State) : Prop :=
  ∀ s1 m2,
    ((f s1).status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → (f (s1.setPhysMemAvail m2)).status = .OutOfMemory)) ∨
    ((f (s1.setPhysMemAvail m2)).status = .OutOfMemory ∨
      ∃ m2', f (s1.setPhysMemAvail m2) = (f s1).setPhysMemAvail m2' ∧
        ∀ delta, s1.physMemAvail = m2 + delta → (f s1).physMemAvail = m2' + delta)

private theorem svcSimRel_of_det {f : State → State} (hf : SvcSimDet f) :
    SvcSimRel (SvcRel.ofFn f) := by
  intro s1 s1' m2 h
  rw [SvcRel.ofFn] at h
  subst h
  rcases hf s1 m2 with ⟨hoom, hback⟩ | hrest
  · exact Or.inl ⟨hoom, fun hle => ⟨f (s1.setPhysMemAvail m2), rfl, hback hle⟩⟩
  · exact Or.inr ⟨f (s1.setPhysMemAvail m2), rfl, hrest⟩

private theorem svcSimDet_of_ite {c : Prop} [inst : Decidable c] {s1 a1 b1 a2 b2 : State} {m2 : Nat}
    (ht : (a1.status = .OutOfMemory ∧ (m2 ≤ s1.physMemAvail → a2.status = .OutOfMemory)) ∨
      (a2.status = .OutOfMemory ∨ ∃ m2', a2 = a1.setPhysMemAvail m2' ∧
        ∀ delta, s1.physMemAvail = m2 + delta → a1.physMemAvail = m2' + delta))
    (hf : (b1.status = .OutOfMemory ∧ (m2 ≤ s1.physMemAvail → b2.status = .OutOfMemory)) ∨
      (b2.status = .OutOfMemory ∨ ∃ m2', b2 = b1.setPhysMemAvail m2' ∧
        ∀ delta, s1.physMemAvail = m2 + delta → b1.physMemAvail = m2' + delta)) :
    ((if c then a1 else b1).status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → (if c then a2 else b2).status = .OutOfMemory)) ∨
    ((if c then a2 else b2).status = .OutOfMemory ∨
      ∃ m2', (if c then a2 else b2) = (if c then a1 else b1).setPhysMemAvail m2' ∧
        ∀ delta, s1.physMemAvail = m2 + delta → (if c then a1 else b1).physMemAvail = m2' + delta) := by
  cases inst
  · exact hf
  · exact ht

private theorem svcSimDet_id {s1 a1 a2 : State} {m2 : Nat}
    (heq : a2 = a1.setPhysMemAvail m2)
    (hpm : a1.physMemAvail = s1.physMemAvail) :
    (a1.status = .OutOfMemory ∧ (m2 ≤ s1.physMemAvail → a2.status = .OutOfMemory)) ∨
    (a2.status = .OutOfMemory ∨ ∃ m2', a2 = a1.setPhysMemAvail m2' ∧
      ∀ delta, s1.physMemAvail = m2 + delta → a1.physMemAvail = m2' + delta) :=
  Or.inr (Or.inr ⟨m2, heq, fun _ hd => by rw [hpm, hd]⟩)

private theorem svcSimDet_shift {s1 a1 a2 : State} {m2 delta_pm : Nat}
    (heq : a2 = a1.setPhysMemAvail (m2 + delta_pm))
    (hpm : a1.physMemAvail = s1.physMemAvail + delta_pm) :
    (a1.status = .OutOfMemory ∧ (m2 ≤ s1.physMemAvail → a2.status = .OutOfMemory)) ∨
    (a2.status = .OutOfMemory ∨ ∃ m2', a2 = a1.setPhysMemAvail m2' ∧
      ∀ delta, s1.physMemAvail = m2 + delta → a1.physMemAvail = m2' + delta) :=
  Or.inr (Or.inr ⟨m2 + delta_pm, heq, fun _ hd => by rw [hpm, hd, Nat.add_right_comm]⟩)

private theorem svcSimDet_budget {need avail1 avail2 : Nat} {s1 ok1 ok2 : State} {m2 : Nat}
    (hmon : m2 ≤ s1.physMemAvail → avail2 ≤ avail1)
    (hshift : ∀ delta, s1.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hok_eq : ok2 = ok1.setPhysMemAvail (avail2 - need))
    (hok_pm : ok1.physMemAvail = avail1 - need) :
    ((if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1).status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        (if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2).status = .OutOfMemory)) ∨
    ((if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2).status = .OutOfMemory ∨
      ∃ m2', (if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2) =
          (if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1).setPhysMemAvail m2' ∧
        ∀ delta, s1.physMemAvail = m2 + delta →
          (if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1).physMemAvail = m2' + delta) := by
  by_cases h1ok : need ≤ avail1
  · simp only [h1ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine Or.inr ?_
    by_cases h2ok : need ≤ avail2
    · simp only [h2ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Or.inr ⟨avail2 - need, hok_eq, fun delta hd => ?_⟩
      have ha := hshift delta hd
      rw [hok_pm]; omega
    · simp only [h2ok, decide_false, Bool.not_false, ↓reduceIte]
      exact Or.inl rfl
  · simp only [h1ok, decide_false, Bool.not_false, ↓reduceIte]
    refine Or.inl ⟨rfl, fun hle => ?_⟩
    have ha := hmon hle
    have h2bad : ¬ need ≤ avail2 := by omega
    simp only [h2bad, decide_false, Bool.not_false, ↓reduceIte]
    rfl

private theorem applySyscallResult_ite {c : Prop} [inst : Decidable c] (s : State)
    (a b : AsmCore.SyscallResult) :
    applySyscallResult s (if c then a else b) =
      if c then applySyscallResult s a else applySyscallResult s b := by
  cases inst <;> rfl

private def SvcSimDetSr (s : State) (m2 : Nat) (r1 r2 : AsmCore.SyscallResult) : Prop :=
  ((applySyscallResult s r1).status = .OutOfMemory ∧
    (m2 ≤ s.physMemAvail → (applySyscallResult (s.setPhysMemAvail m2) r2).status = .OutOfMemory)) ∨
  ((applySyscallResult (s.setPhysMemAvail m2) r2).status = .OutOfMemory ∨
    ∃ m2', applySyscallResult (s.setPhysMemAvail m2) r2 = (applySyscallResult s r1).setPhysMemAvail m2' ∧
      ∀ delta, s.physMemAvail = m2 + delta → (applySyscallResult s r1).physMemAvail = m2' + delta)

private theorem svcSimDetSr_of_ite {c : Prop} [inst : Decidable c] {s : State} {m2 : Nat}
    {r1 r1' r2 r2' : AsmCore.SyscallResult}
    (ht : SvcSimDetSr s m2 r1 r2) (hf : SvcSimDetSr s m2 r1' r2') :
    SvcSimDetSr s m2 (if c then r1 else r1') (if c then r2 else r2') := by
  cases inst
  · exact hf
  · exact ht

private theorem svcSimDetSr_id {s : State} {m2 : Nat} {r1 r2 : AsmCore.SyscallResult}
    (heq : applySyscallResult (s.setPhysMemAvail m2) r2 = (applySyscallResult s r1).setPhysMemAvail m2 := by rfl)
    (hpm : (applySyscallResult s r1).physMemAvail = s.physMemAvail := by rfl) :
    SvcSimDetSr s m2 r1 r2 :=
  svcSimDet_id heq hpm

private theorem svcSimDetSr_budget {need avail1 avail2 : Nat} {s : State} {m2 : Nat}
    {ok1 ok2 : AsmCore.SyscallResult}
    (hmon : m2 ≤ s.physMemAvail → avail2 ≤ avail1)
    (hshift : ∀ delta, s.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hok_eq : applySyscallResult (s.setPhysMemAvail m2) ok2 =
      (applySyscallResult s ok1).setPhysMemAvail (avail2 - need) := by rfl)
    (hok_pm : (applySyscallResult s ok1).physMemAvail = avail1 - need := by rfl) :
    SvcSimDetSr s m2
      (if !decide (need ≤ avail1) then AsmCore.SyscallResult.oom s.mem s.os else ok1)
      (if !decide (need ≤ avail2) then AsmCore.SyscallResult.oom s.mem (s.os.setPhysMemAvail m2) else ok2) := by
  unfold SvcSimDetSr
  rw [applySyscallResult_ite, applySyscallResult_ite]
  exact svcSimDet_budget hmon hshift hok_eq hok_pm

private theorem svcSimRel_execMunmap : SvcSimRel (SvcRel.ofFn execMunmap) := by
  apply svcSimRel_of_det
  intro s m2
  change SvcSimDetSr s m2
    (AsmCore.execMunmap arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execMunmap arm64Abi (arm64Args (s.setPhysMemAvail m2)) (s.setPhysMemAvail m2).mem (s.setPhysMemAvail m2).os)
  dsimp only [AsmCore.execMunmap, arm64Abi, arm64Args]
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os,
    osSetPhys_physMemAvail, osSetPhys_totalVm, osSetPhys_dataVm, osSetPhys_isStackByte]
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  exact svcSimDet_shift rfl rfl

private theorem svcSimRel_execBrk : SvcSimRel (SvcRel.ofFn execBrk) := by
  apply svcSimRel_of_det
  intro s m2
  change SvcSimDetSr s m2
    (AsmCore.execBrk arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execBrk arm64Abi (arm64Args (s.setPhysMemAvail m2)) (s.setPhysMemAvail m2).mem (s.setPhysMemAvail m2).os)
  dsimp only [AsmCore.execBrk, arm64Abi, arm64Args]
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem,
    setPhysMemAvail_os, osSetPhys_brkStart, osSetPhys_brk, osSetPhys_physMemAvail,
    osSetPhys_totalVm, osSetPhys_dataVm,
    osSetPhys_isStackByte, osSetPhys_rlimitAsExceeded, osSetPhys_rlimitDataExceeded,
    osSetPhys_checkBrkDataRlimit]
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite
  · apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
    apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
    exact svcSimDet_shift rfl rfl
  · apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
    apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
    exact svcSimDetSr_budget (fun h => h) (fun _ h => h)

private theorem svcSimRel_execMprotect : SvcSimRel (SvcRel.ofFn execMprotect) := by
  apply svcSimRel_of_det
  intro s m2
  change SvcSimDetSr s m2
    (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execMprotect arm64Abi (arm64Args (s.setPhysMemAvail m2)) (s.setPhysMemAvail m2).mem (s.setPhysMemAvail m2).os)
  dsimp only [AsmCore.execMprotect, arm64Abi, arm64Args]
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem,
    setPhysMemAvail_os, osSetPhys_physMemAvail, osSetPhys_totalVm,
    osSetPhys_dataVm, osSetPhys_isStackByte, osSetPhys_rlimitDataExceeded]
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite
  · exact svcSimDetSr_of_ite svcSimDetSr_id
      (svcSimDetSr_of_ite svcSimDetSr_id (svcSimDetSr_of_ite svcSimDetSr_id svcSimDetSr_id))
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite
  · exact svcSimDetSr_of_ite svcSimDetSr_id svcSimDetSr_id
  · apply svcSimDetSr_of_ite
    · exact svcSimDetSr_id
    · apply svcSimDetSr_of_ite
      · exact svcSimDetSr_id
      · exact svcSimDetSr_budget (fun h => h) (fun _ h => h)

private theorem svcSimRel_execClockGettimeRel : SvcSimRel execClockGettimeRel := by
  intro s1 s1' m2 h
  dsimp only [execClockGettimeRel, AsmCore.execClockGettimeRel, arm64Abi, arm64Args] at h ⊢
  repeat rw [setPhysMemAvail_readReg64]
  repeat rw [setPhysMemAvail_mem]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · intro h
    apply svcSimRel_of_ite h
    · intro h; exact svcSimRel_eq_id h rfl rfl
    · rintro ⟨ts, hts⟩
      subst hts
      refine Or.inr ⟨_, ⟨ts, rfl⟩, Or.inr ⟨m2, ?_, fun _ hd => hd⟩⟩
      generalize encodeTimespec ts = bs
      rfl

private theorem svcSimRel_execGetrandomRel : SvcSimRel execGetrandomRel := by
  intro s1 s1' m2 h
  dsimp only [execGetrandomRel, AsmCore.execGetrandomRel, arm64Abi, arm64Args] at h ⊢
  repeat rw [setPhysMemAvail_readReg64]
  repeat rw [setPhysMemAvail_mem]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · intro h
    apply svcSimRel_of_ite h
    · intro h; exact svcSimRel_eq_id h rfl rfl
    · intro h
      apply svcSimRel_of_ite h
      · intro h
        apply svcSimRel_of_ite h
        · intro h; exact svcSimRel_eq_id h rfl rfl
        · intro h; exact svcSimRel_eq_id h rfl rfl
      · intro h
        apply svcSimRel_of_ite h
        · intro h
          apply svcSimRel_of_ite h
          · intro h; exact svcSimRel_eq_id h rfl rfl
          · intro h; exact svcSimRel_eq_id h rfl rfl
        · rintro ⟨bytes, hlen, hbytes⟩
          subst hbytes
          exact Or.inr ⟨_, ⟨bytes, hlen, rfl⟩, Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩

private theorem svcSimRel_execSchedGetaffinityRel : SvcSimRel execSchedGetaffinityRel := by
  intro s1 s1' m2 h
  dsimp only [execSchedGetaffinityRel] at h ⊢
  rw [show arm64Args (s1.setPhysMemAvail m2) = arm64Args s1 from rfl]
  dsimp only [AsmCore.execSchedGetaffinityRel] at h ⊢
  simp only [setPhysMemAvail_mem, setPhysMemAvail_os]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · rintro ⟨nr, hge, hle, h⟩
    split at h
    · next hlt =>
      subst h
      exact Or.inr ⟨_, ⟨nr, hge, hle, by simp only [hlt, ↓reduceIte]; rfl⟩,
        Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩
    · next hlt =>
      rcases h with rfl | h
      · exact Or.inr ⟨_, ⟨nr, hge, hle, by simp only [hlt, ↓reduceIte]; exact Or.inl rfl⟩,
          Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩
      · split at h
        · next hpid =>
          subst h
          exact Or.inr ⟨_, ⟨nr, hge, hle, by simp only [hlt, hpid, ↓reduceIte]; exact Or.inr rfl⟩,
            Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩
        · next hpid =>
          split at h
          · next hpid2 =>
            subst h
            exact Or.inr ⟨_, ⟨nr, hge, hle, by
              simp only [hlt, hpid, hpid2, ↓reduceIte]; exact Or.inr rfl⟩,
              Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩
          · next hpid2 =>
            rcases h with rfl | h
            · exact Or.inr ⟨_, ⟨nr, hge, hle, by
                simp only [hlt, hpid, hpid2, ↓reduceIte]; exact Or.inr (Or.inl rfl)⟩,
                Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩
            · split at h
              · next hcw =>
                split at h
                · next hcw1 =>
                  subst h
                  exact Or.inr ⟨_, ⟨nr, hge, hle, by
                    simp only [hlt, hpid, hpid2, hcw, hcw1, ↓reduceIte]
                    exact Or.inr (Or.inr rfl)⟩,
                    Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩
                · next hcw1 =>
                  subst h
                  exact Or.inr ⟨_, ⟨nr, hge, hle, by
                    simp only [hlt, hpid, hpid2, hcw, hcw1, ↓reduceIte]
                    exact Or.inr (Or.inr rfl)⟩,
                    Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩
              · next hcw =>
                rcases h with ⟨words, rfl⟩
                exact Or.inr ⟨_, ⟨nr, hge, hle, by
                  simp only [hlt, hpid, hpid2, hcw, ↓reduceIte]
                  exact Or.inr (Or.inr ⟨words, rfl⟩)⟩,
                  Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩

private theorem svcSimRel_execMmapAt (s1 s1' : State) (m2 : Nat)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory) (reclaimed oldMapped oldData : Nat)
    (h : s1' = applySyscallResult s1
      (AsmCore.execMmapAt s1.mem s1.os base size prot baseMem reclaimed oldMapped oldData)) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', s2' = applySyscallResult (s1.setPhysMemAvail m2)
          (AsmCore.execMmapAt s1.mem (s1.os.setPhysMemAvail m2) base size prot baseMem reclaimed oldMapped oldData) ∧
          s2'.status = .OutOfMemory)) ∨
    (∃ s2', s2' = applySyscallResult (s1.setPhysMemAvail m2)
        (AsmCore.execMmapAt s1.mem (s1.os.setPhysMemAvail m2) base size prot baseMem reclaimed oldMapped oldData) ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta)) := by
  dsimp only [AsmCore.execMmapAt] at h ⊢
  simp only [applySyscallResult_ite, osSetPhys_physMemAvail, osSetPhys_totalVm, osSetPhys_dataVm,
    osSetPhys_rlimitAsExceeded, osSetPhys_rlimitDataExceeded] at h ⊢
  by_cases hp : (prot == MMAP_PROT_NONE) = true
  · simp only [hp, ↓reduceIte] at h ⊢
    by_cases hlim : (decide (oldMapped < size) && s1.os.rlimitAsExceeded (size - oldMapped)) = true
    · simp only [hlim, ↓reduceIte] at h ⊢
      exact svcSimRel_eq_id h rfl rfl
    · simp only [hlim, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hrecl : (reclaimed == 0) = true
      · simp only [hrecl, ↓reduceIte] at h ⊢
        exact svcSimRel_eq_id h rfl rfl
      · simp only [hrecl, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact svcSimRel_eq_shift h rfl
          (fun _ hd => by
            change s1.physMemAvail + reclaimed = m2 + reclaimed + _
            rw [hd, Nat.add_right_comm])
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hlim : ((decide (oldMapped < size) && s1.os.rlimitAsExceeded (size - oldMapped)) ||
        (decide (oldData < size) && s1.os.rlimitDataExceeded (size - oldData))) = true
    · simp only [hlim, ↓reduceIte] at h ⊢
      exact svcSimRel_eq_id h rfl rfl
    · simp only [hlim, Bool.false_eq_true, ↓reduceIte, applySyscallResult_ite] at h ⊢
      exact svcSimRel_budget_eq h (fun hle => Nat.add_le_add_right hle _)
        (fun _ hd => by change s1.physMemAvail + _ = _ + _; rw [hd, Nat.add_right_comm]) rfl rfl

private theorem svcSimRel_execMmapRel : SvcSimRel execMmapRel := by
  intro s1 s1' m2 h
  dsimp only [execMmapRel, AsmCore.execMmapRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · intro h
    apply svcSimRel_of_ite h
    · intro h; exact svcSimRel_eq_id h rfl rfl
    · intro h
      apply svcSimRel_of_ite h
      · intro h
        apply svcSimRel_of_ite h
        · intro h; exact svcSimRel_eq_id h rfl rfl
        · intro h
          apply svcSimRel_of_ite h
          · intro h; exact svcSimRel_eq_id h rfl rfl
          · intro h
            simpa only [osSetPhys_isStackByte] using
              svcSimRel_execMmapAt s1 s1' m2 (s1.readReg64 Reg.x0)
                (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat) (s1.readReg64 Reg.x2)
                (s1.mem.unmapNonFrozen (s1.readReg64 Reg.x0) (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat))
                (s1.mem.countRw (s1.readReg64 Reg.x0) (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat))
                (s1.mem.countPerm (fun x => x.mapped) (s1.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat))
                (s1.mem.countDataRw s1.os.isStackByte (s1.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat))
                h
      · intro h
        apply svcSimRel_of_or h
        · rintro ⟨base, hval, hbase⟩
          rcases svcSimRel_execMmapAt s1 s1' m2 base
              (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat) (s1.readReg64 Reg.x2)
              s1.mem 0 0 0 hbase with ⟨hoom, hback⟩ | ⟨s2', hs2', hrest⟩
          · refine Or.inl ⟨hoom, fun hle => ?_⟩
            obtain ⟨s2', hs2', hoom2⟩ := hback hle
            exact ⟨s2', ⟨base, hval, hs2'⟩, hoom2⟩
          · exact Or.inr ⟨s2', ⟨base, hval, hs2'⟩, hrest⟩
        · rintro ⟨hno, hoom⟩
          subst hoom
          exact Or.inl ⟨rfl, fun _ => ⟨(s1.setPhysMemAvail m2).setStatus .OutOfMemory, ⟨hno, rfl⟩, rfl⟩⟩

private theorem svcSimRel_execMremapRel : SvcSimRel execMremapRel := by
  intro s1 s1' m2 h
  dsimp only [execMremapRel, AsmCore.execMremapRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os,
    osSetPhys_physMemAvail, osSetPhys_totalVm, osSetPhys_dataVm,
    osSetPhys_isStackByte, osSetPhys_rlimitAsExceeded, osSetPhys_rlimitDataExceeded]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · intro h
    apply svcSimRel_of_ite h
    · intro h; exact svcSimRel_eq_id h rfl rfl
    · intro h
      apply svcSimRel_of_ite h
      · intro h; exact svcSimRel_eq_id h rfl rfl
      · intro h
        apply svcSimRel_of_or h
        · intro h; exact svcSimRel_eq_id h rfl rfl
        · intro h
          apply svcSimRel_of_ite h
          · intro h
            apply svcSimRel_of_ite h
            · intro h; exact svcSimRel_eq_id h rfl rfl
            · intro h
              apply svcSimRel_of_ite h
              · intro h; exact svcSimRel_eq_id h rfl rfl
              · intro h
                apply svcSimRel_of_ite h
                · intro h; exact svcSimRel_eq_id h rfl rfl
                · intro h; exact svcSimRel_eq_id h rfl rfl
          · intro h
            apply svcSimRel_of_ite h
            · intro h; exact svcSimRel_eq_id h rfl rfl
            · intro h
              apply svcSimRel_of_ite h
              · intro h; exact svcSimRel_eq_id h rfl rfl
              · intro h
                apply svcSimRel_of_ite h
                · intro h; exact svcSimRel_eq_id h rfl rfl
                · intro h
                  apply svcSimRel_of_ite h
                  · intro h; exact svcSimRel_eq_id h rfl rfl
                  · intro h
                    apply svcSimRel_of_or h
                    · intro h; exact svcSimRel_eq_id h rfl rfl
                    · intro h
                      apply svcSimRel_of_ite h
                      · intro h
                        by_cases hle : Arm64.pageAlignUp (s1.readReg64 Reg.x2).toNat ≤
                            Arm64.pageAlignUp (s1.readReg64 Reg.x1).toNat
                        · simp only [hle, decide_true, ↓reduceIte] at h ⊢
                          exact svcSimRel_eq_shift h rfl (fun _ hd => by
                            change s1.physMemAvail + _ - _ = _ + _
                            rw [hd, Nat.add_sub_assoc hle, Nat.add_right_comm, ← Nat.add_sub_assoc hle]
                            rfl)
                        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          apply svcSimRel_of_ite h
                          · intro h; exact svcSimRel_eq_id h rfl rfl
                          · intro h
                            apply svcSimRel_of_ite h
                            · intro h; exact svcSimRel_eq_id h rfl rfl
                            · intro h
                              exact svcSimRel_budget_prop h (fun hle => Nat.add_le_add_right hle _)
                                (fun _ hd => by change s1.physMemAvail + _ = _ + _; rw [hd, Nat.add_right_comm]) rfl rfl
                      · intro h
                        apply svcSimRel_of_ite h
                        · intro h; exact svcSimRel_eq_id h rfl rfl
                        · intro h
                          apply svcSimRel_of_or h
                          · rintro ⟨newBase, hval, hbase⟩
                            simp only [applySyscallResult_ite] at hbase ⊢
                            rcases svcSimRel_budget_eq (m2 := m2)
                                (avail2 := m2 + Arm64.pageAlignUp (s1.readReg64 Reg.x1).toNat)
                                hbase (fun h => Nat.add_le_add_right h _)
                                (fun _ h => by change s1.physMemAvail + _ = _ + _; rw [h, Nat.add_right_comm]) rfl rfl with
                              ⟨hoom, hback⟩ | ⟨s2', hs2', hrest⟩
                            · refine Or.inl ⟨hoom, fun hle => ?_⟩
                              obtain ⟨s2', hs2', hoom2⟩ := hback hle
                              exact ⟨s2', ⟨newBase, hval, hs2'⟩, hoom2⟩
                            · exact Or.inr ⟨s2', ⟨newBase, hval, hs2'⟩, hrest⟩
                          · rintro ⟨hno, henomem⟩
                            subst henomem
                            exact Or.inr ⟨_, ⟨hno, rfl⟩, Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩

private theorem svcSimRel_dispatch :
    ∀ (table : List (BitVec 64 × Syscall.SyscallRel)),
      (∀ p ∈ table, SvcSimRel p.2) →
      SvcSimRel (Syscall.dispatch table)
  | [], _ => fun s1 s1' m2 h => by
    unfold Syscall.dispatch List.find? at h ⊢
    exact svcSimRel_eq_id h rfl rfl
  | (nr, rel) :: rest, hall => by
    intro s1 s1' m2 h
    unfold Syscall.dispatch List.find? at h ⊢
    rw [setPhysMemAvail_readReg64]
    cases hmatch : nr == s1.readReg64 Reg.x8
    · simp only [hmatch] at h ⊢
      exact svcSimRel_dispatch rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)) s1 s1' m2 h
    · simp only [hmatch] at h ⊢
      exact hall (nr, rel) (List.Mem.head _) s1 s1' m2 h

private theorem svcSimRel_standard : SvcSimRel Syscall.standard := by
  apply svcSimRel_dispatch Syscall.standardTable
  intro p hp
  simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
    Syscall.randomTable, Syscall.miscTable, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with (((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp)
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execRead
    · exact svcSimRel_of_physMemInv physMemInv_execWrite
    · exact svcSimRel_of_physMemInv physMemInv_execReadv
    · exact svcSimRel_of_physMemInv physMemInv_execWritev
    · exact svcSimRel_of_physMemInv physMemInv_execExit
    · exact svcSimRel_of_physMemInv physMemInv_execExit
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execFcntl
    · exact svcSimRel_of_physMemInv physMemInv_execIoctl
    · exact svcSimRel_of_physMemInv physMemInv_execOpenat
    · exact svcSimRel_of_physMemInv physMemInv_execClose
    · exact svcSimRel_of_physMemInv physMemInv_execLseek
    · exact svcSimRel_of_physMemInv physMemInv_execPread64
    · exact svcSimRel_of_physMemInv physMemInv_execFstat
  · rcases hp with rfl
    exact svcSimRel_of_physMemInv physMemInv_execPpoll
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_execBrk
    · exact svcSimRel_execMunmap
    · exact svcSimRel_execMremapRel
    · exact svcSimRel_execMmapRel
    · exact svcSimRel_execMprotect
    · exact svcSimRel_of_physMemInv physMemInv_execMadvise
  · rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execTkill
    · exact svcSimRel_of_physMemInv physMemInv_execTgkill
    · exact svcSimRel_of_physMemInv physMemInv_execSigaltstack
    · exact svcSimRel_of_physMemInv physMemInv_execRtSigaction
    · exact svcSimRel_of_physMemInv physMemInv_execRtSigprocmask
  · rcases hp with rfl
    exact svcSimRel_execClockGettimeRel
  · rcases hp with rfl
    exact svcSimRel_execGetrandomRel
  · rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execSetTidAddress
    · exact svcSimRel_of_physMemInv physMemInv_execFutex
    · exact svcSimRel_execSchedGetaffinityRel
    · exact svcSimRel_of_physMemInv physMemInv_execGetpid
    · exact svcSimRel_of_physMemInv physMemInv_execGetpid

private theorem svcSimRel_evalSvcRel {svc : Syscall.SyscallRel} (hsvc : SvcSimRel svc) :
    SvcSimRel (evalSvcRel svc) := by
  intro s1 s1' m2 ⟨sRaw1, sve1', hrel1, hvl1, heq1⟩
  subst heq1
  rcases hsvc s1 sRaw1 m2 hrel1 with ⟨hoom, hback⟩ | ⟨sRaw2, hrel2, hoom2 | ⟨m2', heq2, hpm⟩⟩
  · refine Or.inl ⟨hoom, fun hle => ?_⟩
    obtain ⟨sRaw2, hrel2, hoom2⟩ := hback hle
    exact ⟨{ wrapSvcState (s1.setPhysMemAvail m2) sRaw2 with sve := sve1' },
      ⟨sRaw2, sve1', hrel2, hvl1, rfl⟩, hoom2⟩
  · exact Or.inr ⟨{ wrapSvcState (s1.setPhysMemAvail m2) sRaw2 with sve := sve1' },
      ⟨sRaw2, sve1', hrel2, hvl1, rfl⟩, Or.inl hoom2⟩
  · refine Or.inr ⟨{ wrapSvcState (s1.setPhysMemAvail m2) sRaw2 with sve := sve1' },
      ⟨sRaw2, sve1', hrel2, hvl1, rfl⟩, Or.inr ⟨m2', ?_, hpm⟩⟩
    rw [heq2]; rfl

theorem step_pureMem_physMem_sim {s1 s1' : State} (m2 : Nat)
    (hstep : Step Program.pureMem s1 s1') :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', Step Program.pureMem (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', Step Program.pureMem (s1.setPhysMemAvail m2) s2' ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) := by
  cases hstep with
  | exec h_run h_fetch h_not_svc =>
    refine Or.inr ⟨execInstPure _ (s1.setPhysMemAvail m2), Step.exec h_run h_fetch h_not_svc,
      Or.inr ⟨m2, physMemInv_execInst_noSyscalls _ s1 m2, fun _ hd => by
        rw [physMemInv_physMemAvail (physMemInv_execInst_noSyscalls _) s1, hd]⟩⟩
  | exec_svc h_run h_fetch h_svc =>
    rcases svcSimRel_evalSvcRel svcSimRel_standard s1 s1' m2 h_svc with
      ⟨hoom, hback⟩ | ⟨s2', hsvc2, hrest⟩
    · refine Or.inl ⟨hoom, fun hle => ?_⟩
      obtain ⟨s2', hsvc2, hoom2⟩ := hback hle
      exact ⟨s2', Step.exec_svc h_run h_fetch hsvc2, hoom2⟩
    · exact Or.inr ⟨s2', Step.exec_svc h_run h_fetch hsvc2, hrest⟩
  | halt_unmapped h_run h_fetch =>
    exact Or.inr ⟨_, Step.halt_unmapped h_run h_fetch, Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩

abbrev arm64PhysMemShiftArch : ElfInitWorldCore.PhysMemShiftArch where
  M := arm64Machine
  prog := Program.pureMem
  stepEffects := stepEffects
  physMemOf := fun s => s.physMemAvail
  setPhysMemAvail := fun s n => s.setPhysMemAvail n
  setPhysMemAvail_idem := fun _ _ _ => rfl
  setPhysMemAvail_self := fun _ => rfl
  physMemOf_setPhysMemAvail := fun _ _ => rfl
  statusOf_setPhysMemAvail := fun _ _ => rfl
  outcome_ofOsState_setPhysMemAvail := fun _ _ _ => rfl
  outcome_ofOsSignal_setPhysMemAvail := fun _ _ _ => rfl
  loadState_with_physMemAvail := fun img inputs m => by
    unfold arm64Machine ElfImage.loadState
    have hstk :
        buildInitialStack img { inputs with init := { inputs.init with physMemAvail := m } } =
          buildInitialStack img inputs := rfl
    have hfs :
        initFsState { inputs with init := { inputs.init with physMemAvail := m } } =
          initFsState inputs := rfl
    have hmap : ∀ sp,
        initialMappedStackBytes { inputs with init := { inputs.init with physMemAvail := m } } sp =
          initialMappedStackBytes inputs sp := fun _ => rfl
    dsimp only
    rw [hstk, hfs]
    by_cases h1 : (!img.WellFormed) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (inputs.dirs.any fun d => hasLeadingSlash d || hasDotDot d) = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (inputs.files.any fun (p, bs) =>
            hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = true
        · simp only [h3, ↓reduceIte]; rfl
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          cases buildInitialStack img inputs with
          | error _ => rfl
          | ok p =>
            dsimp only [bind, Except.bind, Pure.pure, Except.pure]
            rw [hmap]
            have hite : ∀ {α β} (b : Bool) (e : String) (f : α → β) (x : Except String α),
                Except.map f (if b = true then Except.error e else x) =
                (if b = true then Except.error e else Except.map f x) := by
              intro _ _ b _ _ _; cases b <;> rfl
            rw [hite, hite]
            rfl
  stepReachesTrace_here := StepReachesTrace.here
  stepReachesTrace_step := StepReachesTrace.step
  stepReachesTrace_rec := fun {_ _} hhere hstep {_ _} h => by
    induction h with
    | here hd => exact hhere hd
    | step hr hp hn ih => exact hstep hr hp hn ih
  step_physMem_sim := fun {_ _} m2 hstep => step_pureMem_physMem_sim m2 hstep

/-- Upward physical-memory monotonicity (`+ delta`) for `Program.pureMem`: adding `delta` bytes of
    initial `physMemAvail` to an OOM-free (`oom := fun _ => False`) run preserves termination,
    step safety, and zero-OOM freedom with the exact same `post`. -/
theorem processRunsTo_of_physMem_add {s : State} {post : ProcessOutcome → Prop} (delta : Nat)
    (h : ProcessRunsTo Program.pureMem s post (fun _ => False)) :
    ProcessRunsTo Program.pureMem (s.setPhysMemAvail (s.physMemAvail + delta)) post
      (fun _ => False) :=
  ElfInitWorldCore.processRunsTo_of_physMem_add_core arm64PhysMemShiftArch delta h

/-- Upward physical-memory monotonicity (`s.physMemAvail ≤ m`) for `Program.pureMem`: raising
    `physMemAvail` to any `m ≥ s.physMemAvail` preserves `ProcessRunsTo ... (fun _ => False)`. -/
theorem processRunsTo_of_physMem_ge {s : State} {post : ProcessOutcome → Prop} {m : Nat}
    (hle : s.physMemAvail ≤ m)
    (h : ProcessRunsTo Program.pureMem s post (fun _ => False)) :
    ProcessRunsTo Program.pureMem (s.setPhysMemAvail m) post (fun _ => False) :=
  ElfInitWorldCore.processRunsTo_of_physMem_ge_core arm64PhysMemShiftArch hle h

/-- Bidirectional physical-memory shift simulation for `Program.pureMem`: if `s.setPhysMemAvail B`
    runs to completion without OOM (`oom := fun _ => False`) for some budget `B : Nat`, then for
    **any** initial physical-memory budget (`s.physMemAvail < B` or `B ≤ s.physMemAvail`), `s`
    either terminates with the same `post` or stops cleanly with `.OutOfMemory`
    (`oom := fun _ => True`). -/
theorem processRunsTo_of_physMem_shift {s : State} {post : ProcessOutcome → Prop} (B : Nat)
    (h : ProcessRunsTo Program.pureMem (s.setPhysMemAvail B) post (fun _ => False)) :
    ProcessRunsTo Program.pureMem s post (fun _ => True) :=
  ElfInitWorldCore.processRunsTo_of_physMem_shift_core arm64PhysMemShiftArch B h

/-- `ElfImage.loadState` depends on `inputs.init.physMemAvail` solely by setting
    `s0.physMemAvail := inputs.init.physMemAvail`. -/
theorem loadState_with_physMemAvail (img : ElfImage) (inputs : ProcessInputs) (m : Nat) :
    img.loadState { inputs with init := { inputs.init with physMemAvail := m } } =
      (img.loadState inputs).map (fun s0 => s0.setPhysMemAvail m) :=
  arm64PhysMemShiftArch.loadState_with_physMemAvail img inputs m

/-- `ProcessInputs.Valid` is independent of `inputs.init.physMemAvail`. -/
@[simp] theorem valid_with_physMemAvail (inputs : ProcessInputs) (m : Nat) :
    ({ inputs with init := { inputs.init with physMemAvail := m } } : ProcessInputs).Valid ↔
      inputs.Valid :=
  ElfInitWorldCore.validFor_with_physMemAvail arm64Assumptions inputs m

/-- Lift a budgeted OOM-free whole-binary theorem (`ElfRunsTo` under
    `pre inputs ∧ minPhysMem inputs ≤ inputs.init.physMemAvail` with `oom := fun _ _ => False`) to
    an unconditional-memory whole-binary theorem (`ElfRunsTo elfBytes pre post (fun _ _ => True)`)
    requiring neither `img.brkStart` nor `inputs.Valid` side-conditions. -/
theorem elfRunsTo_oomTrue_of_budgeted {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hbud : ElfRunsTo elfBytes
      (fun inputs => pre inputs ∧ minPhysMem inputs ≤ inputs.init.physMemAvail)
      post (fun _ _ => False) Program.pureMem)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  ElfInitWorldCore.elfRunsTo_oomTrue_of_budgeted_core arm64PhysMemShiftArch minPhysMem hbud
    hpre_shift hpost_eq hmin_eq

/-- Whole-binary `ElfRunsTo ... (fun _ _ => True)` adequacy at VA slot granularity `g` from
    budgeted `ExecAt`: if `ExecAt` holds whenever `minPhysMem inputs ≤ inputs.init.physMemAvail`,
    then `ElfRunsTo` holds with `oom := fun _ _ => True` for **all** `inputs` satisfying `pre`
    regardless of initial `physMemAvail`. -/
theorem elfRunsTo_universal_of_execAt_budgeted_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_oomTrue_of_budgeted minPhysMem
    (elfRunsTo_of_loadState_execAt_at g hparse hbrk
      (fun inputs h => hvalid inputs h.1)
      (fun inputs s0 h hs0 => hexec inputs s0 h.1 h.2 hs0))
    hpre_shift hpost_eq hmin_eq

theorem elfRunsTo_universal_of_execAt_budgeted {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ ExecAt (post inputs) img.entry)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_oomTrue_of_budgeted minPhysMem
    (elfRunsTo_of_loadState_execAt hparse hbrk
      (fun inputs h => hvalid inputs h.1)
      (fun inputs s0 h hs0 => hexec inputs s0 h.1 h.2 hs0))
    hpre_shift hpost_eq hmin_eq

/-- Whole-binary `ElfRunsTo ... (fun _ _ => True)` adequacy at VA slot granularity `g` from
    budgeted `Reaches ... ⌜False⌝`. -/
theorem elfRunsTo_universal_of_budgeted_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝))
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_oomTrue_of_budgeted minPhysMem
    (elfRunsTo_of_loadState_reaches_at g hparse hbrk
      (fun inputs h => hvalid inputs h.1)
      (fun inputs s0 h hs0 => hrun inputs s0 h.1 h.2 hs0))
    hpre_shift hpost_eq hmin_eq

/-- Whole-binary `ElfRunsTo ... (fun _ _ => True)` adequacy from budgeted `Reaches ... ⌜False⌝`:
    prove `Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)` under a dynamic
    memory floor `minPhysMem inputs ≤ inputs.init.physMemAvail`, and conclude unconditional-memory
    `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem` for **every** `inputs`
    satisfying `pre`. -/
theorem elfRunsTo_universal_of_budgeted {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝))
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_oomTrue_of_budgeted minPhysMem
    (elfRunsTo_of_loadState_reaches hparse hbrk
      (fun inputs h => hvalid inputs h.1)
      (fun inputs s0 h hs0 => hrun inputs s0 h.1 h.2 hs0))
    hpre_shift hpost_eq hmin_eq

/-! ## 4. Batch Disjoint `memPool` Carving & `ObjLink` Slice Bridges -/

private abbrev arm64WorldOps : ElfInitWorldCore.ElfInitWorldOps SepProp where
  memPool := memPool
  codeAt := codeAt
  memPool_false := memPool_false
  memPool_disjoint := fun m {_ _} h => memPool_disjoint m h
  memPool_carve := fun m {_ _} h => memPool_carve m h
  memPool_range_rx := memPool_range_rx
  memPool_range_ro := memPool_range_ro
  memPool_range_rw := memPool_range_rw

private theorem sepBigCore_eq_sepBig (ps : List SepProp) :
    ElfInitWorldCore.sepBigCore ps = sepBig ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => exact congrArg (sepConj p) ih

/-- Split the full 64-bit `memPool` into addresses `< bound` (static ELF segments) and addresses
    `≥ bound` (e.g. `STACK_BASE_MIN` for the dynamic user stack). -/
theorem memPool_split_at_bound (m : Memory) (bound : Nat) :
    memPool m (fun _ => true) =
      (memPool m (fun a => decide (a.toNat < bound)) ∗
       memPool m (fun a => decide (bound ≤ a.toNat))) :=
  ElfInitWorldCore.memPool_split_at_bound_core arm64WorldOps m bound

/-- Batch-carve pairwise-disjoint intervals checked by `ObjLink.rangesDisjointIn ivs bound = true`
    out of `memPool m (fun a => decide (a.toNat < bound))`. -/
theorem memPool_carve_below {m : Memory} {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (hbound : bound ≤ 2 ^ 64)
    (hdisj : ObjLink.rangesDisjointIn ivs bound = true) :
    memPool m (fun a => decide (a.toNat < bound)) ⊢
      sepBig (ivs.map fun iv => memPool m (addrRangeDom iv.1 iv.2)) := by
  have h := ElfInitWorldCore.memPool_carve_below_core arm64WorldOps (m := m) hbound hdisj
  rw [sepBigCore_eq_sepBig] at h
  exact h

/-- Batch-carve pairwise-disjoint intervals across the full 64-bit address space
    (`ObjLink.rangesDisjointIn ivs (2 ^ 64) = true`) from `memPool m (fun _ => true)`. -/
theorem memPool_carve_ranges {m : Memory} {ivs : List (BitVec 64 × Nat)}
    (hdisj : ObjLink.rangesDisjointIn ivs (2 ^ 64) = true) :
    memPool m (fun _ => true) ⊢
      sepBig (ivs.map fun (base, len) => memPool m (addrRangeDom base len)) := by
  have h := ElfInitWorldCore.memPool_carve_ranges_core arm64WorldOps (m := m) hdisj
  rw [sepBigCore_eq_sepBig] at h
  exact h

/-- Carve a single interval `[base, base + len)` at or above `lo` from the upper `memPool`. -/
theorem memPool_carve_above {m : Memory} {lo : Nat} {base : BitVec 64} {len : Nat}
    (hlo : lo ≤ base.toNat)
    (hhi : base.toNat + len ≤ 2 ^ 64) :
    memPool m (fun a => decide (lo ≤ a.toNat)) ⊢
      memPool m (addrRangeDom base len) :=
  ElfInitWorldCore.memPool_carve_above_core arm64WorldOps (m := m) hlo hhi

/-- Split a contiguous `addrRangeDom addr (n1 + n2)` `memPool` into two adjacent slices. -/
theorem memPool_range_split (m : Memory) (addr : BitVec 64) {n1 n2 : Nat}
    (h : n1 + n2 ≤ 2 ^ 64) :
    memPool m (addrRangeDom addr (n1 + n2)) =
      (memPool m (addrRangeDom addr n1) ∗
       memPool m (addrRangeDom (addr + BitVec.ofNat 64 n1) n2)) :=
  ElfInitWorldCore.memPool_range_split_core arm64WorldOps m addr h

/-- Convert a carved `memPool` slice verified by `phdrMapsFileSlice ... 5 2 = true` (`PF_R | PF_X`,
    not `PF_W`) into `(codeAt vaddr slice ∗ ptsTo vaddr .discarded slice)`. -/
theorem memPool_of_phdrMapsFileSlice_rx {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    memPool s0.mem (addrRangeDom vaddr len) =
      (codeAt vaddr slice ∗ ptsTo vaddr .discarded slice) := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_rx_sound hparse hload hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact memPool_range_rx s0.mem vaddr slice (by omega) fun i hi => hcells i (hlen_eq ▸ hi)

/-- Convert a carved `memPool` slice verified by `phdrMapsFileSlice ... 6 1 = true` (`PF_R | PF_W`,
    not `PF_X`) into exclusive `ptsTo vaddr .full slice`. -/
theorem memPool_of_phdrMapsFileSlice_rw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    memPool s0.mem (addrRangeDom vaddr len) = ptsTo vaddr .full slice := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_rw_sound hparse hload hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact memPool_range_rw s0.mem vaddr slice (by omega) fun i hi => hcells i (hlen_eq ▸ hi)

/-- Convert a carved `memPool` slice verified by `checkPhdrSliceCodeAtom` into persistent
    `(codeAt base slice ∗ ptsTo base .discarded slice)`. -/
theorem memPool_of_checkPhdrSliceCodeAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hcheck : ObjLink.checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.bytes.length) =
      (codeAt (pl.atomAddr atom.id) slice ∗ ptsTo (pl.atomAddr atom.id) .discarded slice) := by
  have hsnd := ObjLink.checkPhdrSliceCodeAtom_sound hparse hload hhdr hslice hcheck
  rcases hsnd with ⟨_, _, _, hlen_eq, hreal, _, _, hcells⟩
  have hb := ObjLink.codeAtomRealizesSlice_bounds hreal
  have hlen_le : slice.length ≤ 2 ^ 64 := by omega
  rw [← hlen_eq]
  exact memPool_range_rx s0.mem (pl.atomAddr atom.id) slice hlen_le fun i hi =>
    hcells i (hlen_eq ▸ hi)

/-- Convert a carved `memPool` slice verified by `phdrMapsFileSlice ... 4 2 = true` (`PF_R`, not
    `PF_W`, covering both `R--` and `R-X` `PT_LOAD` segments such as mapped ELF `AT_PHDR` tables
    and `.rodata`/`.data.rel.ro` slices) into persistent `ptsTo vaddr .discarded slice`. -/
theorem memPool_of_phdrMapsFileSlice_ro {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    memPool s0.mem (addrRangeDom vaddr len) ⊢ ptsTo vaddr .discarded slice := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_ro_sound hparse hload hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact ElfInitWorldCore.memPool_range_ro_or_rx_core arm64WorldOps s0.mem slice vaddr (by omega)
    fun i hi => by
      have hc := hcells i (hlen_eq ▸ hi)
      exact ⟨hc.1, hc.2.2⟩

/-- Convert a carved `memPool` slice verified by `checkPhdrSliceRODataAtom` into persistent
    `ptsTo base .discarded slice`. -/
theorem memPool_of_checkPhdrSliceRODataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjLink.ObjDataAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.size)
    (hcheck : ObjLink.checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) ⊢
      ptsTo (pl.atomAddr atom.id) .discarded slice := by
  obtain ⟨_, hbrk_le, _, hlen_eq, _, _, hcells⟩ :=
    ObjLink.checkPhdrSliceRODataAtom_sound hparse hload hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact ElfInitWorldCore.memPool_range_ro_or_rx_core arm64WorldOps s0.mem slice (pl.atomAddr atom.id)
    (by omega) fun i hi => by
      have hc := hcells i (hlen_eq ▸ hi)
      exact ⟨hc.1, hc.2.2⟩

/-- Convert a carved `memPool` `.bss` atom verified by `checkPhdrBssDataAtom` into zero-initialized
    writable `ptsTo base .full (List.replicate atom.size 0#8)`. -/
theorem memPool_of_checkPhdrBssDataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {atom : ObjLink.ObjDataAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hcheck : ObjLink.checkPhdrBssDataAtom hdrBytes atom pl = true) :
    memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) =
      ptsTo (pl.atomAddr atom.id) .full (List.replicate atom.size 0#8) := by
  obtain ⟨hbrk_le, _, _, hcells⟩ :=
    ObjLink.checkPhdrBssDataAtom_sound hparse hload hhdr hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  have hrep_len : (List.replicate atom.size (0#8)).length = atom.size := List.length_replicate
  conv => lhs; rw [← hrep_len]
  apply memPool_range_rw s0.mem (pl.atomAddr atom.id) (List.replicate atom.size 0#8) (by omega)
  intro i hi
  have hc := hcells i (hrep_len ▸ hi)
  simpa [List.getElem_replicate] using hc

/-! ## 5. `execve(2)` Stack Bounds, `scanAuxvPairs`, & Persistent `ExecveStackLayout` -/

private theorem arm64_taskSize_lt : arm64Assumptions.taskSize < 2 ^ 64 := by decide
private theorem arm64_taskSize_le : arm64Assumptions.taskSize ≤ 2 ^ 64 := by decide
private theorem arm64_two_taskSize_le : 2 * arm64Assumptions.taskSize ≤ 2 ^ 64 := by decide

/-- Exact natural-number address ordering and `BitVec.toNat` identities across the initial stack
    mapping `[stackBase, sp, infoBase, stackTop)` under `inputs.Valid`. -/
theorem execve_nat_bounds {inputs : ProcessInputs} (hv : inputs.Valid) :
    STACK_BASE_MIN ≤ execveStackBaseNat inputs ∧
    execveStackBaseNat inputs + inputs.init.stackSize = inputs.init.stackTop.toNat ∧
    inputs.init.stackTop.toNat ≤ TASK_SIZE ∧
    execveStackBaseNat inputs + 0x5fe000 ≤ execveInitialSpNat inputs ∧
    execveInitialSpNat inputs + execveTableBytesLen inputs = execveInfoBaseNat inputs ∧
    execveInfoBaseNat inputs + execveInfoLen inputs = inputs.init.stackTop.toNat ∧
    (execveInitialSp inputs).toNat = execveInitialSpNat inputs ∧
    (execveStackBase inputs).toNat = execveStackBaseNat inputs ∧
    (execveRandomAddr inputs).toNat = execveInfoBaseNat inputs :=
  execve_nat_bounds_for arm64_platformBytes_le hv

/-- The initial user stack pointer `execveInitialSp inputs` is 16-byte aligned under `inputs.Valid`. -/
theorem execveInitialSp_aligned16 {inputs : ProcessInputs} (hv : inputs.Valid) :
    (execveInitialSp inputs).toNat % 16 = 0 :=
  execveInitialSp_aligned16_for arm64_platformBytes_le hv

/-- Under `.qemu` stack layout, `execveRandomAddr inputs` is 16-byte aligned. -/
theorem execveRandomAddr_aligned16_of_qemu {inputs : ProcessInputs} (hv : inputs.Valid)
    (hqemu : inputs.init.stackLayout = .qemu) :
    (execveRandomAddr inputs).toNat % 16 = 0 :=
  ElfInitCore.execveRandomAddr_aligned16_of_qemu arm64_platformBytes_le hv hqemu

/-- Under `inputs.Valid`, at least `0x5fe000` bytes (`6 MiB - 8 KiB`) of uninitialized RW stack
    headroom lie below `execveInitialSp inputs` (uniform across Linux ASLR and QEMU layouts). -/
theorem execveStackCap_ge_0x5fe000 {inputs : ProcessInputs} (hv : inputs.Valid) :
    0x5fe000 ≤ execveStackCap inputs :=
  execveStackCap_ge_0x5fe000_for arm64_platformBytes_le hv

/-- Generous `64 KiB` stack-headroom lower bound under `inputs.Valid`. -/
theorem execveStackCap_ge_0x10000 {inputs : ProcessInputs} (hv : inputs.Valid) :
    0x10000 ≤ execveStackCap inputs :=
  execveStackCap_ge_0x10000_for arm64_platformBytes_le hv

/-- Under `inputs.Valid`, `argc ≥ 1` and `argc + envc ≤ 786432` (`< 2 ^ 20 < 2 ^ 31`). -/
theorem argv_envp_count_bounds {inputs : ProcessInputs} (hv : inputs.Valid) :
    1 ≤ inputs.argv.length ∧
    inputs.argv.length + inputs.envp.length ≤ 786432 ∧
    inputs.argv.length < 2 ^ 31 ∧
    inputs.argv.length + 1 < 2 ^ 31 ∧
    inputs.envp.length < 2 ^ 31 :=
  argv_envp_count_bounds_for hv

/-- Sign-extended 32-bit left-shift by 3 (`ADD Xd, Xn, Wm, SXTW #3` in `__libc_start_main`) equals
    `BitVec.ofNat 64 (8 * n)` whenever `n < 2 ^ 31`. -/
theorem sxtw_w_lsl3_eq {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * n) :=
  ElfInitWorldCore.sxtw_w_lsl3_eq hn

theorem execveRandomAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid) :
    execveRandomAddr inputs ≠ 0#64 :=
  ElfInitWorldCore.execveRandomAddr_ne_zero_for arm64_platformBytes_le hv

theorem execvePlatformAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid) :
    execvePlatformAddr inputs ≠ 0#64 :=
  ElfInitWorldCore.execvePlatformAddr_ne_zero_for arm64_platformBytes_le arm64_taskSize_lt hv

theorem execveExecfnAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid) :
    execveExecfnAddr inputs ≠ 0#64 :=
  ElfInitWorldCore.execveExecfnAddr_ne_zero_for arm64_platformBytes_le arm64_taskSize_lt hv

theorem execveArgvAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid)
    {i : Nat} (hi : i < inputs.argv.length) :
    (execveArgvAddrs inputs)[i]'(by simp [hi]) ≠ 0#64 :=
  ElfInitWorldCore.execveArgvAddr_ne_zero_for arm64_platformBytes_le arm64_taskSize_lt hv hi

theorem execveEnvpAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid)
    {j : Nat} (hj : j < inputs.envp.length) :
    (execveEnvpAddrs inputs)[j]'(by simp [hj]) ≠ 0#64 :=
  ElfInitWorldCore.execveEnvpAddr_ne_zero_for arm64_platformBytes_le arm64_taskSize_lt hv hj

theorem argv_no_nul {inputs : ProcessInputs} (hv : inputs.Valid)
    {i : Nat} (hi : i < inputs.argv.length) :
    0#8 ∉ inputs.argv[i] :=
  ElfInitWorldCore.argv_no_nul_for hv hi

theorem envp_no_nul {inputs : ProcessInputs} (hv : inputs.Valid)
    {j : Nat} (hj : j < inputs.envp.length) :
    0#8 ∉ inputs.envp[j] :=
  ElfInitWorldCore.envp_no_nul_for hv hj

theorem execfn_no_nul {inputs : ProcessInputs} (hv : inputs.Valid) :
    0#8 ∉ inputs.execfn :=
  ElfInitWorldCore.execfn_no_nul_for hv

theorem execveAuxvEntries_pairwise_tags {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ((execveAuxvEntries inputs phdrAddr phent phnum entryAddr).map Prod.fst).Pairwise (· ≠ ·) :=
  execveAuxvEntries_pairwise_tags_for phdrAddr phent phnum entryAddr hauxv

theorem execveAuxvEntries_tag_ne_zero {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ∀ p ∈ execveAuxvEntries inputs phdrAddr phent phnum entryAddr, p.1 ≠ 0#64 :=
  execveAuxvEntries_tag_ne_zero_for phdrAddr phent phnum entryAddr hauxv

theorem execveAuxvEntries_no_vdso {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ∀ p ∈ execveAuxvEntries inputs phdrAddr phent phnum entryAddr, p.1 ≠ 33#64 :=
  execveAuxvEntries_no_vdso_for phdrAddr phent phnum entryAddr hauxv

/-- Exact auxiliary-vector tag lookups in `execveAuxvEntries` under `AuxvValid inputs.init.auxv`
    (covering musl's `__init_libc` and `static_init_tls` `aux[]` array slots). -/
theorem scanAuxvPairs_execveAuxvEntries {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    let pairs := execveAuxvEntries inputs phdrAddr phent phnum entryAddr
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
    scanAuxvPairs pairs AuxvTag.platform = execvePlatformAddr inputs ∧
    scanAuxvPairs pairs AuxvTag.hwcap    = inputs.init.auxv.hwcap ∧
    scanAuxvPairs pairs AuxvTag.clktck   = 100#64 ∧
    scanAuxvPairs pairs AuxvTag.secure   = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.random   = execveRandomAddr inputs ∧
    scanAuxvPairs pairs AuxvTag.hwcap2   = inputs.init.auxv.hwcap2 ∧
    scanAuxvPairs pairs AuxvTag.execfn   = execveExecfnAddr inputs ∧
    scanAuxvPairs pairs 33#64            = 0#64 ∧
    inputs.init.auxv.uid = inputs.init.auxv.euid ∧
    inputs.init.auxv.gid = inputs.init.auxv.egid ∧
    inputs.init.auxv.hwcap &&& 0x3#64 = 0x3#64 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ :=
    scanAuxvPairs_execveAuxvEntries_for (cfg := arm64ElfCfg) phdrAddr phent phnum entryAddr hauxv
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, hauxv.hwcap_fp_asimd⟩

/-- Binary-independent persistent separation-logic layout of the initial Linux AArch64 `execve(2)`
    user stack frame `[sp, stackTop)` populated by `ElfImage.loadState`. -/
def ExecveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : SepProp :=
  ⌜inputs.Valid ∧ sp = execveInitialSp inputs⌝ ∗
    ptsTo sp .discarded (execveFrameBytes inputs phdrAddr phent phnum entryAddr)

private theorem execveStackLayout_eq_core (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr =
      ElfInitWorldCore.ExecveStackLayoutCore arm64ElfCfg arm64Assumptions sp inputs
        phdrAddr phent phnum entryAddr := rfl

instance sepPersistent_execveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    SepPersistent (ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr) :=
  sepPersistent_sepConj _ _

/-- `SepNoStop` instance for `ExecveStackLayout`. -/
instance sepNoStop_execveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    SepNoStop (ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr) := by
  unfold ExecveStackLayout
  infer_instance

namespace ExecveStackLayout

/-- Extract `inputs.Valid`, `sp = execveInitialSp inputs`, and `sp.toNat % 16 = 0`. -/
theorem valid_and_sp {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = execveInitialSp inputs ∧ sp.toNat % 16 = 0⌝ :=
  ElfInitWorldCore.ExecveStackLayoutCore.valid_and_sp arm64_platformBytes_le

/-- Extract the `[sp, infoBase)` descriptor-table `.discarded` byte slice. -/
theorem table_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo sp .discarded
        ((execveTableWords inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8)) :=
  ElfInitWorldCore.ExecveStackLayoutCore.table_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- Extract the `[infoBase, stackTop)` upper info-block `.discarded` byte slice at `execveRandomAddr inputs`. -/
theorem info_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveRandomAddr inputs) .discarded (execveInfoBytes inputs) :=
  ElfInitWorldCore.ExecveStackLayoutCore.info_ptsTo arm64_platformBytes_le arm64_taskSize_lt

/-- `[sp]` holds the 64-bit `argc = BitVec.ofNat 64 inputs.argv.length` word. -/
theorem argc_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 sp .discarded (BitVec.ofNat 64 inputs.argv.length) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argc_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `[sp]` holds the low 32-bit `argc = BitVec.ofNat 32 inputs.argv.length` word (for `LDR W0, [SP]`). -/
theorem argc_ptsToU32 {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU32 sp .discarded (BitVec.ofNat 32 inputs.argv.length) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argc_ptsToU32 arm64_platformBytes_le arm64_taskSize_le

/-- `argv[i]` pointer slot at `execveArgvPtr sp + 8 * i`. -/
theorem argv_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.argv.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * i)) .discarded
        ((execveArgvAddrs inputs)[i]'(by simp [hi])) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv_ptr_ptsTo arm64_platformBytes_le arm64_taskSize_le hi

/-- `argv[0]` pointer slot at `sp + 8` equals `execveArgvStrBase inputs`. -/
theorem argv0_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp) .discarded (execveArgvStrBase inputs) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv0_ptr_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `0#64` `NULL` terminator immediately following `argv[0..argc-1]`. -/
theorem argv_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * inputs.argv.length)) .discarded 0#64 :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv_null_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `envp[j]` pointer slot at `execveEnvpPtr sp inputs + 8 * j`. -/
theorem envp_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.envp.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j)) .discarded
        ((execveEnvpAddrs inputs)[j]'(by simp [hj])) :=
  ElfInitWorldCore.ExecveStackLayoutCore.envp_ptr_ptsTo arm64_platformBytes_le arm64_taskSize_le hj

/-- `0#64` `NULL` terminator immediately following `envp[0..envc-1]`. -/
theorem envp_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length))
        .discarded 0#64 :=
  ElfInitWorldCore.ExecveStackLayoutCore.envp_null_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `k`-th non-null auxiliary-vector `(tag, val)` entry at `execveAuxvPtr sp inputs + 16 * k`. -/
theorem auxv_entry_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {k : Nat} (hk : k < (execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length) :
    let e := (execveAuxvEntries inputs phdrAddr phent phnum entryAddr)[k]'hk
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded e.1 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded e.2 :=
  ElfInitWorldCore.ExecveStackLayoutCore.auxv_entry_ptsTo arm64_platformBytes_le arm64_taskSize_le hk

/-- Terminal `(AT_NULL, 0) = (0#64, 0#64)` auxiliary-vector pair immediately following
    `execveAuxvEntries`. -/
theorem auxv_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    let n := (execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n)) .discarded 0#64 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n + 8)) .discarded 0#64 :=
  ElfInitWorldCore.ExecveStackLayoutCore.auxv_null_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `AT_RANDOM` points to the 16 `.discarded` random seed bytes `inputs.init.auxv.randomBytes`. -/
theorem random_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
  ElfInitWorldCore.ExecveStackLayoutCore.random_ptsTo arm64_platformBytes_le arm64_taskSize_lt

/-- `AT_PLATFORM` points to the `.discarded` `"aarch64\0"` byte string `platformCStringBytes`. -/
theorem platform_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execvePlatformAddr inputs) .discarded platformCStringBytes :=
  ElfInitWorldCore.ExecveStackLayoutCore.platform_ptsTo arm64_platformBytes_le arm64_taskSize_lt

/-- Each `argv[i]` pointer points to the NUL-terminated `.discarded` byte string `inputs.argv[i] ++ [0#8]`. -/
theorem argv_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.argv.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo ((execveArgvAddrs inputs)[i]'(by simp [hi])) .discarded (inputs.argv[i] ++ [0#8]) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv_cstr_ptsTo arm64_platformBytes_le arm64_taskSize_lt hi

/-- `argv[0]` points to a non-null NUL-terminated `.discarded` byte string `s0 ++ [0#8]` at
    `execveArgvStrBase inputs`. -/
theorem argv0_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ s0, ⌜inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ execveArgvStrBase inputs ≠ 0#64⌝ ∗
        ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv0_cstr_ptsTo arm64_platformBytes_le arm64_taskSize_lt

/-- Each `envp[j]` pointer points to the NUL-terminated `.discarded` byte string `inputs.envp[j] ++ [0#8]`. -/
theorem envp_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.envp.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo ((execveEnvpAddrs inputs)[j]'(by simp [hj])) .discarded (inputs.envp[j] ++ [0#8]) :=
  ElfInitWorldCore.ExecveStackLayoutCore.envp_cstr_ptsTo arm64_platformBytes_le arm64_taskSize_lt hj

/-- `AT_EXECFN` points to the NUL-terminated `.discarded` byte string `inputs.execfn ++ [0#8]`. -/
theorem execfn_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveExecfnAddr inputs) .discarded (inputs.execfn ++ [0#8]) :=
  ElfInitWorldCore.ExecveStackLayoutCore.execfn_ptsTo arm64_platformBytes_le arm64_taskSize_lt

end ExecveStackLayout

/-! ## 6. Initial State Extraction (`loadState_stack_extract` & `loadState_world_init`) -/

private theorem loadState_unpack {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    let stackRegion : Snapshot.Region :=
      { start := execveInitialSp inputs
        perm  := Perm.rw
        bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }
    img.WellFormed = true ∧
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.sp = execveInitialSp inputs ∧
    MachineRegs.ofState s0 = initMachineRegs s0.sp ∧
    s0.pstate = PState.zero ∧
    s0.tpidrEl0 = 0#64 ∧
    s0.brkStart = img.brkStart ∧
    s0.brk = img.brkStart ∧
    s0.physMemAvail = inputs.init.physMemAvail ∧
    s0.fs = initFsState inputs ∧
    s0.sigAltStack = {} ∧
    s0.trace = [] ∧
    s0.mem = (⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize := by
  have hb := execve_nat_bounds hvalid
  have hbld_ok := buildInitialStack_eq_ok (img := img) hvalid (by omega)
  have hrlim := rlimits_eq_default_of_valid hvalid
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨hnwf, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := except_bind_ok hload
  rw [hbld_ok] at hbld
  injection hbld with hpair
  injection hpair with hsp hreg
  subst hsp hreg
  simp only [hrlim, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hok
  injection hok with hs0
  subst hs0
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hnwf
  exact ⟨hnwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete initial register, status, heap, physical-memory, file-system, and stack-headroom
    projections from `img.loadState inputs = .ok s0` under `inputs.Valid` and
    `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem loadState_state_props {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    img.WellFormed = true ∧
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.sp = execveInitialSp inputs ∧
    s0.sp.toNat % 16 = 0 ∧
    0x10000 ≤ s0.sp.toNat - execveStackBaseNat inputs ∧
    0x5fe000 ≤ s0.sp.toNat - execveStackBaseNat inputs ∧
    MachineRegs.ofState s0 = initMachineRegs s0.sp ∧
    s0.pstate = PState.zero ∧
    s0.tpidrEl0 = 0#64 ∧
    s0.brkStart = img.brkStart ∧
    s0.brk = img.brkStart ∧
    s0.physMemAvail = inputs.init.physMemAvail ∧
    s0.fs = initFsState inputs ∧
    s0.trace = [] := by
  obtain ⟨hwf, hst, hpc, hsp, hregs, hpst, htp, hbrks, hbrke, hpm, hfs, _, htr, _⟩ :=
    loadState_unpack hvalid hbrk hload
  have hal : s0.sp.toNat % 16 = 0 := hsp ▸ execveInitialSp_aligned16 hvalid
  have hc5 : 0x5fe000 ≤ s0.sp.toNat - execveStackBaseNat inputs := by
    rw [hsp]; exact execveStackCap_ge_0x5fe000 hvalid
  exact ⟨hwf, hst, hpc, hsp, hal, by omega, hc5, hregs, hpst, htp, hbrks, hbrke, hpm, hfs, htr⟩

/-- Extract uninitialized downward-growing `StackBelow` headroom and persistent `ExecveStackLayout`
    from the upper initial memory pool `memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))`. -/
theorem loadState_stack_extract {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
      |==> (StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hsp, _, _, _, _, _, _, _, _, _, hmem⟩ := loadState_unpack hvalid hbrk hload
  exact ElfInitWorldCore.loadState_stack_extract_core arm64WorldOps
    arm64_platformBytes_le arm64_taskSize_lt hvalid hwf hbrk hsp hmem

/-- Initial VA-slot budget (`≥ g.initSupply`) and post-`execve` `sigAltStack = {}` projection
    from `img.loadState inputs = .ok s0` under `inputs.Valid` and `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem loadState_vaSlots_and_sigAltStack_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    g.initSupply ≤ countFreeVaSlotsAt g s0.mem ∧ s0.sigAltStack = {} := by
  obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, hsas, _, hmem⟩ := loadState_unpack hvalid hbrk hload
  refine ⟨?_, hsas⟩
  have hceil : inputs.init.stackSize ≤ STACK_SIZE_MAX := hvalid.2.1.2.1.size_ceil
  have hwLen : inputs.init.stackSize ≤ 2 * g.slotBytes := by
    have hmax : STACK_SIZE_MAX = 128 * 1024 * 1024 := rfl
    cases g <;> (dsimp [VaGranularity.slotBytes]; omega)
  exact countFreeVaSlotsAt_ge_initSupply_of_window2 g (wLo := execveStackBaseNat inputs)
    (wLen := inputs.init.stackSize) hwLen
    (ElfInitWorldCore.loadState_mem_unmapped_outside_stack_for
      arm64_platformBytes_le arm64_two_taskSize_le hvalid hwf hbrk hmem)

/-- Initial 64 GiB VA-slot budget (`≥ 3998`) and post-`execve` `sigAltStack = {}` projection
    from `img.loadState inputs = .ok s0` under `inputs.Valid` and `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem loadState_vaSlots_and_sigAltStack {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    3998 ≤ countFreeVaSlots s0.mem ∧ s0.sigAltStack = {} := by
  simpa only [countFreeVaSlotsAt_gib64,
    show VaGranularity.gib64.initSupply = 3998 from rfl] using
    loadState_vaSlots_and_sigAltStack_at .gib64 hvalid hbrk hload

/-- Post-`execve` kernel signal-disposition table projection (`s0.sigActions = fun _ => {}`)
    from `img.loadState inputs = .ok s0`. -/
theorem loadState_sigActions {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) :
    s0.sigActions = (fun _ => {}) := by
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok hload
  obtain ⟨_, hok⟩ := except_ite_err_ok hok
  obtain ⟨_, hok⟩ := except_ite_err_ok hok
  injection hok with hs0
  subst hs0
  rfl

/-- `ElfImage.loadState` initializes `sigMask = 0#64` and `sigPending = 0#64`. -/
theorem loadState_sigMask_and_sigPending {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) :
    s0.sigMask = 0#64 ∧ s0.sigPending = 0#64 := by
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok hload
  obtain ⟨_, hok⟩ := except_ite_err_ok hok
  obtain ⟨_, hok⟩ := except_ite_err_ok hok
  injection hok with hs0
  subst hs0
  exact ⟨rfl, rfl⟩

/-- One-shot initial separation-logic world extraction at VA slot granularity `g` from
    `fullStateWorldAt g s0`, retaining `sigActionsOwn (fun _ => {})`, `sigMaskOwn 0#64`,
    and `sigPendingOwn 0#64`. -/
theorem loadState_world_init_with_sigs_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt g s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hsp_eq, hregs, _, htp, hbrks, hbrke, hpm, hfs, _, htr, hmem⟩ :=
    loadState_unpack hvalid hbrk hload
  obtain ⟨hvas, hsas⟩ := loadState_vaSlots_and_sigAltStack_at g hvalid hbrk hload
  have hsa := loadState_sigActions hload
  obtain ⟨hsm, hsp⟩ := loadState_sigMask_and_sigPending hload
  have hstdin : s0.fs.stdin = inputs.stdin := by rw [hfs]; rfl
  have hfdc : countFreeDynamicFds s0.fs = FsState.maxOpenFds - 3 := by
    rw [hfs]; exact countFreeDynamicFds_initFsState inputs
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.trace = [] := by rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.trace = [] := by rw [htr]; rfl
  have hent : s0.fs.entries = (initFsState inputs).entries := by rw [hfs]
  have hva_split : vaSlotsAt g (countFreeVaSlotsAt g s0.mem) =
      (vaSlotsAt g g.initSupply ∗ vaSlotsAt g (countFreeVaSlotsAt g s0.mem - g.initSupply)) := by
    conv => lhs; rw [show countFreeVaSlotsAt g s0.mem =
      g.initSupply + (countFreeVaSlotsAt g s0.mem - g.initSupply) by omega]
    exact vaSlotsAt_add g g.initSupply (countFreeVaSlotsAt g s0.mem - g.initSupply)
  let Wpre : SepProp :=
    stdinStream inputs.stdin ∗
    fdOwn 1#64 .full stdioOutFdEntry ∗
    fdOwn 2#64 .full stdioOutFdEntry ∗
    regsOwn (initMachineRegs s0.sp) ∗
    tpidrOwn .full 0#64 ∗
    brkOwn img.brkStart img.brkStart ∗
    physMem inputs.init.physMemAvail ∗
    fdCredit (FsState.maxOpenFds - 3) ∗
    vaSlotsAt g g.initSupply ∗
    sigActionsOwn (fun _ => {}) ∗
    sigAltStackOwn {} ∗
    sigMaskOwn 0#64 ∗
    sigPendingOwn 0#64 ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    fsEntries .full (initFsState inputs).entries ∗
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN))
  have hworld : fullStateWorldAt g s0 =
      (vaSlotsAt g (countFreeVaSlotsAt g s0.mem - g.initSupply) ∗
       (Wpre ∗ memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) := by
    rw [fullStateWorldAt_eq, stateBaseWorldAt_eq, hstdin, hregs, htp, hbrks, hbrke, hpm, hfdc,
      hva_split, hsa, hsas, hsm, hsp, hout, herr, hent,
      memPool_split_at_bound s0.mem STACK_BASE_MIN]
    dsimp only [Wpre]
    ac_rfl
  refine Entails.trans
    (ElfInitWorldCore.loadState_world_init_core arm64WorldOps
      arm64_platformBytes_le arm64_taskSize_lt hvalid hwf hbrk hsp_eq hmem hworld)
    (bupd_mono ?_)
  refine Entails.of_eq ?_
  change (Wpre ∗ (StackBelow _ _ ∗ ExecveStackLayout _ _ _ _ _ _)) = _
  dsimp only [Wpre]
  ac_rfl

/-- One-shot initial separation-logic world extraction from `fullStateWorld s0` under `inputs.Valid`,
    `img.brkStart.toNat ≤ STACK_BASE_MIN`, and `img.loadState inputs = .ok s0`, retaining initial
    `sigActionsOwn (fun _ => {})`, `sigMaskOwn 0#64`, and `sigPendingOwn 0#64` alongside
    `sigAltStackOwn {}` and splitting static lower memory (`< STACK_BASE_MIN`) cleanly from
    `StackBelow` + persistent `ExecveStackLayout`. -/
theorem loadState_world_init_with_sigs {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorld s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  simpa only [fullStateWorldAt_gib64, vaSlotsAt_gib64,
    show VaGranularity.gib64.initSupply = 3998 from rfl] using
    loadState_world_init_with_sigs_at .gib64 hvalid hbrk hload

/-- One-shot initial separation-logic world extraction at VA slot granularity `g` from
    `fullStateWorldAt g s0`. -/
theorem loadState_world_init_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt g s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigAltStackOwn {} ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  refine Entails.trans (loadState_world_init_with_sigs_at g hvalid hbrk hload) (bupd_mono ?_)
  refine Entails.trans (Entails.of_eq ?_)
    (sepConj_elim_right (sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) _)
  ac_rfl

/-- Whole-binary `ElfCorrect` bridge at VA slot granularity `g`. -/
theorem elfCorrect_of_loadState_reaches_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {minPhysMem : ProcessInputs → Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs → inputs.Valid)
    (hreaches : ∀ inputs s0,
      inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs →
      img.loadState inputs = .ok s0 →
      Reaches (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ post inputs out)
        img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfCorrect elfBytes pre post Program.pureMem minPhysMem :=
  elfRunsTo_of_loadState_reaches_at g hparse hbrk hvalid hreaches

/-- One-shot initial separation-logic world extraction from `fullStateWorld s0` under `inputs.Valid`,
    `img.brkStart.toNat ≤ STACK_BASE_MIN`, and `img.loadState inputs = .ok s0`, splitting static
    lower memory (`< STACK_BASE_MIN`) cleanly from `StackBelow` + persistent `ExecveStackLayout`. -/
theorem loadState_world_init {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorld s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigAltStackOwn {} ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  refine Entails.trans (loadState_world_init_with_sigs hvalid hbrk hload) (bupd_mono ?_)
  refine Entails.trans (Entails.of_eq ?_)
    (sepConj_elim_right (sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) _)
  ac_rfl

/-- Whole-binary `ElfCorrect` bridge via `Reaches` and `loadState_ok_of_valid`. -/
theorem elfCorrect_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {minPhysMem : ProcessInputs → Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs → inputs.Valid)
    (hreaches : ∀ inputs s0,
      inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs →
      img.loadState inputs = .ok s0 →
      Reaches (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ post inputs out)
        img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfCorrect elfBytes pre post Program.pureMem minPhysMem :=
  elfRunsTo_of_loadState_reaches hparse hbrk hvalid hreaches

/-- Whole-binary `ElfSafe` bridge via `Reaches` and `loadState_ok_of_valid`. -/
theorem elfSafe_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {minPhysMem : ProcessInputs → Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs → inputs.Valid)
    (hreaches : ∀ inputs s0,
      inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs →
      img.loadState inputs = .ok s0 →
      Reaches (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ True)
        img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfSafe elfBytes pre Program.pureMem minPhysMem :=
  elfCorrect_of_loadState_reaches hparse hbrk hvalid hreaches

end AtomSep.Process
end
