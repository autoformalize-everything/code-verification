/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoBase
import ProofLib.ABI.FrameAuto

/-!
# Shared Models, Specifications, and Helpers for `libsignal_cli_io` (`LibsignalBinary.Proofs.Cli.IoDefs`)

Defines the pure capacity constants, geometric-growth budget accounting (`remGrowSteps`),
`RustVecU8Buf` buffer predicate, `AbiSpec` contracts (`writeFileOkSpec`, `writeFileTooLongSpec`,
`writeFileNulSpec`, `readStdinSpec`, `readFileMissingSpec`, `readFileExistingSpec`), and shared
framing/arithmetic lemmas for `libsignal_cli_io` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac Entails AbiSpec MachineRegs CalleeSavedPreserved
  regsOwn ptsTo ptsToU64 ptsToUninit emp fdCredit fsEntries stdinStream
  ValidRelFilePath cStringOfBytes updateFsEntries spliceFileWrite Reaches)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (ErrnoOwn)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)

/-! ## 1. Pure Capacity & Geometric-Growth Budget Helpers -/

/-- `STDIN_CAP = 2 ^ 20 = 1,048,576` B (`cli/io/src/lib.rs`). -/
@[expose] def STDIN_CAP : Nat := 1048576

/-- `FILE_CAP = 2 ^ 21 = 2,097,152` B (`cli/io/src/lib.rs`). -/
@[expose] def FILE_CAP : Nat := 2097152

/-- Per-growth physical-memory ceiling (`2.2 MB`) for any `req ≤ FILE_CAP` (`2 ^ 21`). -/
@[expose] def IO_STEP_PHYS : Nat := 2200000

/-- Per-growth `vaSlots` ceiling (`36`) for any `req ≤ FILE_CAP`. -/
@[expose] def IO_STEP_SLOTS : Nat := 36

/-- Generous per-call physical-memory budget (`11.75 MB`, `10` geometric growths) for `read_stdin`
and `read_file`. -/
@[expose] def IO_CALL_PHYS : Nat := 11750000

/-- Generous per-call `vaSlots` budget (`360`, `10` geometric growths) for `read_stdin` and
`read_file`. -/
@[expose] def IO_CALL_SLOTS : Nat := 360

/-- Remaining geometric `finish_grow` physical-memory budget (`≤ 11.58 MB ≤ IO_CALL_PHYS`) from
`cap` up to `maxCap ≤ FILE_CAP`. -/
@[expose] def remGrowPhys (maxCap cap : Nat) : Nat :=
  (if cap < maxCap then 2120000 else 0) + (if cap < 1048576 then 2120000 else 0) +
  (if cap < 524288 then 1070000 else 0) + (if cap < 262144 then 550000 else 0) +
  (if cap < 131072 then 290000 else 0) + (if cap < 65536 then 1085000 else 0) +
  (if cap < 32768 then 1085000 else 0) + (if cap < 16384 then 1085000 else 0) +
  (if cap < 8192 then 1085000 else 0) + (if cap < 4096 then 1085000 else 0)

/-- Remaining geometric `finish_grow` steps (`≤ 10`) from `cap` up to `maxCap ≤ FILE_CAP`. -/
@[expose] def remGrowSteps (maxCap cap : Nat) : Nat :=
  (if cap < maxCap then 1 else 0) + (if cap < 1048576 then 1 else 0) +
  (if cap < 524288 then 1 else 0) + (if cap < 262144 then 1 else 0) +
  (if cap < 131072 then 1 else 0) + (if cap < 65536 then 1 else 0) +
  (if cap < 32768 then 1 else 0) + (if cap < 16384 then 1 else 0) +
  (if cap < 8192 then 1 else 0) + (if cap < 4096 then 1 else 0)

private theorem w_le (a t w : Nat) : (if a < t then w else 0) ≤ w := by split <;> omega
private theorem w_anti {a b : Nat} (hle : a ≤ b) (t w : Nat) :
    (if b < t then w else 0) ≤ (if a < t then w else 0) := by split <;> split <;> omega
private theorem w_strict {a b t : Nat} (ha : a < t) (hb : t ≤ b) (w : Nat) :
    (if b < t then w else 0) + w ≤ (if a < t then w else 0) := by split <;> omega

theorem remGrowSteps_le_ten (maxCap cap : Nat) : remGrowSteps maxCap cap ≤ 10 := by
  unfold remGrowSteps
  have i0 := w_le cap maxCap 1; have i1 := w_le cap 1048576 1
  have i2 := w_le cap 524288 1; have i3 := w_le cap 262144 1
  have i4 := w_le cap 131072 1; have i5 := w_le cap 65536 1
  have i6 := w_le cap 32768 1; have i7 := w_le cap 16384 1
  have i8 := w_le cap 8192 1; have i9 := w_le cap 4096 1
  omega

theorem remGrowSteps_step {maxCap cap newCap : Nat}
    (hmax : maxCap ≤ FILE_CAP) (hlt : cap < newCap) (hle : newCap ≤ maxCap)
    (h4096 : 4096 ≤ newCap) (hdbl : 2 * cap ≤ newCap ∨ newCap = maxCap) :
    remGrowSteps maxCap newCap + 1 ≤ remGrowSteps maxCap cap := by
  have hfc : FILE_CAP = 2097152 := rfl
  have hle' : cap ≤ newCap := Nat.le_of_lt hlt
  have m0 := w_anti hle' maxCap 1; have m1 := w_anti hle' 1048576 1
  have m2 := w_anti hle' 524288 1; have m3 := w_anti hle' 262144 1
  have m4 := w_anti hle' 131072 1; have m5 := w_anti hle' 65536 1
  have m6 := w_anti hle' 32768 1; have m7 := w_anti hle' 16384 1
  have m8 := w_anti hle' 8192 1; have m9 := w_anti hle' 4096 1
  unfold remGrowSteps
  have hcross :
      (cap < maxCap ∧ maxCap ≤ newCap) ∨ (cap < 1048576 ∧ 1048576 ≤ newCap) ∨
      (cap < 524288 ∧ 524288 ≤ newCap) ∨ (cap < 262144 ∧ 262144 ≤ newCap) ∨
      (cap < 131072 ∧ 131072 ≤ newCap) ∨ (cap < 65536 ∧ 65536 ≤ newCap) ∨
      (cap < 32768 ∧ 32768 ≤ newCap) ∨ (cap < 16384 ∧ 16384 ≤ newCap) ∨
      (cap < 8192 ∧ 8192 ≤ newCap) ∨ (cap < 4096 ∧ 4096 ≤ newCap) := by omega
  rcases hcross with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ |
                     ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    (have s := w_strict a b 1; omega)

theorem file_cap_le_max_malloc_req :
    FILE_CAP ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
  dsimp [FILE_CAP, VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega

theorem mallocPhysCost_le_io_step {req : Nat} (hle : req ≤ FILE_CAP) :
    VerifiedLibraries.Mallocng.Pure.mallocPhysCost req ≤ IO_STEP_PHYS := by
  have hfc : FILE_CAP = 2097152 := rfl; have hsp : IO_STEP_PHYS = 2200000 := rfl
  unfold VerifiedLibraries.Mallocng.Pure.mallocPhysCost
  by_cases hlt : req < VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  · simp only [hlt, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]; omega

theorem reallocPhysCost_le_io_step {req : Nat} (hle : req ≤ FILE_CAP) :
    VerifiedLibraries.Mallocng.Pure.reallocPhysCost req ≤ IO_STEP_PHYS :=
  mallocPhysCost_le_io_step hle

theorem mallocSlotsCost_le_io_step (req : Nat) :
    VerifiedLibraries.Mallocng.Pure.mallocSlotsCost req ≤ IO_STEP_SLOTS := by
  unfold VerifiedLibraries.Mallocng.Pure.mallocSlotsCost IO_STEP_SLOTS; split <;> omega

theorem reallocSlotsCost_le_io_step (req : Nat) :
    VerifiedLibraries.Mallocng.Pure.reallocSlotsCost req ≤ IO_STEP_SLOTS := by
  unfold VerifiedLibraries.Mallocng.Pure.reallocSlotsCost
    VerifiedLibraries.Mallocng.Pure.mallocSlotsCost IO_STEP_SLOTS; split <;> omega

theorem remGrowPhys_le_call (maxCap cap : Nat) : remGrowPhys maxCap cap ≤ IO_CALL_PHYS := by
  unfold remGrowPhys IO_CALL_PHYS
  have i0 := w_le cap maxCap 2120000; have i1 := w_le cap 1048576 2120000
  have i2 := w_le cap 524288 1070000; have i3 := w_le cap 262144 550000
  have i4 := w_le cap 131072 290000; have i5 := w_le cap 65536 1085000
  have i6 := w_le cap 32768 1085000; have i7 := w_le cap 16384 1085000
  have i8 := w_le cap 8192 1085000; have i9 := w_le cap 4096 1085000
  omega

private theorem mpc_cases (req : Nat) :
    (req < 131052 ∧ VerifiedLibraries.Mallocng.Pure.mallocPhysCost req ≤ 1081344) ∨
    (131052 ≤ req ∧ VerifiedLibraries.Mallocng.Pure.mallocPhysCost req ≤ req + 20499) := by
  unfold VerifiedLibraries.Mallocng.Pure.mallocPhysCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
  by_cases h : req < 131052
  · simp only [h, ↓reduceIte]; exact Or.inl ⟨trivial, Nat.min_le_left _ _⟩
  · simp only [h, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]; omega

theorem remGrowPhys_step {maxCap cap newCap : Nat}
    (hmax : maxCap ≤ FILE_CAP) (hlt : cap < newCap) (hle : newCap ≤ maxCap)
    (h4096 : 4096 ≤ newCap) (hdbl : 2 * cap ≤ newCap ∨ newCap = maxCap) :
    remGrowPhys maxCap newCap + VerifiedLibraries.Mallocng.Pure.mallocPhysCost newCap ≤
      remGrowPhys maxCap cap := by
  have hfc : FILE_CAP = 2097152 := rfl
  have hle' : cap ≤ newCap := Nat.le_of_lt hlt
  have hm := mpc_cases newCap
  have m0 := w_anti hle' maxCap 2120000; have m1 := w_anti hle' 1048576 2120000
  have m2 := w_anti hle' 524288 1070000; have m3 := w_anti hle' 262144 550000
  have m4 := w_anti hle' 131072 290000; have m5 := w_anti hle' 65536 1085000
  have m6 := w_anti hle' 32768 1085000; have m7 := w_anti hle' 16384 1085000
  have m8 := w_anti hle' 8192 1085000; have m9 := w_anti hle' 4096 1085000
  unfold remGrowPhys
  have hcases :
      (cap < maxCap ∧ maxCap ≤ newCap) ∨
      (cap < 1048576 ∧ 1048576 ≤ newCap) ∨
      (cap < 524288 ∧ 524288 ≤ newCap ∧ newCap < 1048576) ∨
      (cap < 262144 ∧ 262144 ≤ newCap ∧ newCap < 524288) ∨
      (cap < 131072 ∧ 131072 ≤ newCap ∧ newCap < 262144) ∨
      (cap < 65536 ∧ 65536 ≤ newCap ∧ newCap < 131072) ∨
      (cap < 32768 ∧ 32768 ≤ newCap ∧ newCap < 65536) ∨
      (cap < 16384 ∧ 16384 ≤ newCap ∧ newCap < 32768) ∨
      (cap < 8192 ∧ 8192 ≤ newCap ∧ newCap < 16384) ∨
      (cap < 4096 ∧ 4096 ≤ newCap ∧ newCap < 8192) := by omega
  rcases hcases with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ |
                     ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩
  · have s := w_strict a b 2120000; omega
  · have s := w_strict a b 2120000; omega
  · have s := w_strict a b 1070000; omega
  · have s := w_strict a b 550000; omega
  · have s := w_strict a b 290000; omega
  all_goals (have s := w_strict a b 1085000; omega)

theorem remGrowPhys_init (maxCap : Nat) {physAvail : Nat} (h : IO_CALL_PHYS ≤ physAvail) :
    physAvail - IO_CALL_PHYS + remGrowPhys maxCap 0 ≤ physAvail := by
  have hc := remGrowPhys_le_call maxCap 0
  omega

theorem remGrowSteps_init_slots (maxCap : Nat) {slotsAvail : Nat} (h : IO_CALL_SLOTS ≤ slotsAvail) :
    slotsAvail - IO_CALL_SLOTS + remGrowSteps maxCap 0 * IO_STEP_SLOTS ≤ slotsAvail := by
  have h10 := remGrowSteps_le_ten maxCap 0
  unfold IO_CALL_SLOTS IO_STEP_SLOTS at *
  omega

/-- Backing buffer ownership for a Rust `Vec<u8>` triple `(cap, ptr, bs.length)`:
- when `cap = 0`, `bs = []` and `ptr ≠ 0#64` (`NonNull::dangling()`, zero heap block);
- when `0 < cap`, `ptr` points to `[bs | uninit (cap - bs.length)]` backed by `block ptr cap`. -/
@[expose] def RustVecU8Buf (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then
    ⌜bs = [] ∧ ptr ≠ 0#64⌝
  else
    ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
    block ptr cap

theorem rustVecU8Buf_dealloc (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} (hcap : cap ≠ 0) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      |==> (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap) := by
  unfold RustVecU8Buf
  simp only [hcap, ↓reduceIte]
  apply AtomSep.pure_sepConj_elim_left
  rintro ⟨hle, _, hnz, _, _, _⟩
  have hsplit : ptsToUninit ptr cap =
      (ptsToUninit ptr bs.length ∗
       ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) := by
    conv => lhs; rw [show cap = bs.length + (cap - bs.length) from by omega]
    exact AtomSep.ptsToUninit_add (by omega)
  rw [hsplit]
  refine Entails.trans ?_
    (AtomSep.bupd_mono (AtomSep.pure_sepConj_intro_left hnz Entails.rfl))
  sep_frame

theorem spliceFileWrite_nil_zero (bs : List (BitVec 8)) :
    spliceFileWrite [] 0 bs = bs := by
  cases bs with
  | nil => rfl
  | cons b r =>
    unfold spliceFileWrite writeFileBytes
    simp

theorem spliceFileWrite_take_step (bytes : List (BitVec 8)) {written want : Nat}
    (hw_le : written ≤ bytes.length) :
    spliceFileWrite (bytes.take written) written ((bytes.drop written).take want) =
      bytes.take (written + want) := by
  have htl : (bytes.take written).length = written := List.length_take_of_le hw_le
  have h1 := AtomSep.spliceFileWrite_append [] 0 (bytes.take written) ((bytes.drop written).take want)
  rw [spliceFileWrite_nil_zero, Nat.zero_add, htl, spliceFileWrite_nil_zero] at h1
  rw [h1]
  exact (List.take_add (l := bytes) (i := written) (j := want)).symm

/-! ## 2. `AbiSpec` Contracts & `FrameX16` / `FrameX30` -/

/-- Valid-path contract for `libsignal_cli_io::write_file(pathPtr, pathLen, bytesPtr, bytesLen)`. -/
@[expose] def writeFileOkSpec (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes bytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 4304
  pre := fun rb =>
    ⌜rb.x0 = pathPtr ∧
      rb.x1 = BitVec.ofNat 64 pathBytes.length ∧
      rb.x2 = bytesPtr ∧
      rb.x3 = BitVec.ofNat 64 bytes.length ∧
      pathBytes.length < 4096 ∧
      0#8 ∉ pathBytes ∧
      pathPtr.toNat + pathBytes.length ≤ 2 ^ 64 ∧
      bytesPtr.toNat + bytes.length ≤ 2 ^ 64 ∧
      bytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) ≠ some .dir ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    openatCap ∗
    fsEntries .full entries ∗
    ptsTo pathPtr dqPath pathBytes ∗
    ptsTo bytesPtr dqBytes bytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    openatCap ∗
    fsEntries .full
      (updateFsEntries entries (normalizePath (cStringOfBytes pathBytes)) (some (.file bytes))) ∗
    ptsTo pathPtr dqPath pathBytes ∗
    ptsTo bytesPtr dqBytes bytes

#derive_abi_frames writeFileOkSpec

/-- Overlong-path (`4096 ≤ rb.x1.toNat`) error contract for `libsignal_cli_io::write_file`. -/
@[expose] def writeFileTooLongSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜4096 ≤ rb.x1.toNat⌝
  post := fun _ rb' => ⌜rb'.x0 = 1#64⌝

#derive_abi_frames writeFileTooLongSpec

/-- Interior-NUL (`0#8 ∈ pathBytes`, `pathBytes.length < 4096`) error contract for
`libsignal_cli_io::write_file`. -/
@[expose] def writeFileNulSpec (pathPtr : BitVec 64) (dqPath : Dfrac)
    (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 4192
  pre := fun rb =>
    ⌜rb.x0 = pathPtr ∧
      rb.x1 = BitVec.ofNat 64 pathBytes.length ∧
      pathBytes.length < 4096 ∧
      0#8 ∈ pathBytes ∧
      pathPtr.toNat + pathBytes.length ≤ 2 ^ 64⌝ ∗
    ptsTo pathPtr dqPath pathBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 1#64⌝ ∗
    ptsTo pathPtr dqPath pathBytes

#derive_abi_frames writeFileNulSpec

/-- `libsignal_cli_io::read_stdin(sretPtr)` contract across both `origStdin.length ≤ STDIN_CAP`
(`Ok(vec)`) and `STDIN_CAP < origStdin.length` (`Err` `-1#64` after freeing its growth buffer). -/
@[expose] def readStdinSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 4320 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      sretPtr ≠ 0#64 ∧
      sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      IO_CALL_PHYS ≤ physAvail ∧
      IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    stdinStream origStdin ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    if origStdin.length ≤ STDIN_CAP then
      ∃ₛ (cap : Nat) (ptr : BitVec 64) (physAfter slotsAfter : Nat),
        ⌜cap ≤ STDIN_CAP ∧
          physAvail - IO_CALL_PHYS ≤ physAfter ∧
          slotsAvail - IO_CALL_SLOTS ≤ slotsAfter⌝ ∗
        ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (sretPtr + 8#64) .full ptr ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        RustVecU8Buf m.Block cap ptr origStdin ∗
        stdinStream [] ∗
        m.Heap physAfter slotsAfter
    else
      ∃ₛ (remStdin : List (BitVec 8)) (physAfter slotsAfter : Nat),
        ⌜physAvail - IO_CALL_PHYS ≤ physAfter ∧
          slotsAvail - IO_CALL_SLOTS ≤ slotsAfter⌝ ∗
        ptsToU64 sretPtr .full (-1#64) ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗
        stdinStream remStdin ∗
        m.Heap physAfter slotsAfter

#derive_abi_frames readStdinSpec

/-- Missing-file (`ENOENT`) contract for `libsignal_cli_io::read_file(pathPtr, pathLen) -> sretPtr`:
writes `Ok(Vec::new())` (`[0#64, 1#64, 0#64]`) with zero heap allocation. -/
@[expose] def readFileMissingSpec (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 8432
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0 = pathPtr ∧
      rb.x1 = BitVec.ofNat 64 pathBytes.length ∧
      sretPtr ≠ 0#64 ∧
      sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      pathBytes.length < 4096 ∧
      0#8 ∉ pathBytes ∧
      pathPtr.toNat + pathBytes.length ≤ 2 ^ 64 ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    ptsToUninit sretPtr 24 ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath pathBytes ∗
    ErrnoOwn
  post := fun _ _ =>
    ptsToU64 sretPtr .full 0#64 ∗
    ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
    ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath pathBytes ∗
    ErrnoOwn

#derive_abi_frames readFileMissingSpec

/-- Existing-file contract for `libsignal_cli_io::read_file(pathPtr, pathLen) -> sretPtr` across
both `content.length ≤ FILE_CAP` (`Ok(vec)`) and `FILE_CAP < content.length` (`Err` `-1#64`). -/
@[expose] def readFileExistingSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0 = pathPtr ∧
      rb.x1 = BitVec.ofNat 64 pathBytes.length ∧
      sretPtr ≠ 0#64 ∧
      sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      pathBytes.length < 4096 ∧
      0#8 ∉ pathBytes ∧
      pathPtr.toNat + pathBytes.length ≤ 2 ^ 64 ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content) ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none ∧
      IO_CALL_PHYS ≤ physAvail ∧
      IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath pathBytes ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath pathBytes ∗
    if content.length ≤ FILE_CAP then
      ∃ₛ (cap : Nat) (ptr : BitVec 64) (physAfter slotsAfter : Nat),
        ⌜cap ≤ FILE_CAP ∧
          physAvail - IO_CALL_PHYS ≤ physAfter ∧
          slotsAvail - IO_CALL_SLOTS ≤ slotsAfter⌝ ∗
        ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (sretPtr + 8#64) .full ptr ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 content.length) ∗
        RustVecU8Buf m.Block cap ptr content ∗
        m.Heap physAfter slotsAfter
    else
      ∃ₛ (physAfter slotsAfter : Nat),
        ⌜physAvail - IO_CALL_PHYS ≤ physAfter ∧
          slotsAvail - IO_CALL_SLOTS ≤ slotsAfter⌝ ∗
        ptsToU64 sretPtr .full (-1#64) ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗
        m.Heap physAfter slotsAfter

#derive_abi_frames readFileExistingSpec

/-! ## 3. Shared Proof & Framing Helpers -/

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_inspect_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ r : MachineRegs, r = rb → Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  hk rb rfl

theorem bv_sub_of_le64 {a b : Nat} (ha : a < 2 ^ 64) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact hle

theorem bv_min_if64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ofNat 64 a < BitVec.ofNat 64 b then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (min a b) := by
  have hlt_iff : (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hlt : a < b
  · simp [hlt_iff.mpr hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 a < BitVec.ofNat 64 b) from fun h => hlt (hlt_iff.mp h),
          Nat.min_eq_right (Nat.le_of_not_lt hlt)]

theorem bv_add_nat64 {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := by omega
  have hb : b < 2 ^ 64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt hab]

theorem bv_shl1_nat64 {a : Nat} (ha2 : 2 * a < 2 ^ 64) :
    (BitVec.ofNat 64 a) <<< 1 = BitVec.ofNat 64 (2 * a) := by
  have _ := ha2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    AtomSep.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 =
      leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

theorem ze32_zero_orr (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| x = x := by
  simp

theorem fd_slt_zero_false {fd : Nat} (hfd_lt : fd < FsState.maxOpenFds) :
    ((BitVec.ofNat 64 fd).truncate 32).slt 0#32 = false ∧
    ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd ∧
    (BitVec.ofNat 64 fd).getLsbD 31 = false := by
  have hlt31 : fd < 2 ^ 31 := by dsimp [FsState.maxOpenFds] at hfd_lt; omega
  have hlt32 : fd < 2 ^ 32 := by omega
  have htoNat : (BitVec.ofNat 64 fd).toNat = fd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨LibsignalBinary.Proofs.Cli.IoBase.fd_slt_zero_false (by rw [htoNat]; exact hfd_lt),
    AtomSep.zeroExtend_truncate32_of_lt (by rw [htoNat]; exact hlt32), ?_⟩
  rw [BitVec.getLsbD_ofNat]
  exact Nat.testBit_lt_two_pow hlt31

theorem ptsTo_leBytes64_pair (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  have hlen : (leBytes64 a).length = 8 := rfl
  have hbnd : (leBytes64 a).length + (leBytes64 b).length ≤ 2 ^ 64 := by
    have h2 : (leBytes64 b).length = 8 := rfl
    omega
  rw [AtomSep.ptsTo_append hbnd, hlen]
  rfl

theorem out24_to_uninit (outPtr a b c : BitVec 64) :
    (ptsToU64 outPtr .full a ∗ ptsToU64 (outPtr + 8#64) .full b ∗
      ptsToU64 (outPtr + 16#64) .full c) ⊢
      |==> ptsToUninit outPtr 24 := by
  have h1 : ptsToUninit outPtr 24 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16) :=
    AtomSep.ptsToUninit_add (m := 8) (n := 16) (by decide)
  have h2 : ptsToUninit (outPtr + 8#64) 16 =
      (ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    have ha : (outPtr + 8#64) + BitVec.ofNat 64 8 = outPtr + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    simpa [ha] using AtomSep.ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)
  dsimp only [ptsToU64]
  rw [h1, h2]
  sep_frame

/-- Callee-saved SIMD preservation (`d8..d15`) across helpers that save `x19..x30` in GPR frame. -/
@[expose] def SimdUntouchedCs (rb rbL : MachineRegs) : Prop :=
  rbL.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
  rbL.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  rbL.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
  rbL.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  rbL.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
  rbL.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  rbL.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
  rbL.simd.v15.truncate 64 = rb.simd.v15.truncate 64

theorem simdUntouchedCs_refl (rb : MachineRegs) : SimdUntouchedCs rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdUntouchedCs_trans {a b c : MachineRegs}
    (hbc : CalleeSavedPreserved b c) (hab : SimdUntouchedCs a b) :
    SimdUntouchedCs a c :=
  ⟨hbc.d8_eq.trans hab.1, hbc.d9_eq.trans hab.2.1,
   hbc.d10_eq.trans hab.2.2.1, hbc.d11_eq.trans hab.2.2.2.1,
   hbc.d12_eq.trans hab.2.2.2.2.1, hbc.d13_eq.trans hab.2.2.2.2.2.1,
   hbc.d14_eq.trans hab.2.2.2.2.2.2.1, hbc.d15_eq.trans hab.2.2.2.2.2.2.2⟩

theorem calleeSavedPreserved_trans {a b c : MachineRegs}
    (hab : CalleeSavedPreserved a b) (hbc : CalleeSavedPreserved b c) :
    CalleeSavedPreserved a c where
  sp_eq := hbc.sp_eq.trans hab.sp_eq
  x19_eq := hbc.x19_eq.trans hab.x19_eq
  x20_eq := hbc.x20_eq.trans hab.x20_eq
  x21_eq := hbc.x21_eq.trans hab.x21_eq
  x22_eq := hbc.x22_eq.trans hab.x22_eq
  x23_eq := hbc.x23_eq.trans hab.x23_eq
  x24_eq := hbc.x24_eq.trans hab.x24_eq
  x25_eq := hbc.x25_eq.trans hab.x25_eq
  x26_eq := hbc.x26_eq.trans hab.x26_eq
  x27_eq := hbc.x27_eq.trans hab.x27_eq
  x28_eq := hbc.x28_eq.trans hab.x28_eq
  x29_eq := hbc.x29_eq.trans hab.x29_eq
  d8_eq := hbc.d8_eq.trans hab.d8_eq
  d9_eq := hbc.d9_eq.trans hab.d9_eq
  d10_eq := hbc.d10_eq.trans hab.d10_eq
  d11_eq := hbc.d11_eq.trans hab.d11_eq
  d12_eq := hbc.d12_eq.trans hab.d12_eq
  d13_eq := hbc.d13_eq.trans hab.d13_eq
  d14_eq := hbc.d14_eq.trans hab.d14_eq
  d15_eq := hbc.d15_eq.trans hab.d15_eq

/-- Saved 96-byte GPR frame `[rb.sp - 96 .. rb.sp)` shared by `read_stdin` and `read_file`. -/
@[expose] def readSavedFrame (rb : MachineRegs) : SepProp :=
  let sp' := rb.sp - 96#64
  ptsTo sp' .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp' + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (sp' + 32#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp' + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp' + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp' + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

theorem sp_minus_128_sret_props {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0)
    (hbound : 4224 ≤ sp.toNat) :
    (sp - 128#64) ≠ 0#64 ∧
    (sp - 128#64).toNat % 8 = 0 ∧
    (sp - 128#64).toNat + 24 ≤ 2 ^ 64 ∧
    (sp - 4224#64).toNat + 4096 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub128 : (sp - 128#64).toNat = sp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ sp.toNat; omega)]
    rfl
  have hsub4224 : (sp - 4224#64).toNat = sp.toNat - 4224 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 4224 ≤ sp.toNat; exact hbound)]
    rfl
  refine ⟨fun heq => ?_, by omega, by omega, by omega⟩
  have hz : (sp - 128#64).toNat = 0 := by rw [heq]; rfl
  omega

theorem reaches_bupd_focus {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q F pre postTarget : SepProp} {post : BitVec 64 → SepProp}
    (hstep : P ⊢ |==> Q)
    (hsplit : pre ⊢ P ∗ F)
    (hjoin : (Q ∗ F) ⊢ postTarget)
    (hk : Reaches onExit pc postTarget post) :
    Reaches onExit pc pre post :=
  Reaches.bupd_left
    (Entails.trans hsplit
      (Entails.trans (Entails.trans (AtomSep.sepConj_mono hstep Entails.rfl) (AtomSep.bupd_frame_r Q F))
        (AtomSep.bupd_mono hjoin))) hk

theorem rustVecU8Buf_zero_intro (block : BitVec 64 → Nat → SepProp) :
    emp ⊢ RustVecU8Buf block 0 1#64 [] := by
  dsimp only [RustVecU8Buf]
  exact AtomSep.pure_intro ⟨rfl, by decide⟩

theorem rustVecU8Buf_zero_prepend (block : BitVec 64 → Nat → SepProp) (P : SepProp) :
    P ⊢ RustVecU8Buf block 0 1#64 [] ∗ P := by
  dsimp only [RustVecU8Buf]
  exact AtomSep.pure_sepConj_intro_left ⟨rfl, by decide⟩ Entails.rfl

theorem reaches_prepend_zero_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {pre target : SepProp} {post : BitVec 64 → SepProp}
    (hent : (RustVecU8Buf block 0 1#64 [] ∗ pre) ⊢ target)
    (hk : Reaches onExit pc target post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre (Entails.trans (rustVecU8Buf_zero_prepend block pre) hent) hk

theorem rustVecU8Buf_zero_pure (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block 0 ptr bs ⊢ ⌜bs = [] ∧ ptr ≠ 0#64⌝ := by
  dsimp only [RustVecU8Buf]; exact Entails.rfl

theorem reaches_extract_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F pre : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (hsplit : pre ⊢ P ∗ F)
    (hpure : P ⊢ ⌜φ⌝)
    (hk : φ → Reaches onExit pc F post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre (Entails.trans hsplit (AtomSep.sepConj_mono hpure Entails.rfl))
    (Reaches.pure_left hk)

theorem reaches_open_vec_buf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)}
    {F pre : SepProp} {post : BitVec 64 → SepProp}
    (hcap : cap ≠ 0)
    (hsplit : pre ⊢ RustVecU8Buf block cap ptr bs ∗ F)
    (hk : bs.length ≤ cap → cap < 2 ^ 63 → ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      ptr.toNat + cap ≤ USER_VA_LIMIT → ptr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        ((ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block ptr cap) ∗ F) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre
    (P' := ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ((ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block ptr cap) ∗ F))
    (Entails.trans hsplit ?_) ?_
  · unfold RustVecU8Buf; simp only [hcap, ↓reduceIte]; sep_perm
  · exact Reaches.pure_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => hk h1 h2 h3 h4 h5 h6

theorem reaches_dealloc_vec_buf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)}
    {F pre : SepProp} {post : BitVec 64 → SepProp}
    (hcap : cap ≠ 0)
    (hsplit : pre ⊢ RustVecU8Buf block cap ptr bs ∗ F)
    (hk : ptr ≠ 0#64 →
      Reaches onExit pc ((ptsToUninit ptr cap ∗ block ptr cap) ∗ F) post) :
    Reaches onExit pc pre post := by
  refine reaches_bupd_focus
    (postTarget := ⌜ptr ≠ 0#64⌝ ∗ ((ptsToUninit ptr cap ∗ block ptr cap) ∗ F))
    (rustVecU8Buf_dealloc block hcap ptr bs) hsplit
    (by sep_perm) ?_
  exact Reaches.pure_left hk

theorem rustVecU8Buf_fresh_intro (block : BitVec 64 → Nat → SepProp)
    {newCap : Nat} {newPtr : BitVec 64}
    (hnc_nz : newCap ≠ 0) (hnc63 : newCap < 2 ^ 63) (hnp_nz : newPtr ≠ 0#64)
    (hnp_al : newPtr.toNat % 16 = 0) (hnp_va : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hnp_bnd : newPtr.toNat + newCap ≤ 2 ^ 64) :
    (ptsToUninit newPtr newCap ∗ block newPtr newCap) ⊢
      RustVecU8Buf block newCap newPtr [] := by
  unfold RustVecU8Buf
  simp only [hnc_nz, ↓reduceIte, List.length_nil, Nat.sub_zero,
    BitVec.add_zero, AtomSep.ptsTo_nil]
  exact AtomSep.pure_sepConj_intro_left
    ⟨Nat.zero_le _, hnc63, hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ (by sep_perm)

theorem rustVecU8Buf_realloc_intro (block : BitVec 64 → Nat → SepProp)
    {newCap : Nat} {newPtr : BitVec 64} {acc : List (BitVec 8)}
    (hnc_nz : newCap ≠ 0) (hle : acc.length ≤ newCap) (hnc63 : newCap < 2 ^ 63)
    (hnp_nz : newPtr ≠ 0#64) (hnp_al : newPtr.toNat % 16 = 0)
    (hnp_va : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hnp_bnd : newPtr.toNat + newCap ≤ 2 ^ 64) :
    (ptsTo newPtr .full acc ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
      block newPtr newCap) ⊢
      RustVecU8Buf block newCap newPtr acc := by
  unfold RustVecU8Buf; simp only [hnc_nz, ↓reduceIte]
  exact AtomSep.pure_sepConj_intro_left ⟨hle, hnc63, hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ (by sep_perm)

theorem rustVecU8Buf_append_intro (block : BitVec 64 → Nat → SepProp)
    {newCap : Nat} {newPtr : BitVec 64} {acc chunk : List (BitVec 8)}
    (hnc_nz : newCap ≠ 0) (hle : acc.length + chunk.length ≤ newCap)
    (hnc63 : newCap < 2 ^ 63) (hnp_nz : newPtr ≠ 0#64) (hnp_al : newPtr.toNat % 16 = 0)
    (hnp_va : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hnp_bnd : newPtr.toNat + newCap ≤ 2 ^ 64) :
    (ptsTo newPtr .full acc ∗
      ptsTo (newPtr + BitVec.ofNat 64 acc.length) .full chunk ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (acc.length + chunk.length))
        (newCap - (acc.length + chunk.length)) ∗
      block newPtr newCap) ⊢
      RustVecU8Buf block newCap newPtr (acc ++ chunk) := by
  unfold RustVecU8Buf; simp only [hnc_nz, ↓reduceIte, List.length_append]
  rw [AtomSep.ptsTo_append (addr := newPtr) (dq := .full) (bs1 := acc) (bs2 := chunk) (by omega)]
  exact AtomSep.pure_sepConj_intro_left ⟨hle, hnc63, hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ (by sep_perm)

theorem chunk_read_to_uninit4096 (bufPtr : BitVec 64) {want : Nat} (chunk : List (BitVec 8))
    (hchunk_le : chunk.length ≤ want) (hwant_le : want ≤ 4096) :
    (ptsTo bufPtr .full chunk ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 want) (4096 - want)) ⊢
      |==> ptsToUninit bufPtr 4096 := by
  have hs1 : ptsToUninit bufPtr 4096 =
      (ptsToUninit bufPtr want ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 want) (4096 - want)) := by
    conv => lhs; rw [show (4096 : Nat) = want + (4096 - want) from by omega]
    exact AtomSep.ptsToUninit_add (by omega)
  have hs2 : ptsToUninit bufPtr want =
      (ptsToUninit bufPtr chunk.length ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length)) := by
    conv => lhs; rw [show want = chunk.length + (want - chunk.length) from by omega]
    exact AtomSep.ptsToUninit_add (by omega)
  rw [hs1, hs2]; sep_frame

end LibsignalBinary.Proofs.Cli.IoDefs
