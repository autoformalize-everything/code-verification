/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import AsmCore.Process.Types
public import AsmCore.Process.Elf64
public import AsmCore.Syscalls.Fs.ReadWrite
public import AsmCore.Syscalls.Fs.Open

/-!
# Closure-Free File-System State (`ProofLib.Core.FastExec.FastFs`)

- **Layer / Role**: ISA-agnostic fast-execution foundation (`ProofLibFastExecCore`, `Role::Proof`,
  importing only `AsmCore.*` — zero ISA-specific or `Iris` dependencies).
- **Purpose & Key Exports**:
  - Association-list map operations (`assocLookup`, `fsAssocSet`) and extensional lookup lemmas.
  - Closure-free working-directory file-system and descriptor table (`FastFs`) mirroring
    `AsmCore.FsState` with strict spine-forcing updates (`FastFs.getEntry`, `FastFs.setEntry`,
    `FastFs.files`, `FastFs.setFile`, `FastFs.getFd`, `FastFs.setFd`, `FastFs.allocFd`,
    `FastFs.readFile?`, `FastFs.fileBytes`, `FastFs.writePos`, `FastFs.fdBytes`,
    `FastFs.ancestorWalkErrno?`, `FastFs.strictAncestorWalkErrno?`, `FastFs.init`,
    `FastFs.initFiles`, `FastFs.toFsState`).
  - Kernel-reducible observable stream and regular-file extractors and checkers
    (`FastFs.streamBytes`, `FastFs.stdoutBytes`, `FastFs.stderrBytes`, `FastFs.checkStdout`,
    `FastFs.checkStderr`, `FastFs.checkStderrIn`, `FastFs.checkFile`, `FastFs.fileBytesAt`,
    `FastFs.matchesFastFs`, `FastFs.matchesFiles`, `FastFs.matchesFilesExcluding`).
  - Extensional agreement relation `FastFs.Agrees` against `AsmCore.FsState` and soundness theorems
    for every operation, initial loader state (`FastFs.init_agrees`), and observable output check.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.FastExec

open AsmCore AsmCore.Process

/-! ## 1. Association-List Primitives -/

/-- Look up key `k` in an association list, returning the first matching value if present. -/
@[expose] def assocLookup {α β : Type} [BEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | kv :: rest => if k == kv.1 then some kv.2 else assocLookup k rest

/-- Update key `k` to value `v` in an association list, replacing the first matching entry or
    appending `(k, v)` when absent. -/
@[expose] def fsAssocSet {α β : Type} [BEq α] (k : α) (v : β) : List (α × β) → List (α × β)
  | [] => [(k, v)]
  | kv :: rest =>
    if k == kv.1 then (k, v) :: rest
    else kv :: fsAssocSet k v rest

@[simp] theorem assocLookup_nil {α β : Type} [BEq α] (k : α) :
    assocLookup k ([] : List (α × β)) = none := rfl

theorem assocLookup_fsAssocSet {α β : Type} [BEq α] [LawfulBEq α]
    (k q : α) (v : β) (xs : List (α × β)) :
    assocLookup q (fsAssocSet k v xs) = if q == k then some v else assocLookup q xs := by
  induction xs with
  | nil =>
    simp only [fsAssocSet, assocLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [fsAssocSet]
    by_cases hkk : (k == k') = true
    · have hk_eq : k = k' := eq_of_beq hkk
      subst hk_eq
      simp only [beq_self_eq_true, ↓reduceIte, assocLookup]
      cases (q == k) <;> rfl
    · simp only [Bool.not_eq_true] at hkk
      simp only [hkk, Bool.false_eq_true, ↓reduceIte, assocLookup, ih]
      by_cases hqk' : (q == k') = true
      · have hq_eq : q = k' := eq_of_beq hqk'
        subst hq_eq
        have hqk : (q == k) = false :=
          Bool.eq_false_iff.mpr fun h => by
            have h1 : q = k := eq_of_beq h
            subst h1
            simp at hkk
        simp [hqk]
      · simp only [Bool.not_eq_true] at hqk'
        simp [hqk']

@[simp] theorem assocLookup_fsAssocSet_self {α β : Type} [BEq α] [LawfulBEq α]
    (k : α) (v : β) (xs : List (α × β)) :
    assocLookup k (fsAssocSet k v xs) = some v := by
  simp [assocLookup_fsAssocSet]

theorem assocLookup_fsAssocSet_ne {α β : Type} [BEq α] [LawfulBEq α]
    {k q : α} (hne : q ≠ k) (v : β) (xs : List (α × β)) :
    assocLookup q (fsAssocSet k v xs) = assocLookup q xs := by
  simp [assocLookup_fsAssocSet, beq_eq_false_iff_ne.mpr hne]

theorem assocLookup_eq_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    {q : α} {xs : List (α × β)} (h : q ∉ xs.map Prod.fst) :
    assocLookup q xs = none := by
  induction xs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hqk' : (q == k') = false :=
      Bool.eq_false_iff.mpr fun hb => h.1 (eq_of_beq hb)
    simp only [assocLookup, hqk', Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

/-! ## 2. Closure-Free File-System State (`FastFs`) -/

/-- Closure-free working-directory file-system and file-descriptor state corresponding to
    `AsmCore.FsState`, backed by association lists for kernel-reducible evaluation. -/
structure FastFs where
  entries  : List (FsPath × Option FsEntry) := []
  stdin    : List (BitVec 8) := []
  fds      : List (BitVec 64 × Option FdEntry) := []
  stdinPos : Nat := 0
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq, BEq for FastFs
end

namespace FastFs

/-- Force the cons-spine of a list to constructor WHNF before passing it to `k`, preventing
    lazy update thunks from accumulating across multi-step kernel reduction. -/
@[expose] def forceListSpine {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => forceListSpine xs fun xs' => k (x :: xs')

@[simp] theorem forceListSpine_eq {α β : Type} (xs : List α) (k : List α → β) :
    forceListSpine xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => exact ih (fun xs' => k (x :: xs'))

/-- Force all list spines of `ff` before invoking continuation `k`. -/
@[expose, inline] def withForced {α : Type} (ff : FastFs) (k : FastFs → α) : α :=
  forceListSpine ff.entries fun es' =>
  forceListSpine ff.stdin fun si' =>
  forceListSpine ff.fds fun fds' =>
    k ⟨es', si', fds', ff.stdinPos⟩

@[simp] theorem withForced_eq {α : Type} (ff : FastFs) (k : FastFs → α) :
    ff.withForced k = k ff := by
  rcases ff with ⟨es, si, fds, sp⟩
  simp [withForced]

/-- Empty `FastFs` with only CWD (`[] = .dir`) implicitly present and no open descriptors. -/
@[expose] def empty : FastFs := ⟨[], [], [], 0⟩

/-- Look up canonical relative path `p` in `ff`, treating CWD (`[]`) as always `.dir`. -/
@[expose] def getEntry (ff : FastFs) (p : FsPath) : Option FsEntry :=
  if p.isEmpty then some .dir else (assocLookup p ff.entries).join

/-- Update canonical relative path `p` in `ff.entries`, forcing the updated list spine. -/
@[expose] def setEntry (ff : FastFs) (p : FsPath) (e : Option FsEntry) : FastFs :=
  forceListSpine (fsAssocSet p e ff.entries) fun es' => ⟨es', ff.stdin, ff.fds, ff.stdinPos⟩

/-- Look up `path` in `ff` under its canonical `normalizePath` key. -/
@[expose] def files (ff : FastFs) (path : String) : Option FsEntry :=
  ff.getEntry (normalizePath path)

/-- Update `path` in `ff` under its canonical `normalizePath` key. -/
@[expose] def setFile (ff : FastFs) (path : String) (e : Option FsEntry) : FastFs :=
  ff.setEntry (normalizePath path) e

/-- Look up open file descriptor `fd` in `ff.fds`. -/
@[expose] def getFd (ff : FastFs) (fd : BitVec 64) : Option FdEntry :=
  (assocLookup fd ff.fds).join

/-- Update open file descriptor `fd` in `ff.fds`, forcing the updated list spine. -/
@[expose] def setFd (ff : FastFs) (fd : BitVec 64) (e : Option FdEntry) : FastFs :=
  forceListSpine (fsAssocSet fd e ff.fds) fun fds' => ⟨ff.entries, ff.stdin, fds', ff.stdinPos⟩

/-- Replace the out-of-band `stdin` byte stream of `ff`. -/
@[expose] def setStdin (ff : FastFs) (stdin : List (BitVec 8)) : FastFs :=
  ⟨ff.entries, stdin, ff.fds, ff.stdinPos⟩

/-- Update the shared `stdin` byte read cursor of `ff`. -/
@[expose] def setStdinPos (ff : FastFs) (pos : Nat) : FastFs :=
  ⟨ff.entries, ff.stdin, ff.fds, pos⟩

/-- Linear scan for the lowest unused descriptor in `[i, i + rem)`. -/
@[expose] def allocFdLoop (ff : FastFs) : Nat → Nat → Option (BitVec 64)
  | _, 0 => none
  | i, rem + 1 =>
    if ff.getFd (BitVec.ofNat 64 i) == none then some (BitVec.ofNat 64 i)
    else ff.allocFdLoop (i + 1) rem

/-- Allocate the lowest unused file descriptor in `[3, FsState.maxOpenFds)`. -/
@[expose] def allocFd (ff : FastFs) : Option (BitVec 64) :=
  ff.allocFdLoop 3 (FsState.maxOpenFds - 3)

/-- Extract the byte payload of a regular-file `FsEntry` (`none` for directories). -/
@[expose] def fsEntryBytes? : FsEntry → Option (List (BitVec 8))
  | .file bs => some bs
  | .dir => none

/-- Extract the byte payload of an optional `FsEntry` (`none` when absent or a directory). -/
@[expose] def optEntryBytes? : Option FsEntry → Option (List (BitVec 8))
  | none => none
  | some e => fsEntryBytes? e

/-- Look up the byte contents of regular file `path` in `ff` (`none` if absent or a directory). -/
@[expose] def readFile? (ff : FastFs) (path : String) : Option (List (BitVec 8)) :=
  optEntryBytes? (ff.files path)

/-- Current byte contents of regular file `path` in `ff` (`[]` if absent or a directory). -/
@[expose] def fileBytes (ff : FastFs) (path : String) : List (BitVec 8) :=
  (ff.readFile? path).getD []

/-- Effective starting byte offset for `write` on `desc` in `ff`. -/
@[expose] def writePos (ff : FastFs) (desc : FdEntry) : Nat :=
  if desc.append then (ff.fileBytes desc.path).length else desc.offset

/-- Helper dispatching `fdBytes` on `FdKind`. -/
@[expose] def fdBytesForKind (ff : FastFs) (path : String) : FdKind → List (BitVec 8)
  | .stdio => ff.stdin
  | .localFile => ff.fileBytes path
  | .localDir => []
  | .custom _ => []

/-- Byte sequence backing an open `.localFile` or `.stdio` descriptor in `ff`. -/
@[expose] def fdBytes (ff : FastFs) (desc : FdEntry) : List (BitVec 8) :=
  ff.fdBytesForKind desc.path desc.kind

/-- Walk relative path components in `ff` starting from canonical directory `cur`, returning the
    first POSIX walk error (`ENAMETOOLONG`, `ENOTDIR`, or `ENOENT`) if any. -/
@[expose] def ancestorWalkAux (ff : FastFs) (cur : FsPath) : List String → Option (BitVec 64)
  | [] => none
  | seg :: rest =>
    if seg.length > NAME_MAX then some ENAMETOOLONG
    else if seg == "." then ff.ancestorWalkAux cur rest
    else if seg == ".." then ff.ancestorWalkAux cur.dropLast rest
    else
      let cur' := cur ++ [seg]
      match ff.getEntry cur' with
      | some .dir => ff.ancestorWalkAux cur' rest
      | some (.file _) => some ENOTDIR
      | none => some ENOENT

/-- `FastFs` counterpart of `AsmCore.strictAncestorWalkErrno?`. -/
@[expose] def strictAncestorWalkErrno? (ff : FastFs) (rawPath : String) : Option (BitVec 64) :=
  ff.ancestorWalkAux [] ((splitSlash rawPath).filter (!·.isEmpty)).dropLast

/-- `FastFs` counterpart of `AsmCore.ancestorWalkErrno?`. -/
@[expose] def ancestorWalkErrno? (ff : FastFs) (rawPath : String) : Option (BitVec 64) :=
  let segs := (splitSlash rawPath).filter (!·.isEmpty)
  let strict := ff.ancestorWalkAux [] segs.dropLast
  if strict.isSome then strict
  else if segs.getLast?.any (·.length > NAME_MAX) then some ENAMETOOLONG
  else none

/-- Convert `ff : FastFs` back to its corresponding `AsmCore.FsState`. -/
@[expose] def toFsState (ff : FastFs) : FsState where
  entries  := fun q => ff.getEntry q
  stdin    := ff.stdin
  stdinPos := ff.stdinPos
  fds      := fun fd => ff.getFd fd

/-- Construct the closure-free initial `FastFs` matching `AsmCore.Process.initFsState inputs`. -/
@[expose] def init (inputs : ProcessInputs) : FastFs :=
  let withDirs := inputs.dirs.foldl
    (fun ff d => (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ff) FastFs.empty
  let withFiles := inputs.files.foldl
    (fun ff pbs =>
      let withAnc := ((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) ff
      withAnc.setFile pbs.1 (some (.file pbs.2))) withDirs
  let ff1 := withFiles.setFd 0#64
    (some { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio })
  let ff2 := ff1.setFd 1#64
    (some { path := "", accMode := .wronly, append := false, offset := 0, kind := .stdio })
  let ff3 := ff2.setFd 2#64
    (some { path := "", accMode := .wronly, append := false, offset := 0, kind := .stdio })
  ff3.setStdin inputs.stdin

/-- Construct the initial `FastFs` populated with regular files `files` (and empty `dirs`/`stdin`). -/
@[expose] def initFiles (files : List (String × List (BitVec 8))) : FastFs :=
  FastFs.init { files := files }

/-! ## 3. Observable Stream & Regular-File Checkers -/

/-- Extract the byte carried by a `TraceEvent` if it targets `stream`. -/
@[expose] def traceEventByte? (stream : OutputStream) : TraceEvent → Option (BitVec 8)
  | .writeByte s b => if s == stream then some b else none
  | .fileChanged _ => none
  | .readStdinByte _ => none

/-- Prepend an optional element onto a list. -/
@[expose] def consOpt {α : Type} (xs : List α) : Option α → List α
  | none => xs
  | some x => x :: xs

/-- Tail-recursive accumulator loop for `streamBytes`. -/
@[expose] def streamBytesAux (stream : OutputStream) (acc : List (BitVec 8)) :
    List TraceEvent → List (BitVec 8)
  | [] => acc.reverse
  | ev :: rest =>
    streamBytesAux stream (consOpt acc (traceEventByte? stream ev)) rest

/-- Closure-free extractor of all bytes written to `stream` in `tr`, in order. -/
@[expose] def streamBytes (stream : OutputStream) (tr : List TraceEvent) : List (BitVec 8) :=
  streamBytesAux stream [] tr

/-- Closure-free extractor of all bytes written to `stdout` (`fd = 1`) in `tr`, in order. -/
@[expose] def stdoutBytes (tr : List TraceEvent) : List (BitVec 8) :=
  streamBytes .stdout tr

/-- Closure-free extractor of all bytes written to `stderr` (`fd = 2`) in `tr`, in order. -/
@[expose] def stderrBytes (tr : List TraceEvent) : List (BitVec 8) :=
  streamBytes .stderr tr

/-- Decidable check that `tr` wrote exactly `expected` bytes to `stdout`. -/
@[expose] def checkStdout (tr : List TraceEvent) (expected : List (BitVec 8)) : Bool :=
  stdoutBytes tr == expected

/-- Decidable check that `tr` wrote exactly `expected` bytes to `stderr`. -/
@[expose] def checkStderr (tr : List TraceEvent) (expected : List (BitVec 8)) : Bool :=
  stderrBytes tr == expected

/-- Decidable check that the `stderr` byte sequence of `tr` belongs to `allowed`. -/
@[expose] def checkStderrIn (tr : List TraceEvent) (allowed : List (List (BitVec 8))) : Bool :=
  allowed.contains (stderrBytes tr)

/-- Regular-file byte contents at canonical path `q` (`none` if absent or a directory). -/
@[expose] def fileBytesAt (ff : FastFs) (q : FsPath) : Option (List (BitVec 8)) :=
  optEntryBytes? (ff.getEntry q)

/-- Regular-file byte contents at canonical path `q`, returning `none` for paths in
    `excludedPaths`. -/
@[expose] def fileBytesAtExcluding (ff : FastFs) (excludedPaths : List FsPath) (q : FsPath) :
    Option (List (BitVec 8)) :=
  if excludedPaths.contains q then none else ff.fileBytesAt q

/-- Decidable check that regular file `path` in `ff` equals `expected`. -/
@[expose] def checkFile (ff : FastFs) (path : String) (expected : Option (List (BitVec 8))) : Bool :=
  ff.readFile? path == expected

/-- Decidable check that `ff1` and `ff2` have identical regular-file contents across all paths. -/
@[expose] def matchesFastFs (ff1 ff2 : FastFs) : Bool :=
  let keys := ff1.entries.map Prod.fst ++ ff2.entries.map Prod.fst
  keys.all fun q => ff1.fileBytesAt q == ff2.fileBytesAt q

/-- Decidable check that `ff` has the same regular-file contents across all paths as
    `FastFs.initFiles expected`. -/
@[expose] def matchesFiles (ff : FastFs) (expected : List (String × List (BitVec 8))) : Bool :=
  ff.matchesFastFs (FastFs.initFiles expected)

/-- Decidable check that `ff` and `FastFs.initFiles expected` agree on all regular files outside
    `excluded` (normalized via `normalizePath`). -/
@[expose] def matchesFilesExcluding (ff : FastFs) (excluded : List String)
    (expected : List (String × List (BitVec 8))) : Bool :=
  let excludedPaths := excluded.map normalizePath
  let ffExp := FastFs.initFiles expected
  let keys := ff.entries.map Prod.fst ++ ffExp.entries.map Prod.fst
  keys.all fun q =>
    ff.fileBytesAtExcluding excludedPaths q == ffExp.fileBytesAtExcluding excludedPaths q

/-! ## 4. Extensional Agreement (`Agrees`) & Soundness Theorems -/

/-- Extensional agreement between `ff : FastFs` and `fs : AsmCore.FsState`. -/
@[expose] def Agrees (ff : FastFs) (fs : FsState) : Prop :=
  (∀ q : FsPath, q.isEmpty = false → (assocLookup q ff.entries).join = fs.entries q) ∧
  ff.stdin = fs.stdin ∧
  (∀ fd : BitVec 64, (assocLookup fd ff.fds).join = fs.fds fd) ∧
  ff.stdinPos = fs.stdinPos ∧
  fs.stdioClosed = 0#3 ∧
  fs.stdinQueue = []

theorem agrees_toFsState (ff : FastFs) : ff.Agrees ff.toFsState := by
  refine ⟨fun q hq => ?_, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  simp only [toFsState, getEntry, hq, Bool.false_eq_true, ↓reduceIte]

theorem empty_agrees : FastFs.empty.Agrees ({} : FsState) := by
  refine ⟨fun q hq => ?_, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  simp [FastFs.empty, hq]

theorem getEntry_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (p : FsPath) :
    ff.getEntry p = fs.getEntry p := by
  simp only [getEntry, FsState.getEntry]
  cases hp : p.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h.1 p hp
  · simp only [↓reduceIte]

theorem files_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (path : String) :
    ff.files path = fs.files path :=
  getEntry_agrees h (normalizePath path)

theorem setEntry_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (p : FsPath) (e : Option FsEntry) :
    (ff.setEntry p e).Agrees (fs.setEntry p e) := by
  rcases ff with ⟨es, si, fds, sp⟩
  simp only [setEntry, forceListSpine_eq]
  refine ⟨fun q hq => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  simp only [FsState.setEntry, assocLookup_fsAssocSet]
  cases hqp : (q == p)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h.1 q hq
  · simp only [↓reduceIte, Option.join_some]

theorem setFile_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (path : String) (e : Option FsEntry) :
    (ff.setFile path e).Agrees (fs.setFile path e) :=
  setEntry_agrees h (normalizePath path) e

theorem getFd_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (fd : BitVec 64) :
    ff.getFd fd = fs.fds fd :=
  h.2.2.1 fd

theorem setFd_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (fd : BitVec 64) (e : Option FdEntry) :
    (ff.setFd fd e).Agrees (fs.setFd fd e) := by
  rcases ff with ⟨es, si, fds, sp⟩
  simp only [setFd, forceListSpine_eq]
  refine ⟨h.1, h.2.1, fun k => ?_, h.2.2.2⟩
  simp only [FsState.setFd, assocLookup_fsAssocSet]
  cases hkf : (k == fd)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h.2.2.1 k
  · simp only [↓reduceIte, Option.join_some]

theorem setStdin_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (stdin : List (BitVec 8)) :
    (ff.setStdin stdin).Agrees { fs with stdin := stdin } :=
  ⟨h.1, rfl, h.2.2⟩

theorem setStdinPos_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (pos : Nat) :
    (ff.setStdinPos pos).Agrees { fs with stdinPos := pos } :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2⟩

theorem stdinPos_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    ff.stdinPos = fs.stdinPos :=
  h.2.2.2.1

theorem stdinQueue_eq_nil {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    fs.stdinQueue = [] :=
  h.2.2.2.2.2

theorem isStdioClosed_eq_false {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (fd : BitVec 64) :
    fs.isStdioClosed fd = false := by
  unfold FsState.isStdioClosed
  rw [h.2.2.2.2.1]
  simp

private theorem allocFdLoop_eq_range' {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (k n : Nat) :
    ff.allocFdLoop (k + 3) n =
      ((List.range' k n).find? fun i => fs.fds (BitVec.ofNat 64 (i + 3)) == none).map
        (fun i => BitVec.ofNat 64 (i + 3)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [allocFdLoop, List.range'_succ, List.find?_cons, getFd_agrees h]
    cases hfd : (fs.fds (BitVec.ofNat 64 (k + 3)) == none)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hidx : k + 3 + 1 = k + 1 + 3 := by omega
      rw [hidx]
      exact ih (k + 1)
    · simp only [↓reduceIte, Option.map_some]

theorem allocFd_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) :
    ff.allocFd = fs.allocFd := by
  unfold allocFd FsState.allocFd FsState.allocFdFrom
  simp only [show ¬ 3 ≥ FsState.maxOpenFds by decide, ↓reduceIte]
  rw [List.range_eq_range']
  simpa only [Nat.zero_add] using allocFdLoop_eq_range' h 0 (FsState.maxOpenFds - 3)

theorem optEntryBytes?_eq_match (e : Option FsEntry) :
    optEntryBytes? e = match e with | some (.file bs) => some bs | _ => none := by
  cases e with
  | none => rfl
  | some x => cases x <;> rfl

theorem readFile?_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (path : String) :
    ff.readFile? path = optEntryBytes? (fs.files path) := by
  unfold readFile?
  rw [files_agrees h path]

theorem readFile?_eq_outcome {ff : FastFs} {out : ProcessOutcome}
    (h : ff.Agrees out.fs) (path : String) :
    ff.readFile? path = out.fileBytes? path := by
  rw [readFile?_agrees h path, optEntryBytes?_eq_match]
  rfl

theorem fileBytes_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (path : String) :
    ff.fileBytes path = fs.fileBytes path := by
  unfold fileBytes FsState.fileBytes
  rw [readFile?_agrees h path]
  cases fs.files path with
  | none => rfl
  | some e => cases e <;> rfl

theorem writePos_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (desc : FdEntry) :
    ff.writePos desc = fs.writePos desc := by
  unfold writePos FsState.writePos
  rw [fileBytes_agrees h desc.path]

theorem fdBytes_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (desc : FdEntry) :
    ff.fdBytes desc = fs.fdBytes desc := by
  unfold fdBytes FsState.fdBytes
  cases desc.kind with
  | stdio => exact h.2.1
  | localFile =>
    simp only [fdBytesForKind]
    rw [fileBytes_agrees h desc.path]
    rfl
  | localDir => rfl
  | custom _ => rfl

private theorem ancestorWalkAux_eq {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (cur : FsPath) (segs : List String) :
    ff.ancestorWalkAux cur segs = AsmCore.ancestorWalkErrno?.walk fs cur segs := by
  induction segs generalizing cur with
  | nil => rfl
  | cons seg rest ih =>
    unfold ancestorWalkAux AsmCore.ancestorWalkErrno?.walk
    dsimp only
    split
    · rfl
    · split
      · exact ih _
      · split
        · exact ih _
        · rw [getEntry_agrees h]
          cases fs.getEntry (cur ++ [seg]) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact ih _
            | file _ => rfl

theorem strictAncestorWalkErrno?_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (rawPath : String) :
    ff.strictAncestorWalkErrno? rawPath = AsmCore.strictAncestorWalkErrno? fs rawPath :=
  ancestorWalkAux_eq h [] _

theorem ancestorWalkErrno?_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs)
    (rawPath : String) :
    ff.ancestorWalkErrno? rawPath = AsmCore.ancestorWalkErrno? fs rawPath := by
  unfold ancestorWalkErrno? AsmCore.ancestorWalkErrno?
  dsimp only
  rw [ancestorWalkAux_eq h [] _]
  cases AsmCore.ancestorWalkErrno?.walk fs [] ((splitSlash rawPath).filter (!·.isEmpty)).dropLast <;> rfl

private theorem foldl_rel {α β γ : Type} (R : α → β → Prop)
    (f : α → γ → α) (g : β → γ → β)
    (hstep : ∀ a b x, R a b → R (f a x) (g b x)) :
    ∀ (xs : List γ) {a : α} {b : β}, R a b → R (xs.foldl f a) (xs.foldl g b)
  | [], _, _, h => h
  | x :: xs, _, _, h => foldl_rel R f g hstep xs (hstep _ _ x h)

/-- `FastFs.init inputs` agrees with `AsmCore.Process.initFsState inputs` for every
    `ProcessInputs`. -/
theorem init_agrees (inputs : ProcessInputs) :
    (FastFs.init inputs).Agrees (initFsState inputs) := by
  unfold FastFs.init initFsState
  dsimp only
  let stepDirF := fun (ff : FastFs) (d : String) =>
    (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ff
  let stepDirS := fun (fs : FsState) (d : String) =>
    (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs
  have hdirs : Agrees (inputs.dirs.foldl stepDirF FastFs.empty) (inputs.dirs.foldl stepDirS {}) := by
    refine foldl_rel Agrees stepDirF stepDirS (fun a b d hab => ?_) inputs.dirs empty_agrees
    exact foldl_rel Agrees _ _ (fun a' b' pref h' => setEntry_agrees h' pref _)
      (FsPath.nonEmptyPrefixes (normalizePath d)) hab
  let stepFileF := fun (ff : FastFs) (pbs : String × List (BitVec 8)) =>
    (((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ff).setFile pbs.1 (some (.file pbs.2))
  let stepFileS := fun (fs : FsState) (pbs : String × List (BitVec 8)) =>
    (((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile pbs.1 (some (.file pbs.2))
  have hfiles : Agrees
      (inputs.files.foldl stepFileF (inputs.dirs.foldl stepDirF FastFs.empty))
      (inputs.files.foldl stepFileS (inputs.dirs.foldl stepDirS {})) := by
    refine foldl_rel Agrees stepFileF stepFileS (fun a b pbs hab => ?_) inputs.files hdirs
    apply setFile_agrees
    exact foldl_rel Agrees _ _ (fun a' b' pref h' => setEntry_agrees h' pref _)
      ((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast) hab
  let fd0 : Option FdEntry :=
    some { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio }
  let fd12 : Option FdEntry :=
    some { path := "", accMode := .wronly, append := false, offset := 0, kind := .stdio }
  have hfd2 := setFd_agrees (setFd_agrees (setFd_agrees hfiles 0#64 fd0) 1#64 fd12) 2#64 fd12
  have hsp : ((((inputs.files.foldl stepFileS (inputs.dirs.foldl stepDirS {})).setFd 0#64 fd0).setFd 1#64 fd12).setFd 2#64 fd12).stdinPos = 0 := by
    change (inputs.files.foldl stepFileS (inputs.dirs.foldl stepDirS {})).stdinPos = 0
    have hd0 : (inputs.dirs.foldl stepDirS {}).stdinPos = 0 := by
      refine foldl_rel (α := Unit) (fun _ (b : FsState) => b.stdinPos = 0) (fun _ _ => ()) stepDirS
        (fun _ _ d hb => ?_) inputs.dirs (a := ()) rfl
      exact foldl_rel (α := Unit) (fun _ (b : FsState) => b.stdinPos = 0) (fun _ _ => ())
        (fun acc pref => acc.setEntry pref (some .dir))
        (fun _ _ _ h' => h') (FsPath.nonEmptyPrefixes (normalizePath d)) (a := ()) hb
    refine foldl_rel (α := Unit) (fun _ (b : FsState) => b.stdinPos = 0) (fun _ _ => ()) stepFileS
      (fun _ _ pbs hb => ?_) inputs.files (a := ()) hd0
    exact foldl_rel (α := Unit) (fun _ (b : FsState) => b.stdinPos = 0) (fun _ _ => ())
      (fun acc pref => acc.setEntry pref (some .dir))
      (fun _ _ _ h' => h') ((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast) (a := ()) hb
  exact ⟨hfd2.1, rfl, hfd2.2.2.1, hfd2.2.2.2.1.trans hsp, rfl, rfl⟩

theorem initFiles_agrees (files : List (String × List (BitVec 8))) :
    (FastFs.initFiles files).Agrees (initFsState { files := files }) :=
  init_agrees { files := files }

/-! ## 5. Soundness of Stream & Regular-File Checks -/

private theorem streamBytesAux_eq (stream : OutputStream) (acc : List (BitVec 8))
    (tr : List TraceEvent) :
    streamBytesAux stream acc tr = acc.reverse ++ ProcessOutcome.traceStreamBytes stream tr := by
  induction tr generalizing acc with
  | nil =>
    simp [streamBytesAux, ProcessOutcome.traceStreamBytes]
  | cons ev rest ih =>
    cases ev with
    | writeByte s b =>
      cases hs : (s == stream) with
      | false =>
        simp only [streamBytesAux, traceEventByte?, hs, Bool.false_eq_true, ↓reduceIte, consOpt,
          ProcessOutcome.traceStreamBytes, List.filterMap_cons]
        exact ih acc
      | true =>
        simp only [streamBytesAux, traceEventByte?, hs, ↓reduceIte, consOpt,
          ProcessOutcome.traceStreamBytes, List.filterMap_cons]
        rw [ih (b :: acc), List.reverse_cons, List.append_assoc]
        rfl
    | fileChanged p =>
      simp only [streamBytesAux, traceEventByte?, consOpt, ProcessOutcome.traceStreamBytes,
        List.filterMap_cons]
      exact ih acc
    | readStdinByte _ =>
      simp only [streamBytesAux, traceEventByte?, consOpt, ProcessOutcome.traceStreamBytes,
        List.filterMap_cons]
      exact ih acc

theorem streamBytes_eq_traceStreamBytes (stream : OutputStream) (tr : List TraceEvent) :
    streamBytes stream tr = ProcessOutcome.traceStreamBytes stream tr := by
  simp [streamBytes, streamBytesAux_eq]

theorem stdoutBytes_eq_traceStreamBytes (tr : List TraceEvent) :
    stdoutBytes tr = ProcessOutcome.traceStreamBytes .stdout tr :=
  streamBytes_eq_traceStreamBytes .stdout tr

theorem stderrBytes_eq_traceStreamBytes (tr : List TraceEvent) :
    stderrBytes tr = ProcessOutcome.traceStreamBytes .stderr tr :=
  streamBytes_eq_traceStreamBytes .stderr tr

private theorem traceStreamBytes_stdout_eq_os (tr : List TraceEvent) :
    ProcessOutcome.traceStreamBytes .stdout tr =
      tr.filterMap (fun | .writeByte .stdout b => some b | _ => none) := by
  unfold ProcessOutcome.traceStreamBytes
  congr 1
  funext ev
  cases ev with
  | writeByte s b => cases s <;> rfl
  | fileChanged _ => rfl
  | readStdinByte _ => rfl

private theorem traceStreamBytes_stderr_eq_os (tr : List TraceEvent) :
    ProcessOutcome.traceStreamBytes .stderr tr =
      tr.filterMap (fun | .writeByte .stderr b => some b | _ => none) := by
  unfold ProcessOutcome.traceStreamBytes
  congr 1
  funext ev
  cases ev with
  | writeByte s b => cases s <;> rfl
  | fileChanged _ => rfl
  | readStdinByte _ => rfl

theorem stdoutBytes_eq_os (os : LinuxOsState) :
    stdoutBytes os.trace = os.stdoutBytes := by
  rw [stdoutBytes_eq_traceStreamBytes, traceStreamBytes_stdout_eq_os]
  rfl

theorem stderrBytes_eq_os (os : LinuxOsState) :
    stderrBytes os.trace = os.stderrBytes := by
  rw [stderrBytes_eq_traceStreamBytes, traceStreamBytes_stderr_eq_os]
  rfl

theorem checkStdout_sound {tr : List TraceEvent} {expected : List (BitVec 8)}
    (h : checkStdout tr expected = true) :
    ProcessOutcome.traceStreamBytes .stdout tr = expected := by
  rw [← stdoutBytes_eq_traceStreamBytes]
  exact eq_of_beq h

theorem checkStdout_os_sound {os : LinuxOsState} {expected : List (BitVec 8)}
    (h : checkStdout os.trace expected = true) :
    os.stdoutBytes = expected := by
  rw [← stdoutBytes_eq_os]
  exact eq_of_beq h

theorem checkStderr_sound {tr : List TraceEvent} {expected : List (BitVec 8)}
    (h : checkStderr tr expected = true) :
    ProcessOutcome.traceStreamBytes .stderr tr = expected := by
  rw [← stderrBytes_eq_traceStreamBytes]
  exact eq_of_beq h

theorem checkStderr_os_sound {os : LinuxOsState} {expected : List (BitVec 8)}
    (h : checkStderr os.trace expected = true) :
    os.stderrBytes = expected := by
  rw [← stderrBytes_eq_os]
  exact eq_of_beq h

theorem checkStderrIn_sound {tr : List TraceEvent} {allowed : List (List (BitVec 8))}
    (h : checkStderrIn tr allowed = true) :
    ProcessOutcome.traceStreamBytes .stderr tr ∈ allowed := by
  rw [← stderrBytes_eq_traceStreamBytes]
  exact List.contains_iff_mem.mp h

theorem checkStderrIn_os_sound {os : LinuxOsState} {allowed : List (List (BitVec 8))}
    (h : checkStderrIn os.trace allowed = true) :
    os.stderrBytes ∈ allowed := by
  rw [← stderrBytes_eq_os]
  exact List.contains_iff_mem.mp h

theorem fileBytesAt_agrees {ff : FastFs} {fs : FsState} (h : ff.Agrees fs) (q : FsPath) :
    ff.fileBytesAt q = optEntryBytes? (fs.getEntry q) := by
  unfold fileBytesAt
  rw [getEntry_agrees h q]

theorem fileBytesAt_eq_none_of_not_mem {ff : FastFs} {q : FsPath}
    (h : q ∉ ff.entries.map Prod.fst) :
    ff.fileBytesAt q = none := by
  simp only [fileBytesAt, getEntry]
  cases hq : q.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, assocLookup_eq_none_of_not_mem h, Option.join_none]
    rfl
  · simp only [↓reduceIte]
    rfl

theorem fileBytesAtExcluding_eq_none_of_not_mem {ff : FastFs}
    {excludedPaths : List FsPath} {q : FsPath}
    (h : q ∉ ff.entries.map Prod.fst) :
    ff.fileBytesAtExcluding excludedPaths q = none := by
  unfold fileBytesAtExcluding
  cases excludedPaths.contains q
  · simp only [Bool.false_eq_true, ↓reduceIte, fileBytesAt_eq_none_of_not_mem h]
  · rfl

theorem checkFile_sound {ff : FastFs} {fs : FsState} {path : String}
    {expected : Option (List (BitVec 8))}
    (h : ff.Agrees fs) (hchk : ff.checkFile path expected = true) :
    optEntryBytes? (fs.files path) = expected := by
  rw [← readFile?_agrees h path]
  exact eq_of_beq hchk

theorem checkFile_outcome_sound {ff : FastFs} {out : ProcessOutcome} {path : String}
    {expected : Option (List (BitVec 8))}
    (h : ff.Agrees out.fs) (hchk : ff.checkFile path expected = true) :
    out.fileBytes? path = expected := by
  rw [← readFile?_eq_outcome h path]
  exact eq_of_beq hchk

theorem matchesFastFs_sound {ff1 ff2 : FastFs} {fs1 fs2 : FsState}
    (h1 : ff1.Agrees fs1) (h2 : ff2.Agrees fs2)
    (hm : ff1.matchesFastFs ff2 = true) (path : String) :
    optEntryBytes? (fs1.files path) = optEntryBytes? (fs2.files path) := by
  change optEntryBytes? (fs1.getEntry (normalizePath path)) =
    optEntryBytes? (fs2.getEntry (normalizePath path))
  rw [← fileBytesAt_agrees h1 (normalizePath path), ← fileBytesAt_agrees h2 (normalizePath path)]
  unfold matchesFastFs at hm
  simp only [List.all_eq_true] at hm
  by_cases hmem : normalizePath path ∈ ff1.entries.map Prod.fst ++ ff2.entries.map Prod.fst
  · exact eq_of_beq (hm (normalizePath path) hmem)
  · simp only [List.mem_append, not_or] at hmem
    rw [fileBytesAt_eq_none_of_not_mem hmem.1, fileBytesAt_eq_none_of_not_mem hmem.2]

theorem matchesFiles_sound {ff : FastFs} {fs : FsState}
    {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees fs) (hm : ff.matchesFiles expected = true) (path : String) :
    optEntryBytes? (fs.files path) =
      optEntryBytes? ((initFsState { files := expected }).files path) :=
  matchesFastFs_sound h (initFiles_agrees expected) hm path

theorem matchesFiles_outcome_sound {ff : FastFs} {out : ProcessOutcome}
    {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees out.fs) (hm : ff.matchesFiles expected = true) (path : String) :
    out.fileBytes? path =
      optEntryBytes? ((initFsState { files := expected }).files path) := by
  rw [← readFile?_eq_outcome h path, readFile?_agrees h path]
  exact matchesFiles_sound h hm path

theorem matchesFilesExcluding_sound {ff : FastFs} {fs : FsState}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees fs) (hm : ff.matchesFilesExcluding excluded expected = true)
    (path : String) :
    (if (excluded.map normalizePath).contains (normalizePath path) then none
     else optEntryBytes? (fs.files path)) =
      (if (excluded.map normalizePath).contains (normalizePath path) then none
       else optEntryBytes? ((initFsState { files := expected }).files path)) := by
  have h1 :
      (if (excluded.map normalizePath).contains (normalizePath path) then none
       else optEntryBytes? (fs.files path)) =
        ff.fileBytesAtExcluding (excluded.map normalizePath) (normalizePath path) := by
    unfold fileBytesAtExcluding FsState.files
    rw [← fileBytesAt_agrees h (normalizePath path)]
  have hexp := initFiles_agrees expected
  have h2 :
      (if (excluded.map normalizePath).contains (normalizePath path) then none
       else optEntryBytes? ((initFsState { files := expected }).files path)) =
        (FastFs.initFiles expected).fileBytesAtExcluding (excluded.map normalizePath)
          (normalizePath path) := by
    unfold fileBytesAtExcluding FsState.files
    rw [← fileBytesAt_agrees hexp (normalizePath path)]
  rw [h1, h2]
  unfold matchesFilesExcluding at hm
  simp only [List.all_eq_true] at hm
  by_cases hmem : normalizePath path ∈
      ff.entries.map Prod.fst ++ (FastFs.initFiles expected).entries.map Prod.fst
  · exact eq_of_beq (hm (normalizePath path) hmem)
  · simp only [List.mem_append, not_or] at hmem
    rw [fileBytesAtExcluding_eq_none_of_not_mem hmem.1,
        fileBytesAtExcluding_eq_none_of_not_mem hmem.2]

theorem matchesFilesExcluding_outcome_sound {ff : FastFs} {out : ProcessOutcome}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees out.fs) (hm : ff.matchesFilesExcluding excluded expected = true)
    (path : String) :
    (if (excluded.map normalizePath).contains (normalizePath path) then none
     else out.fileBytes? path) =
      (if (excluded.map normalizePath).contains (normalizePath path) then none
       else optEntryBytes? ((initFsState { files := expected }).files path)) := by
  rw [← readFile?_eq_outcome h path, readFile?_agrees h path]
  exact matchesFilesExcluding_sound h hm path

theorem matchesFilesExcluding_outcome_of_not_excluded {ff : FastFs} {out : ProcessOutcome}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : ff.Agrees out.fs) (hm : ff.matchesFilesExcluding excluded expected = true)
    {path : String}
    (hnot : (excluded.map normalizePath).contains (normalizePath path) = false) :
    out.fileBytes? path =
      optEntryBytes? ((initFsState { files := expected }).files path) := by
  have hEq := matchesFilesExcluding_outcome_sound h hm path
  simpa only [hnot, Bool.false_eq_true, ↓reduceIte] using hEq

end FastFs

end ProofLib.Core.FastExec
