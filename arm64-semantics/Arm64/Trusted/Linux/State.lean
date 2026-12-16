/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import Arm64.Trusted.ISA.Memory
public import Arm64.Trusted.ISA.State

/-!
# Linux AArch64 User-Space OS State & VM Metadata (`Arm64.Trusted.Linux.State`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Re-exports Linux VM metadata (`LinuxVmMeta`, `Memory`), trace,
  VFS, signal, and `LinuxOsState` definitions from `AsmCore.Linux.State` under `Arm64`, and defines
  the Linux AArch64 machine state abbreviation `State := CpuState LinuxOsState LinuxVmMeta` with
  forwarding accessors and mutators on `CpuState`.
-/

@[expose] public section

namespace Arm64

export AsmCore (
  LinuxVmMeta Memory
  OutputStream TraceEvent Timespec
  FsEntry FdAccessMode FdKind MAX_LFS_FILESIZE FsPath
  splitSlash hasLeadingSlash hasDotDot normalizePath joinSlashChars
  FdEntry FsState SigAction SigAltStack ResourceLimits LinuxOsState
)

namespace Mem
export AsmCore.Mem (isLazyFree isAnon allNoLazyFree allAnon)
end Mem

namespace OutputStream
export AsmCore.OutputStream (stdout stderr fd ofFd)
end OutputStream

namespace TraceEvent
export AsmCore.TraceEvent (writeByte fileChanged readStdinByte stdin stdout stderr ofBytes ofStdinBytes)
end TraceEvent

namespace FsEntry
export AsmCore.FsEntry (file dir)
end FsEntry

namespace FdAccessMode
export AsmCore.FdAccessMode (rdonly wronly rdwr canRead canWrite)
end FdAccessMode

namespace FdKind
export AsmCore.FdKind (localFile localDir stdio custom)
end FdKind

namespace FsPath
export AsmCore.FsPath (nonEmptyPrefixes toPathString)
end FsPath

namespace FsState
export AsmCore.FsState (maxOpenFds getEntry setEntry files setFile fdBytes setFd allocFd)
end FsState

namespace LinuxOsState
export AsmCore.LinuxOsState (
  ext ext_iff
  setBrk setPhysMemAvail setVmAccounting rlimitAsExceeded rlimitDataExceeded checkBrkDataRlimit
  setFs getSigAction setSigAction setSigAltStack
  setSigMask setSigPending appendTrace stdoutBytes stderrBytes
)
end LinuxOsState

namespace SigAltStack
export AsmCore.SigAltStack (ext ext_iff)
end SigAltStack

/-- Complete Linux AArch64 user-space process state (`CpuState LinuxOsState LinuxVmMeta`). -/
abbrev State := CpuState LinuxOsState LinuxVmMeta

namespace CpuState

/-- Initial program break (`mm->start_brk`). -/
@[inline] def brkStart (s : State) : BitVec 64 := s.os.brkStart

/-- Current program break (`mm->brk`). -/
@[inline] def brk (s : State) : BitVec 64 := s.os.brk

/-- Cooperative local-disk file system and open file-descriptor table. -/
@[inline] def fs (s : State) : FsState := s.os.fs

/-- Observable execution trace. -/
@[inline] def trace (s : State) : List TraceEvent := s.os.trace

/-- Per-signal recorded kernel `k_sigaction` table. -/
@[inline] def sigActions (s : State) : BitVec 32 → SigAction := s.os.sigActions

/-- Per-thread alternate signal stack configuration. -/
@[inline] def sigAltStack (s : State) : SigAltStack := s.os.sigAltStack

/-- Per-thread blocked signal mask. -/
@[inline] def sigMask (s : State) : BitVec 64 := s.os.sigMask

/-- Per-thread pending signal bitset. -/
@[inline] def sigPending (s : State) : BitVec 64 := s.os.sigPending

/-- Remaining dynamic physical `Perm.rw` byte budget. -/
@[inline] def physMemAvail (s : State) : Nat := s.os.physMemAvail

/-- Update the program break (`brk`). -/
def setBrk (s : State) (newBrk : BitVec 64) : State :=
  { s with os := { s.os with brk := newBrk } }

/-- Update the remaining dynamic physical `Perm.rw` byte budget (`physMemAvail`). -/
def setPhysMemAvail (s : State) (n : Nat) : State :=
  { s with os := { s.os with physMemAvail := n } }

/-- Update the local file system and file-descriptor state (`fs`). -/
def setFs (s : State) (newFs : FsState) : State :=
  { s with os := { s.os with fs := newFs } }

/-- Read the recorded kernel signal disposition for signal `sig`. -/
def getSigAction (s : State) (sig : BitVec 32) : SigAction :=
  s.os.sigActions sig

/-- Update the recorded kernel signal disposition for signal `sig`. -/
def setSigAction (s : State) (sig : BitVec 32) (act : SigAction) : State :=
  { s with os := { s.os with sigActions := fun k => if k == sig then act else s.os.sigActions k } }

/-- Update the recorded alternate signal stack (`sigAltStack`). -/
def setSigAltStack (s : State) (sas : SigAltStack) : State :=
  { s with os := { s.os with sigAltStack := sas } }

/-- Update the blocked signal mask (`sigMask`). -/
def setSigMask (s : State) (mask : BitVec 64) : State :=
  { s with os := { s.os with sigMask := mask } }

/-- Update the pending signal bitset (`sigPending`). -/
def setSigPending (s : State) (pending : BitVec 64) : State :=
  { s with os := { s.os with sigPending := pending } }

/-- Append byte-level events to the observable execution trace (`s.trace ++ evs`). -/
def appendTrace (s : State) (evs : List TraceEvent) : State :=
  { s with os := { s.os with trace := s.os.trace ++ evs } }

/-- Extract all bytes written to `stdout` (`fd = 1`) from `s.trace`, in order. -/
def stdoutBytes (s : State) : List (BitVec 8) :=
  s.os.trace.filterMap fun
    | .writeByte .stdout b => some b
    | _ => none

/-- Extract all bytes written to `stderr` (`fd = 2`) from `s.trace`, in order. -/
def stderrBytes (s : State) : List (BitVec 8) :=
  s.os.trace.filterMap fun
    | .writeByte .stderr b => some b
    | _ => none

end CpuState

end Arm64
