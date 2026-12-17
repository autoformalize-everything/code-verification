/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Memory
public import AsmCore.Syscalls.Include.Abi

/-!
# ISA-Agnostic Execution Effect Traces (`AsmCore.Linux.Effects`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems). Imports **only** `AsmCore.Memory` and `AsmCore.Syscalls.Include.Abi`.
- **Purpose**: Shared minimal per-step effect-trace vocabulary (`SyscallEvent`, `Effect`), logical
  user-memory readers (`readLogicalWriteBuf`, `readLogicalCStringAux`, `readLogicalIovecsAux`,
  `readLogicalIovWriteBytes`, `iovTransferEvents`), and trace projections shared simultaneously by
  three properties:
  1. **Constant-time crypto** (`ctEffect?`, `ctTrace?`, `ctEffectEquiv`, `ctTraceEquiv`): fetched
     `pc`, conditional branch outcomes (`.branch`), memory read/write addresses and widths, non-DIT
     data observations (`.nonDit`), variable-latency integer division operands (`.divOp`), modeled
     syscall scalar arguments and dereferenced pointer metadata (`.svcObs`), external syscall
     metadata (with written output byte values erased), and fail-closed `.varTime` for unmodeled
     variable-latency steps.
  2. **Equivalence including external syscalls** (`syscallTrace`): logical per-syscall events
     (`SyscallEvent`) where physical pointers are replaced by pointed-to logical data.
  3. **Memory-access volume bounds** (`memAccessBytes`): total bytes read or written across
     `.memRead` and `.memWrite` events.
-/

set_option autoImplicit false

@[expose] public section

namespace AsmCore

/-! ## 1. Logical External Syscall Events (`SyscallEvent`) -/

/-- Logical record of an externally observable Linux syscall.
    Physical user-space pointers are erased and replaced with logical payloads on a per-syscall
    basis so plain equality `e₁ = e₂` captures logical syscall equivalence:
    - `write` records pointed-to logical bytes (not the buffer address);
    - `read` / `pread64` / `fstat` / `clock_gettime` / `getrandom` record request lengths and
      return values (omitting environment-supplied input data so equal-length reads are equal even
      when input bytes differ);
    - `openat` records the dereferenced pathname string;
    - process-internal syscalls (`brk`, `mmap`, `munmap`, `mprotect`, `mremap`, `madvise`,
      `set_tid_address`, `futex`, `getpid`, `gettid`, `sched_getaffinity`, signal setup) produce
      no external `SyscallEvent`. -/
inductive SyscallEvent where
  | read (fd : BitVec 32) (count : Nat) (ret : BitVec 64)
  | write (fd : BitVec 32) (data : Option (List (BitVec 8))) (ret : BitVec 64)
  | pread64 (fd : BitVec 32) (count : Nat) (pos : BitVec 64) (ret : BitVec 64)
  | openat (dfd : BitVec 32) (path : Option String) (flags mode : BitVec 32) (ret : BitVec 64)
  | close (fd : BitVec 32) (ret : BitVec 64)
  | lseek (fd : BitVec 32) (offset : BitVec 64) (whence : BitVec 32) (ret : BitVec 64)
  | fstat (fd : BitVec 32) (ret : BitVec 64)
  | clockGettime (clkId : BitVec 32) (ret : BitVec 64)
  | getrandom (count : Nat) (flags : BitVec 32) (ret : BitVec 64)
  | exit (code : BitVec 64)
  | signaled (sig : BitVec 7)
  | other (nr : BitVec 64) (ret : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## 2. Minimal Architectural Effect (`Effect`) -/

/-- Minimal effect event emitted by one architectural `Step` transition, shared simultaneously by
    constant-time noninterference (`ctTraceEquiv`), observational syscall equivalence
    (`syscallTrace`), and memory-access volume bounds (`memAccessBytes`). Parameterized by the
    architecture's integer-division width tag `DivW`. -/
inductive Effect (DivW : Type) where
  /-- Instruction fetched at `pc` (records dynamic control flow). -/
  | pc (addr : BitVec 64)
  /-- Conditional branch outcome (`true` = taken, `false` = fallthrough), recorded explicitly so
      a conditional branch targeting the fallthrough address (`pc + 4`) still exposes its condition
      to `ctTraceEquiv`. Ignored by `syscallTrace` and `memAccessBytes`. -/
  | branch (taken : Bool)
  /-- Memory read of `bytes` contiguous bytes at `addr` (CPU load or kernel `copy_from_user`). -/
  | memRead (addr : BitVec 64) (bytes : Nat)
  /-- Memory write of `bytes` contiguous bytes at `addr` (CPU store or kernel `copy_to_user`). -/
  | memWrite (addr : BitVec 64) (bytes : Nat)
  /-- Non-DIT data observation: records data values (source register values, read-modify-write
      destination values, flags, or loaded/stored memory words) accessed without hardware
      data-independent timing guarantees. Retained by `ctTraceEquiv`; ignored by `syscallTrace`
      and `memAccessBytes`. -/
  | nonDit (vals : List (BitVec 64))
  /-- Variable-latency integer division: records division width tag, signedness, and width-masked
      `(rn, rm)` operands so public-operand division compares equal while differing operands or
      opcodes fail `ctTraceEquiv`. Retained by `ctTraceEquiv`; ignored by `syscallTrace` and
      `memAccessBytes`. -/
  | divOp (w : DivW) (signed : Bool) (rn rm : BitVec 64)
  /-- Variable-time / unmodeled-timing execution (floating-point ops, or syscalls whose timing or
      dereferenced inputs are not modeled for constant-time). Scoped strictly to timing:
      `ctTraceEquiv` fails closed (`.varTime` never compares equivalent to any effect, including
      itself), while `syscallTrace` and `memAccessBytes` ignore it. -/
  | varTime
  /-- Constant-time-observable syscall metadata for a modeled syscall: syscall number `nr` plus
      the syscall's actual scalar arguments (and dereferenced pointer metadata where applicable,
      never only an un-dereferenced input pointer). Retained by `ctTraceEquiv`; ignored by
      `syscallTrace` and `memAccessBytes`. -/
  | svcObs (nr : BitVec 64) (vals : List (BitVec 64))
  /-- Externally observable logical Linux syscall event (physical pointers erased). -/
  | syscall (ev : SyscallEvent)
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## 3. Logical User-Memory Readers for Syscall Effects -/

/-- Read a logical write buffer `[buf, buf + min count MAX_RW_COUNT)` from `m`, or `none` if
    outside `vaLimit` or not readable. -/
def readLogicalWriteBuf {V : Type} [VmMeta V] (vaLimit : Nat) (m : Mem V)
    (buf count : BitVec 64) : Option (List (BitVec 8)) :=
  if decide (buf.toNat + count.toNat > vaLimit) then none
  else
    let count' := min count.toNat MAX_RW_COUNT
    if m.canRead buf count' then some (m.readBytes buf count') else none

/-- Read a NUL-terminated pathname string (up to `fuel` bytes) from `m`, or `none` on fault. -/
def readLogicalCStringAux {V : Type} [VmMeta V] (m : Mem V) (ptr : BitVec 64) :
    Nat → List Char → Option String
  | 0, _ => none
  | fuel + 1, acc =>
    if !m.canRead ptr 1 then none
    else
      let b := m.read8 ptr
      if b == 0#8 then some (String.ofList acc.reverse)
      else readLogicalCStringAux m (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc)

/-- Read `n` 16-byte `struct iovec` entries `(base, len)` from `m`. -/
def readLogicalIovecsAux {V : Type} [VmMeta V] (m : Mem V) (vec : BitVec 64) :
    Nat → Option (List (BitVec 64 × BitVec 64))
  | 0 => some []
  | n + 1 =>
    if !m.canRead vec 16 then none
    else
      let base := m.read64 vec
      let len := m.read64 (vec + 8#64)
      if len.slt 0#64 then none
      else (readLogicalIovecsAux m (vec + 16#64) n).map ((base, len) :: ·)

/-- Concatenate the pointed-to bytes of a `writev` iovec array from `m`. -/
def readLogicalIovWriteBytes {V : Type} [VmMeta V] (vaLimit : Nat) (m : Mem V) :
    List (BitVec 64 × BitVec 64) → Option (List (BitVec 8))
  | [] => some []
  | (base, len) :: rest =>
    match readLogicalWriteBuf vaLimit m base len, readLogicalIovWriteBytes vaLimit m rest with
    | some bs, some bss => some (bs ++ bss)
    | _, _ => none

/-- Per-segment kernel memory read/write events for `readv` (`isWrite = true`, kernel writes user
    buffers) or `writev` (`isWrite = false`, kernel reads user buffers) transferring `rem` bytes. -/
def iovTransferEvents {DivW : Type} (isWrite : Bool) :
    List (BitVec 64 × BitVec 64) → Nat → List (Effect DivW)
  | _, 0 => []
  | [], _ => []
  | (base, len) :: rest, rem =>
    let n := min len.toNat rem
    let ev := if n > 0 then [if isWrite then .memWrite base n else .memRead base n] else []
    ev ++ iovTransferEvents isWrite rest (rem - n)

/-! ## 4. Projections: Constant-Time, External Syscalls, & Memory-Access Bounds -/

/-- Constant-time projection of a single `Effect`: returns `none` for `.varTime` execution,
    erases written output byte values in `.syscall (.write ...)`, and retains every `pc`,
    `branch`, `memRead`, `memWrite`, `nonDit`, `divOp`, `svcObs`, and syscall metadata/length. -/
def ctEffect? {DivW : Type} : Effect DivW → Option (Effect DivW)
  | .varTime => none
  | .syscall (.write fd (some bs) ret) =>
      some (.syscall (.write fd (some (List.replicate bs.length 0#8)) ret))
  | e => some e

/-- Constant-time projection of an effect trace: `some tr'` iff every event has known timing
    leakage, and `none` if any event is `.varTime`. -/
def ctTrace? {DivW : Type} (tr : List (Effect DivW)) : Option (List (Effect DivW)) :=
  tr.mapM ctEffect?

/-- Constant-time equivalence of two single effects (a partial equivalence relation):
    `.varTime` never compares equivalent to any effect, including itself. -/
def ctEffectEquiv {DivW : Type} (e₁ e₂ : Effect DivW) : Prop :=
  ∃ e, ctEffect? e₁ = some e ∧ ctEffect? e₂ = some e

/-- Constant-time equivalence of two effect traces (a partial equivalence relation):
    both traces have zero `.varTime` events (`ctTrace? = some _`) and identical projections.
    Any trace containing `.varTime` is unrelated to every trace, including itself. -/
def ctTraceEquiv {DivW : Type} (tr₁ tr₂ : List (Effect DivW)) : Prop :=
  ∃ t, ctTrace? tr₁ = some t ∧ ctTrace? tr₂ = some t

/-- Logical external syscall trace projected from `tr`. -/
def syscallTrace {DivW : Type} (tr : List (Effect DivW)) : List SyscallEvent :=
  tr.filterMap fun
    | .syscall ev => some ev
    | _ => none

/-- Total bytes read or written across `.memRead` and `.memWrite` events in `tr`. -/
def memAccessBytes {DivW : Type} (tr : List (Effect DivW)) : Nat :=
  tr.foldl (fun acc e => match e with | .memRead _ n | .memWrite _ n => acc + n | _ => acc) 0

end AsmCore

end
