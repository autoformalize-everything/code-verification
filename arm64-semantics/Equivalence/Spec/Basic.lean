/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

/-!
# `Equivalence.Spec.Basic`: Trusted Equivalence Vocabulary

- **Layer / Role**: `Equivalence` trusted specification (`Role::Spec`, `case-studies-tcb`, `0`
  theorems). Imports **only** `Arm64.Trusted.Process` — zero separation logic, zero `ProofLib`,
  and zero linker-placement models in the Trusted Computing Base.
- **Purpose**: `FnEquivSyms elfA elfB symA symB io stackA stackB` (and single-symbol
  `FnEquiv elfA elfB sym io stackA stackB`) asserts that exported functions in two static AArch64
  `ET_EXEC` ELF64 binaries `elfA` and `elfB` are observationally equivalent under
  `Arm64.Process.Program.pureMem`:
  1. Both `elfA` and `elfB` parse via `ElfImage.parse` and define `STT_FUNC` symbols `symA` and
     `symB` respectively.
  2. Started from any well-formed AAPCS64 entry states (`FnEntry`) holding the same input buffers,
     input scalar GPRs, and input SIMD/FP registers (`AgreeIn`), both runs reach their first return
     to the caller (`StepsUntil Program.pureMem (SubroutineStop s)` ending in `Returned`) with equal
     output and in-out buffer bytes, equal observed GPR and SIMD/FP result registers, equal
     observable trace extensions, every read-only input buffer unchanged, and callee-saved
     registers, `TPIDR_EL0`, the permission map, and every byte outside the function's footprint
     unchanged (`Unchanged`).
- **Interface**: A function's signature is described by `FnIO`: its GPR argument registers with
  their `ArgKind`s (`inBuf`, `outBuf`, `inOutBuf`, `inBufLen`, `inScalar`), its SIMD/FP input
  registers (`fArgs`), and its observed GPR (`ret`) and SIMD/FP (`fRet`) result registers with bit
  widths. Its footprint (`FnIO.regions`) is its stack frame `[sp - stack, sp)`, its argument
  buffers, and any writable (`Perm.rw`) `PT_LOAD` segments of the ELF image.
- **Not here**: Adequacy lemmas and AtomSep bridges live in untrusted `Equivalence/Proofs/`.
-/

set_option autoImplicit false

@[expose] public section

namespace Equivalence

open Arm64 Arm64.Process

/-! ## AAPCS64 Entry, Return, & ELF Loading Predicates -/

/-- Address `a` lies inside the half-open byte interval `[base, base + len)` (wrapping-aware via
    modular distance `(a - base).toNat < len`). -/
def InRegion (base : BitVec 64) (len : Nat) (a : BitVec 64) : Prop :=
  (a - base).toNat < len

/-- Standard AAPCS64 subroutine entry invariant: the machine is `.Running` at `entry` with a
    16-byte-aligned stack pointer (`s.spAligned = true`). -/
def AapcsEntry (s : State) (entry : BitVec 64) : Prop :=
  s.pc = entry ∧ s.status = .Running ∧ s.spAligned = true

/-- Canonical 48-bit user virtual-address mapping invariant: every mapped byte in `m` lies
    strictly below `USER_VA_LIMIT` (`2 ^ 48`). -/
def UserVaMapped (m : Memory) : Prop :=
  ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < USER_VA_LIMIT

/-- Per-thread signal-mask invariant across `.Running` states: every pending signal bit is
    blocked in `s.sigMask`, and at most `SIGABRT_MASK` (`0x20#64`) is ever pending. -/
def SigStateInv (s : State) : Prop :=
  (s.sigPending &&& ~~~s.sigMask) = 0#64 ∧
  (s.sigPending &&& ~~~SIGABRT_MASK) = 0#64

/-- User-space entry well-formedness for AArch64 Linux execution under `Program.pureMem`. -/
def WellFormedEntry (s : State) : Prop :=
  UserVaMapped s.mem ∧ SigStateInv s

/-- Snapshot of the 8 AAPCS64 callee-saved SIMD registers (`D8..D15`, low 64 bits of `V8..V15`). -/
def calleeSavedVRegs (s : State) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  ((s.vregs.read 8#5).truncate 64,  (s.vregs.read 9#5).truncate 64,
   (s.vregs.read 10#5).truncate 64, (s.vregs.read 11#5).truncate 64,
   (s.vregs.read 12#5).truncate 64, (s.vregs.read 13#5).truncate 64,
   (s.vregs.read 14#5).truncate 64, (s.vregs.read 15#5).truncate 64)

/-- AAPCS64 callee-saved registers (`X19..X28`, `X29`/`fp`, `sp`, and low 64 bits `D8..D15` of
    `V8..V15`) have identical values in `s0` and `sf`. -/
def CalleeSavedPreserved (s0 sf : State) : Prop :=
  sf.readReg64 (.gpr 19#5) = s0.readReg64 (.gpr 19#5) ∧
  sf.readReg64 (.gpr 20#5) = s0.readReg64 (.gpr 20#5) ∧
  sf.readReg64 (.gpr 21#5) = s0.readReg64 (.gpr 21#5) ∧
  sf.readReg64 (.gpr 22#5) = s0.readReg64 (.gpr 22#5) ∧
  sf.readReg64 (.gpr 23#5) = s0.readReg64 (.gpr 23#5) ∧
  sf.readReg64 (.gpr 24#5) = s0.readReg64 (.gpr 24#5) ∧
  sf.readReg64 (.gpr 25#5) = s0.readReg64 (.gpr 25#5) ∧
  sf.readReg64 (.gpr 26#5) = s0.readReg64 (.gpr 26#5) ∧
  sf.readReg64 (.gpr 27#5) = s0.readReg64 (.gpr 27#5) ∧
  sf.readReg64 (.gpr 28#5) = s0.readReg64 (.gpr 28#5) ∧
  sf.readReg64 Reg.fp = s0.readReg64 Reg.fp ∧
  sf.sp = s0.sp ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0

/-- The machine has returned to the caller of entry state `s0`: `pc` equals `s0.readReg64 Reg.lr`,
    the stack pointer `sp` is restored to `s0.sp`, and `status = .Running`. -/
def Returned (s0 s : State) : Prop :=
  s.pc = s0.readReg64 Reg.lr ∧ s.sp = s0.sp ∧ s.status = .Running

/-- Terminal stopping condition for a subroutine entered at `s0`. -/
def SubroutineStop (s0 s : State) : Prop :=
  Returned s0 s ∨ s.status = .Panicked ∨ (∃ code, s.status = .Exited code) ∨ s.status = .OutOfMemory

/-- Every read-execute (`Perm.rx`) and read-only (`Perm.ro`) `PT_LOAD` segment of `img` is mapped
    in memory `m` with matching permissions, `isLazyFree = false`, and exact bytes. -/
def ElfCodeLoaded (img : ElfImage) (m : Memory) : Prop :=
  ∀ reg ∈ img.segments, reg.perm = Perm.rx ∨ reg.perm = Perm.ro →
    ∀ i : Nat, (hi : i < reg.bytes.length) →
      let a := reg.start + BitVec.ofNat 64 i
      m.perm a = some reg.perm ∧ m.isLazyFree a = false ∧ m.read8 a = reg.bytes[i]'hi

/-- Every writable (`Perm.rw`) `PT_LOAD` segment of `img` is mapped in memory `m` with `Perm.rw`,
    `isLazyFree = false`, and its initial bytes. -/
def ElfWritableLoaded (img : ElfImage) (m : Memory) : Prop :=
  ∀ reg ∈ img.segments, reg.perm = Perm.rw →
    ∀ i : Nat, (hi : i < reg.bytes.length) →
      let a := reg.start + BitVec.ofNat 64 i
      m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧ m.read8 a = reg.bytes[i]'hi

/-- Look up the virtual address of defined `STT_FUNC` symbol `sym` in a parsed `ElfImage`. -/
def findSymbolAddr? (img : ElfImage) (sym : String) : Option (BitVec 64) :=
  (img.symbols.find? fun p => p.1 == sym).map Prod.snd

/-! ## Function Interface & Observational Equivalence (`FnEquiv`) -/

/-- How a function uses a general-purpose argument register:
    - `inBuf n`: pointer to an `n`-byte read-only buffer (compared at entry, unchanged at return);
    - `outBuf n`: pointer to an `n`-byte output buffer (compared at return);
    - `inOutBuf n`: pointer to an `n`-byte in-place buffer (compared at both entry and return);
    - `inBufLen len`: pointer to a read-only buffer whose byte length is the entry value of
      register `len` (e.g. a `(ptr, len)` slice; a zero length allows any pointer, including null);
    - `inScalar w`: scalar value passed directly in the low `w` bits of the register (compared at
      entry, not a memory pointer). -/
inductive ArgKind where
  | inBuf (n : Nat)
  | outBuf (n : Nat)
  | inOutBuf (n : Nat)
  | inBufLen (len : Reg)
  | inScalar (w : Nat)

/-- Byte length of an argument buffer of kind `k` in entry state `s` (`0` for `inScalar`). -/
def ArgKind.size (s : State) : ArgKind → Nat
  | .inBuf n | .outBuf n | .inOutBuf n => n
  | .inBufLen len => (s.readReg64 len).toNat
  | .inScalar _ => 0

/-- Whether an argument of kind `k` is an input buffer (its initial bytes are compared by
    `AgreeIn`). -/
def ArgKind.isIn : ArgKind → Bool
  | .inBuf _ | .inOutBuf _ | .inBufLen _ => true
  | .outBuf _ | .inScalar _ => false

/-- Whether an argument of kind `k` is an output buffer (its final bytes are compared at
    return). -/
def ArgKind.isOut : ArgKind → Bool
  | .outBuf _ | .inOutBuf _ => true
  | .inBuf _ | .inBufLen _ | .inScalar _ => false

/-- Whether an argument of kind `k` is a read-only input buffer (its bytes must remain unchanged
    at return). -/
def ArgKind.isReadOnly : ArgKind → Bool
  | .inBuf _ | .inBufLen _ => true
  | .outBuf _ | .inOutBuf _ | .inScalar _ => false

/-- Entry-state well-formedness of an argument of kind `k`, as guaranteed by the caller's source
    language: an `inBufLen` length is below `2^63` (a Rust slice's `isize::MAX` bound). Fixed-size
    and scalar kinds impose nothing. -/
def ArgKind.ok (s : State) : ArgKind → Prop
  | .inBuf _ | .outBuf _ | .inOutBuf _ | .inScalar _ => True
  | .inBufLen len => (s.readReg64 len).toNat < 2 ^ 63

/-- The signature of a function:
    - `args`: GPR argument registers with their kinds (`inBuf`, `outBuf`, `inOutBuf`, `inBufLen`,
      `inScalar`); registers in `args` must be distinct;
    - `fArgs`: SIMD/FP input registers `(v, w)` (`V0..V31`, low `w` bits compared at entry, e.g.
      `(0#5, 64)` for `D0` / `f64`);
    - `ret`: observed GPR result registers `(r, w)` with bit width `w` (e.g. `(x0, 8)` for a
      `bool` or `u8` result, whose upper bits AAPCS64 leaves unspecified);
    - `fRet`: observed SIMD/FP result registers `(v, w)` with bit width `w` (e.g. `(0#5, 64)` for
      an `f64` result in `D0`). -/
structure FnIO where
  args  : List (Reg × ArgKind)
  fArgs : List (BitVec 5 × Nat) := []
  ret   : List (Reg × Nat) := []
  fRet  : List (BitVec 5 × Nat) := []

/-- The writable footprint regions `(base, length)` a call of a function of `img` with interface
    `io` entered in state `s` with stack budget `stack` may touch: the stack frame
    `[s.sp - stack, s.sp)`, each argument buffer, and any writable (`Perm.rw`) `PT_LOAD` segments
    of `img`. -/
def FnIO.regions (io : FnIO) (img : ElfImage) (stack : Nat) (s : State) :
    List (BitVec 64 × Nat) :=
  (s.sp - BitVec.ofNat 64 stack, stack) ::
    io.args.map (fun (r, k) => (s.readReg64 r, k.size s)) ++
    (img.segments.filter fun reg => reg.perm == Perm.rw).map fun reg =>
      (reg.start, reg.bytes.length)

/-- `s` is a well-formed AAPCS64 entry state of the function at `entry` in parsed ELF image `img`,
    with interface `io` and stack budget `stack`: all `.rx` and `.ro` segments of `img` are loaded
    (`ElfCodeLoaded`), all `.rw` segments hold their initial bytes (`ElfWritableLoaded`), the `.rx`
    segments of `img` are the only executable memory, the return address is not executable, the
    stack frame and argument buffers are writable and not lazily freed, each argument is well formed
    (`ArgKind.ok`), each nonempty argument buffer has a non-null pointer (Rust reference/slice
    validity: non-null when nonempty), and all footprint regions are pairwise disjoint and do not
    wrap around the 64-bit address space. -/
structure FnEntry (img : ElfImage) (entry : BitVec 64) (io : FnIO)
    (stack : Nat) (s : State) : Prop where
  aapcs : AapcsEntry s entry
  wellFormed : WellFormedEntry s
  code : ElfCodeLoaded img s.mem
  writable : ElfWritableLoaded img s.mem
  execOnly : ∀ a, (s.mem.perm a).x = true →
    ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a
  lrNoExec : s.mem.canExec (s.readReg64 Reg.lr) 4 = false
  rw : ∀ a, (InRegion (s.sp - BitVec.ofNat 64 stack) stack a ∨
      ∃ r k, (r, k) ∈ io.args ∧ InRegion (s.readReg64 r) (k.size s) a) →
    s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false
  argsOk : ∀ r k, (r, k) ∈ io.args → k.ok s
  nonNull : ∀ r k, (r, k) ∈ io.args → k.size s ≠ 0 → s.readReg64 r ≠ 0
  noWrap : ∀ p ∈ io.regions img stack s, p.1.toNat + p.2 < 2 ^ 64
  disjoint : (io.regions img stack s).Pairwise fun p q =>
    ∀ a, InRegion p.1 p.2 a → InRegion q.1 q.2 a → False

/-- Entry states `sA` and `sB` hold the same inputs of `io`:
    - equal bytes in each input or in-out buffer (read at each state's own pointer, including equal
      lengths for `inBufLen`);
    - equal low `w` bits for each `inScalar w` GPR argument;
    - equal low `w` bits for each `(v, w)` SIMD/FP input register in `io.fArgs`. -/
def AgreeIn (io : FnIO) (sA sB : State) : Prop :=
  (∀ r k, (r, k) ∈ io.args → k.isIn →
    sA.mem.readBytes (sA.readReg64 r) (k.size sA) = sB.mem.readBytes (sB.readReg64 r) (k.size sB)) ∧
  (∀ r w, (r, .inScalar w) ∈ io.args →
    (sA.readReg64 r).setWidth w = (sB.readReg64 r).setWidth w) ∧
  (∀ v w, (v, w) ∈ io.fArgs →
    (sA.vregs.read v).setWidth w = (sB.vregs.read v).setWidth w)

/-- From entry state `s` to return state `s'`: callee-saved registers (`X19..X29`, `sp`,
    `D8..D15`), `TPIDR_EL0`, and the permission map are preserved, and every byte outside the
    regions `fp` that is writable and not lazily freed, or frozen (read-only or executable), keeps
    its contents. Deliberately not compared: caller-saved registers, the upper 64 bits of
    `V8`–`V15`, `FPSR` (e.g. the sticky `QC` flag, which scalar and SIMD code may set differently),
    and the bytes of the writable footprint regions `fp`. -/
def Unchanged (s s' : State) (fp : List (BitVec 64 × Nat)) : Prop :=
  CalleeSavedPreserved s s' ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.mem.perm = s.mem.perm ∧
  ∀ a, (∀ p ∈ fp, ¬ InRegion p.1 p.2 a) →
    (s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false) ∨ s.mem.Frozen a →
    s'.mem.read8 a = s.mem.read8 a

/-- Function `symA` of static ELF64 binary `elfA` (stack budget `stackA`) and function `symB` of
    `elfB` (stack budget `stackB`) are observationally equivalent on interface `io` under
    `Program.pureMem`: both binaries parse via `ElfImage.parse` and define their respective
    symbols, and for all well-formed entry states (`FnEntry`) holding the same inputs (`AgreeIn`),
    both runs reach their first return to the caller (`StepsUntil Program.pureMem
    (SubroutineStop s)` ending in `Returned`), with equal output and in-out buffer bytes, every
    read-only input buffer unchanged, equal observed GPR (`ret`) and SIMD/FP (`fRet`) result
    registers, equal trace extensions, and `Unchanged` outside their footprints. Scope: a single
    call from each binary's initial writable segment state; argument buffers are pairwise disjoint
    and in writable memory (aliased buffers are not covered); final writable-segment bytes are not
    compared. -/
def FnEquivSyms (elfA elfB : List (BitVec 8)) (symA symB : String) (io : FnIO)
    (stackA stackB : Nat) : Prop :=
  ∃ imgA entryA imgB entryB,
    ElfImage.parse elfA = .ok imgA ∧ findSymbolAddr? imgA symA = some entryA ∧
    ElfImage.parse elfB = .ok imgB ∧ findSymbolAddr? imgB symB = some entryB ∧
    ∀ (sA sB : State),
      FnEntry imgA entryA io stackA sA →
      FnEntry imgB entryB io stackB sB →
      AgreeIn io sA sB →
      ∃ sA' sB',
        StepsUntil Program.pureMem (SubroutineStop sA) sA sA' ∧ Returned sA sA' ∧
        StepsUntil Program.pureMem (SubroutineStop sB) sB sB' ∧ Returned sB sB' ∧
        (∀ r k, (r, k) ∈ io.args → k.isOut →
          sA'.mem.readBytes (sA.readReg64 r) (k.size sA) =
            sB'.mem.readBytes (sB.readReg64 r) (k.size sB)) ∧
        (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
          sA'.mem.readBytes (sA.readReg64 r) (k.size sA) =
            sA.mem.readBytes (sA.readReg64 r) (k.size sA) ∧
          sB'.mem.readBytes (sB.readReg64 r) (k.size sB) =
            sB.mem.readBytes (sB.readReg64 r) (k.size sB)) ∧
        (∀ r w, (r, w) ∈ io.ret → (sA'.readReg64 r).setWidth w = (sB'.readReg64 r).setWidth w) ∧
        (∀ v w, (v, w) ∈ io.fRet → (sA'.vregs.read v).setWidth w = (sB'.vregs.read v).setWidth w) ∧
        sA'.trace.drop sA.trace.length = sB'.trace.drop sB.trace.length ∧
        Unchanged sA sA' (io.regions imgA stackA sA) ∧
        Unchanged sB sB' (io.regions imgB stackB sB)

/-- Single-symbol specialization of `FnEquivSyms` when both binaries export the same symbol
    `sym`. -/
abbrev FnEquiv (elfA elfB : List (BitVec 8)) (sym : String) (io : FnIO)
    (stackA stackB : Nat) : Prop :=
  FnEquivSyms elfA elfB sym sym io stackA stackB

end Equivalence

end
