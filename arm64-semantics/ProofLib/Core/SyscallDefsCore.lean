/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import AsmCore.Process.Elf64
public import AsmCore.Pure.Bytes
public import AsmCore.Syscalls.Kernel.Signal
public import AsmCore.Syscalls.Mm.Mmap
public import AsmCore.Syscalls.Mm.Madvise
public import ProofLib.Pure.Bytes

/-!
# Architecture-Neutral Syscall Payload, Alignment, & VA-Slot Helpers (`ProofLib.Core.SyscallDefsCore`)

- **Layer / Role**: Untrusted pure helper library (`ProofLib:Proof`, zero ISA-specific or `Iris`
  imports).
- **Purpose**: Architecture-neutral byte-buffer transformations, validity predicates,
  `pageAlignUp` arithmetic lemmas, `madvise` hint classifiers, `VaGranularity` / `vmaTokenSlotCost`,
  and initial file-descriptor helpers shared across ISA separation-logic models.
-/

set_option autoImplicit false

public section

namespace AtomSep

open AsmCore

/-! ## 1. `SYS_ppoll` Standard-Descriptor Payload Helpers -/

/-- Clear the 2-byte `revents` field (`+6..+8`) to `0#16` in each 8-byte `struct pollfd` entry of
    `bs`, matching `evalPpollEntries` on open `.stdio` / `.localFile` descriptors `{0, 1, 2}`. -/
@[expose] def ppollClearRevents : List (BitVec 8) → List (BitVec 8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: _ :: _ :: rest =>
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: 0#8 :: 0#8 :: ppollClearRevents rest
  | bs => bs

@[simp] theorem length_ppollClearRevents (bs : List (BitVec 8)) :
    (ppollClearRevents bs).length = bs.length := by
  induction bs using ppollClearRevents.induct with
  | case1 b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    simp [ppollClearRevents, ih]
  | case2 bs _ =>
    simp [ppollClearRevents]

/-- Validity of an `nfds`-entry `struct pollfd` buffer probing standard descriptors `{0, 1, 2}`
    with `events = 0`. -/
@[expose] def ValidPpollStdioBuf (nfds : Nat) (bs : List (BitVec 8)) : Prop :=
  bs.length = nfds * 8 ∧
  ∀ i < nfds,
    (word32OfBytesLE bs (i * 8) = 0#32 ∨
     word32OfBytesLE bs (i * 8) = 1#32 ∨
     word32OfBytesLE bs (i * 8) = 2#32) ∧
    word16OfBytesLE bs (i * 8 + 4) = 0#16

/-! ## 2. `SYS_rt_sigaction` & `SYS_sigaltstack` Payload Helpers -/

@[simp] theorem length_sigAction_toBytes (sa : SigAction) :
    (SigAction.toBytes sa).length = 32 := by
  simp [SigAction.toBytes, leBytes64]

@[simp] theorem length_sigAltStack_toBytes (sas : SigAltStack) (sp : BitVec 64) :
    (sas.toBytes sp).length = 24 := by
  simp [SigAltStack.toBytes, leBytes64, leBytes32]

/-- Validity of a changeable `rt_sigaction` update (`1 ≤ signum ≤ 64`, not `SIGKILL`/`SIGSTOP`,
    and handler in `{SIG_DFL, SIG_IGN}` unless `signum ∈ {SIGSEGV, SIGBUS}`). -/
@[expose] def ValidRtSigactionSet (signum : BitVec 32) (actBs : List (BitVec 8)) : Prop :=
  actBs.length = 32 ∧
  signum.sle 0#32 = false ∧
  signum.toNat ≤ 64 ∧
  signum ≠ LINUX_SIGKILL ∧
  signum ≠ LINUX_SIGSTOP ∧
  (word64OfBytesLE actBs 0 = SIG_DFL ∨
   word64OfBytesLE actBs 0 = SIG_IGN ∨
   signum = LINUX_SIGSEGV ∨
   signum = LINUX_SIGBUS)

/-- Update recorded kernel signal dispositions `acts` at `sig` with `newAct` (matching `setSigAction`). -/
@[expose] def updateSigActions (acts : BitVec 32 → SigAction) (sig : BitVec 32) (newAct : SigAction) :
    BitVec 32 → SigAction :=
  fun k => if k == sig then newAct else acts k

@[simp] theorem updateSigActions_self (acts : BitVec 32 → SigAction) (sig : BitVec 32)
    (newAct : SigAction) :
    updateSigActions acts sig newAct sig = newAct := by
  simp [updateSigActions]

@[simp] theorem updateSigActions_ne (acts : BitVec 32 → SigAction) {sig k : BitVec 32}
    (newAct : SigAction) (hne : k ≠ sig) :
    updateSigActions acts sig newAct k = acts k := by
  simp [updateSigActions, beq_false_of_ne hne]

/-- Updated `sigPending` bitmask recorded by `execRtSigaction` for a valid non-null 32-byte
    `struct k_sigaction` buffer `actBs` at `signum`: clears `SIGABRT_MASK` when installing
    `SIG_IGN` on `SIGABRT`. -/
@[expose] def evalRtSigactionPending (signum : BitVec 32) (pend : BitVec 64) (actBs : List (BitVec 8)) :
    BitVec 64 :=
  if signum == LINUX_SIGABRT && word64OfBytesLE actBs 0 == SIG_IGN then
    pend &&& ~~~SIGABRT_MASK
  else
    pend

/-- Kernel `SigAction` recorded by `execRtSigaction` from a 32-byte `struct k_sigaction` buffer
    `actBs` under architecture `uapiSaFlags` mask. -/
@[expose] def evalRtSigactionUpdateAbi (uapiSaFlags : BitVec 64) (actBs : List (BitVec 8)) : SigAction :=
  { handler  := word64OfBytesLE actBs 0
    flags    := word64OfBytesLE actBs 8 &&& uapiSaFlags
    restorer := word64OfBytesLE actBs 16
    mask     := word64OfBytesLE actBs 24 &&& ~~~SIG_UNBLOCKABLE_MASK }

/-- Validity of a non-null 24-byte `stack_t` update buffer `ussBs` against current `(sas, sp)`
    under architecture `minSigStkSz` threshold (`abi.minSigStkSz.toNat`). -/
@[expose] def ValidSigAltStackSetAbi (minSigStkSz : Nat) (sas : SigAltStack) (sp : BitVec 64)
    (ussBs : List (BitVec 8)) : Prop :=
  ussBs.length = 24 ∧
  sas.onSigStack sp = false ∧
  let ssSp    := word64OfBytesLE ussBs 0
  let ssFlags := word32OfBytesLE ussBs 8
  let ssSize  := word64OfBytesLE ussBs 16
  let ssMode  := ssFlags &&& ~~~SS_AUTODISARM
  ssMode = SS_DISABLE ∨
  ((ssMode = SS_ONSTACK ∨ ssMode = 0#32) ∧
   (minSigStkSz ≤ ssSize.toNat ∨ sas = { sp := ssSp, size := ssSize, ssFlags }))

@[simp] theorem evalRtSigactionPending_zero (signum : BitVec 32) (actBs : List (BitVec 8)) :
    evalRtSigactionPending signum 0#64 actBs = 0#64 := by
  unfold evalRtSigactionPending
  split <;> simp

theorem evalRtSigactionPending_eq_of_no_abrt_ign {signum : BitVec 32} {pend : BitVec 64}
    {actBs : List (BitVec 8)}
    (_hsig_pos : signum.sle 0#32 = false)
    (_hsig_le : signum.toNat ≤ 64)
    (_hpend : pend &&& ~~~SIGABRT_MASK = 0#64)
    (hnoflush : signum ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN) :
    evalRtSigactionPending signum pend actBs = pend := by
  unfold evalRtSigactionPending
  rcases hnoflush with hne_abrt | hne_ign
  · simp [beq_eq_false_iff_ne.mpr hne_abrt]
  · simp [beq_eq_false_iff_ne.mpr hne_ign]

/-- Validity of `how` (`SIG_BLOCK = 0`, `SIG_UNBLOCK = 1`, `SIG_SETMASK = 2`) in `rt_sigprocmask`. -/
@[expose] def ValidRtSigprocmaskHow (how : BitVec 32) : Prop :=
  how = 0#32 ∨ how = 1#32 ∨ how = 2#32

/-- Updated `sigMask` recorded by `execRtSigprocmask` for a valid non-null 8-byte `sigset_t`
    buffer `setBs` under `how ∈ {0 (SIG_BLOCK), 1 (SIG_UNBLOCK), 2 (SIG_SETMASK)}`. -/
@[expose] def evalRtSigprocmaskUpdate (how : BitVec 32) (mask : BitVec 64) (setBs : List (BitVec 8)) :
    BitVec 64 :=
  let m := word64OfBytesLE setBs 0
  (if how == 0#32 then mask ||| m
   else if how == 1#32 then mask &&& ~~~m
   else m) &&& ~~~SIG_UNBLOCKABLE_MASK

@[simp] theorem evalRtSigprocmaskUpdate_block (mask : BitVec 64) (setBs : List (BitVec 8)) :
    evalRtSigprocmaskUpdate 0#32 mask setBs =
      (mask ||| word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

@[simp] theorem evalRtSigprocmaskUpdate_unblock (mask : BitVec 64) (setBs : List (BitVec 8)) :
    evalRtSigprocmaskUpdate 1#32 mask setBs =
      (mask &&& ~~~word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

@[simp] theorem evalRtSigprocmaskUpdate_setmask (mask : BitVec 64) (setBs : List (BitVec 8)) :
    evalRtSigprocmaskUpdate 2#32 mask setBs =
      word64OfBytesLE setBs 0 &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

/-- Updated `SigAltStack` recorded by `execSigaltstack` for a valid non-null 24-byte `ussBs`. -/
@[expose] def evalSigAltStackUpdate (ussBs : List (BitVec 8)) : SigAltStack :=
  let ssSp    := word64OfBytesLE ussBs 0
  let ssFlags := word32OfBytesLE ussBs 8
  let ssSize  := word64OfBytesLE ussBs 16
  if (ssFlags &&& ~~~SS_AUTODISARM) == SS_DISABLE then
    { sp := 0#64, size := 0#64, ssFlags }
  else
    { sp := ssSp, size := ssSize, ssFlags }

/-! ## 3. `pageAlignUp` Arithmetic Helpers -/

theorem pageAlignUp_mod (n : Nat) : pageAlignUp n % PAGE_SIZE = 0 := by
  unfold pageAlignUp PAGE_SIZE
  omega

theorem le_pageAlignUp (n : Nat) : n ≤ pageAlignUp n := by
  unfold pageAlignUp PAGE_SIZE
  omega

theorem pageAlignUp_pos {n : Nat} (h : 0 < n) : 0 < pageAlignUp n := by
  have hle := le_pageAlignUp n
  omega

theorem pageAlignUp_mono {m n : Nat} (h : m ≤ n) : pageAlignUp m ≤ pageAlignUp n := by
  unfold pageAlignUp PAGE_SIZE
  omega

theorem pageAlignUp_eq_self {n : Nat} (h : n % PAGE_SIZE = 0) : pageAlignUp n = n := by
  unfold pageAlignUp PAGE_SIZE at *
  omega

@[simp] theorem pageAlignUp_zero : pageAlignUp 0 = 0 := rfl

/-! ## 3b. `SYS_madvise` Validation & Behavioral / THP / Coredump / Fork Hint Predicates -/

/-- Whether `advice` (a 64-bit sign-extended `int behavior`) passes Linux `7.3`'s upfront
    `madvise_behavior_valid` check (`0..4`, `8..25`, `100..103`; `mm/madvise.c:1527-1568`). -/
@[expose] def isMadviseBehaviorValid (advice : BitVec 64) : Bool :=
  BitVec.ult advice 5#64 ||
  (!BitVec.ult advice 8#64 && BitVec.ult advice 26#64) ||
  (!BitVec.ult advice 100#64 && BitVec.ult advice 104#64)

@[simp] theorem isMadviseBehaviorValid_dontneed : isMadviseBehaviorValid MADV_DONTNEED = true := rfl
@[simp] theorem isMadviseBehaviorValid_free : isMadviseBehaviorValid MADV_FREE = true := rfl
@[simp] theorem isMadviseBehaviorValid_wipeonfork : isMadviseBehaviorValid MADV_WIPEONFORK = true := rfl

/-- Whether `advice` is one of the behavioral, transparent-hugepage, coredump, or fork-inheritance
    `madvise` hints modeled as an intra-process memory-preserving no-op on mapped non-frozen ranges
    in `execMadvise` (`MADV_NORMAL = 0`, `MADV_RANDOM = 1`, `MADV_SEQUENTIAL = 2`,
    `MADV_WILLNEED = 3`, `MADV_HUGEPAGE = 14`, `MADV_NOHUGEPAGE = 15`, `MADV_DONTDUMP = 16`,
    `MADV_DODUMP = 17`, `MADV_KEEPONFORK = 19`). -/
@[expose] def isMadviseNoopHint (advice : BitVec 64) : Bool :=
  advice == MADV_NORMAL || advice == MADV_RANDOM || advice == MADV_SEQUENTIAL ||
  advice == MADV_WILLNEED || advice == MADV_HUGEPAGE || advice == MADV_NOHUGEPAGE ||
  advice == MADV_DONTDUMP || advice == MADV_DODUMP || advice == MADV_KEEPONFORK

@[simp] theorem isMadviseNoopHint_normal : isMadviseNoopHint MADV_NORMAL = true := rfl
@[simp] theorem isMadviseNoopHint_random : isMadviseNoopHint MADV_RANDOM = true := rfl
@[simp] theorem isMadviseNoopHint_sequential : isMadviseNoopHint MADV_SEQUENTIAL = true := rfl
@[simp] theorem isMadviseNoopHint_willneed : isMadviseNoopHint MADV_WILLNEED = true := rfl
@[simp] theorem isMadviseNoopHint_hugepage : isMadviseNoopHint MADV_HUGEPAGE = true := rfl
@[simp] theorem isMadviseNoopHint_nohugepage : isMadviseNoopHint MADV_NOHUGEPAGE = true := rfl
@[simp] theorem isMadviseNoopHint_dontdump : isMadviseNoopHint MADV_DONTDUMP = true := rfl
@[simp] theorem isMadviseNoopHint_dodump : isMadviseNoopHint MADV_DODUMP = true := rfl
@[simp] theorem isMadviseNoopHint_keeponfork : isMadviseNoopHint MADV_KEEPONFORK = true := rfl

theorem isMadviseBehaviorValid_of_isMadviseNoopHint {advice : BitVec 64}
    (h : isMadviseNoopHint advice = true) :
    isMadviseBehaviorValid advice = true := by
  unfold isMadviseNoopHint at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

theorem isMadviseNoopHint_ne_dontneed_free_wipe {advice : BitVec 64}
    (h : isMadviseNoopHint advice = true) :
    (advice == MADV_DONTNEED) = false ∧
    (advice == MADV_FREE) = false ∧
    (advice == MADV_WIPEONFORK) = false := by
  unfold isMadviseNoopHint at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

theorem isMadviseNoopHint_ne_dontneed_free {advice : BitVec 64}
    (h : isMadviseNoopHint advice = true) :
    (advice == MADV_DONTNEED) = false ∧ (advice == MADV_FREE) = false :=
  let ⟨h1, h2, _⟩ := isMadviseNoopHint_ne_dontneed_free_wipe h
  ⟨h1, h2⟩

/-! ## 4. Virtual-Address Slot Granularity (`VaGranularity`) -/

/-- Granularity of unmapped virtual-address slot credits (`vaSlotsAt` / `vmaTokenAt`):
    - `gib64` (default): `64 GiB` (`2 ^ 36` B) slots across `4094` user VA windows (`3998` initial
      supply at `execve`), supporting individual `mmap`s up to `64 GiB`.
    - `gib2`: `2 GiB` (`2 ^ 31` B) slots across `131068` user VA windows (`130800` initial supply at
      `execve`), supporting `≥ 65400` simultaneous VMAs of size `≤ 2 GiB`.
    - `gib1`: `1 GiB` (`2 ^ 30` B) slots across `262140` user VA windows (`261600` initial supply at
      `execve`), supporting `≥ 130800` simultaneous VMAs of size `≤ 1 GiB + 128 KiB`.
    - `mib512`: `512 MiB` (`2 ^ 29` B) slots across `524284` user VA windows (`523200` initial
      supply at `execve`), supporting `≥ 261600` simultaneous VMAs of size `≤ 512 MiB`.
    - `mib256`: `256 MiB` (`2 ^ 28` B) slots across `1048572` user VA windows (`1046400` initial
      supply at `execve`), supporting `≥ 523200` simultaneous VMAs of size `≤ 256 MiB`.
    - `mib64`: `64 MiB` (`2 ^ 26` B) slots across `4194300` user VA windows (`4190000` initial
      supply at `execve`), supporting `≥ 2095000` simultaneous VMAs of size `≤ 64 MiB`. -/
inductive VaGranularity where
  | gib64
  | gib2
  | gib1
  | mib512
  | mib256
  | mib64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace VaGranularity

/-- Size in bytes of a single virtual-address slot. -/
@[expose] def slotBytes : VaGranularity → Nat
  | .gib64  => 2 ^ 36
  | .gib2   => 2 ^ 31
  | .gib1   => 2 ^ 30
  | .mib512 => 2 ^ 29
  | .mib256 => 2 ^ 28
  | .mib64  => 2 ^ 26

/-- Total number of user virtual-address slots tracked at granularity `g`. -/
@[expose] def numSlots : VaGranularity → Nat
  | .gib64  => 4094
  | .gib2   => 131068
  | .gib1   => 262140
  | .mib512 => 524284
  | .mib256 => 1048572
  | .mib64  => 4194300

/-- Number of reserved low virtual-address slots skipped below the allocatable `mmap` pool. -/
@[expose] def lowerSkip : VaGranularity → Nat
  | .gib64  => 3
  | .gib2   => 127
  | .gib1   => 255
  | .mib512 => 511
  | .mib256 => 1023
  | .mib64  => 4095

/-- Initial number of unmapped virtual-address slot credits available after `execve`. -/
@[expose] def initSupply : VaGranularity → Nat
  | .gib64  => 3998
  | .gib2   => 130800
  | .gib1   => 261600
  | .mib512 => 523200
  | .mib256 => 1046400
  | .mib64  => 4190000

theorem slotBytes_pos (g : VaGranularity) : 0 < g.slotBytes := by
  cases g <;> decide

/-- Maximum page-aligned virtual-address mapping size supported by a standard `2`-slot anonymous
    `mmap` / `mremap` at granularity `g`. Matches `g.slotBytes` everywhere except `.gib1` and
    `.mib256`, where the interval-gap VA model adds `2 ^ 17` (`128 KiB`) of headroom so exact
    `1 GiB` / `256 MiB` allocations plus page-aligned metadata fit alongside all simultaneous VMAs. -/
@[expose] def maxVmaBytes : VaGranularity → Nat
  | .gib64  => 2 ^ 36
  | .gib2   => 2 ^ 31
  | .gib1   => 2 ^ 30 + 2 ^ 17
  | .mib512 => 2 ^ 29
  | .mib256 => 2 ^ 28 + 2 ^ 17
  | .mib64  => 2 ^ 26

theorem slotBytes_le_maxVmaBytes (g : VaGranularity) : g.slotBytes ≤ g.maxVmaBytes := by
  cases g <;> decide

theorem maxVmaBytes_pos (g : VaGranularity) : 0 < g.maxVmaBytes := by
  cases g <;> decide

theorem maxVmaBytes_le_2_36 (g : VaGranularity) : g.maxVmaBytes ≤ 2 ^ 36 := by
  cases g <;> decide

/-- Maximum page-aligned virtual-address mapping size supported by a `.mib64` medium multi-slot
    (`6`-slot) anonymous `mmap` / `mremap` (`256 MiB + 128 KiB`). -/
@[expose] def mib64MedMaxVmaBytes : Nat := 2 ^ 28 + 2 ^ 17

/-- Minimum free `.mib64` VA-slot reserve guaranteeing an unmapped `mib64MedMaxVmaBytes`
    (`256 MiB + 128 KiB`) window in `[2 ^ 38, 2 ^ 48)`. Leaves up to `1,675,400` live VA slots
    (`837,700` standard `2`-slot VMAs) available alongside simultaneous `256 MiB + 128 KiB`
    mappings. -/
@[expose] def mib64MedVaReserve : Nat := 2514600

/-- Maximum page-aligned virtual-address mapping size supported by a `.mib64` large multi-slot
    (`10`-slot) anonymous `mmap` / `mremap` (`512 MiB + 128 KiB`). -/
@[expose] def mib64LargeMaxVmaBytes : Nat := 2 ^ 29 + 2 ^ 17

/-- Minimum free `.mib64` VA-slot reserve guaranteeing an unmapped `mib64LargeMaxVmaBytes`
    (`512 MiB + 128 KiB`) window in `[2 ^ 38, 2 ^ 48)`. Leaves up to `930,800` live VA slots
    (`465,400` standard `2`-slot VMAs) available alongside simultaneous `512 MiB + 128 KiB`
    mappings. -/
@[expose] def mib64LargeVaReserve : Nat := 3259200

/-- Maximum page-aligned virtual-address mapping size supported at granularity `g`, including
    multi-slot large `mmap` / `mremap` mappings up to `512 MiB + 128 KiB` on `.mib64`. -/
abbrev maxLargeVmaBytes : VaGranularity → Nat
  | .mib64 => mib64LargeMaxVmaBytes
  | g      => g.maxVmaBytes

/-- Minimum free VA-slot reserve required before mapping `size` bytes at granularity `g` (`0` for
    standard `≤ g.maxVmaBytes` mappings, `mib64MedVaReserve` for `.mib64` medium multi-slot
    mappings `≤ 256 MiB + 128 KiB`, and `mib64LargeVaReserve` for `.mib64` large multi-slot
    mappings `≤ 512 MiB + 128 KiB`). -/
abbrev largeMmapReserve (g : VaGranularity) (size : Nat) : Nat :=
  match g with
  | .mib64 =>
    if size ≤ g.maxVmaBytes then 0
    else if size ≤ mib64MedMaxVmaBytes then mib64MedVaReserve
    else mib64LargeVaReserve
  | _      => 0

theorem maxVmaBytes_le_maxLargeVmaBytes (g : VaGranularity) :
    g.maxVmaBytes ≤ g.maxLargeVmaBytes := by
  cases g <;> decide

theorem slotBytes_le_maxLargeVmaBytes (g : VaGranularity) :
    g.slotBytes ≤ g.maxLargeVmaBytes := by
  cases g <;> decide

theorem maxLargeVmaBytes_le_2_36 (g : VaGranularity) :
    g.maxLargeVmaBytes ≤ 2 ^ 36 := by
  cases g <;> decide

end VaGranularity

/-- Redeemable `vmaTokenAt g` VA-slot weight (`2` for standard `≤ g.maxVmaBytes` mappings, `6`
    for `.mib64` medium mappings `≤ 256 MiB + 128 KiB`, and `10` for `.mib64` large mappings
    `> 256 MiB + 128 KiB` up to `512 MiB + 128 KiB`). Definitionally `2` for every `g ≠ .mib64`. -/
abbrev vmaTokenSlotCost (g : VaGranularity) (sz : Nat) : Nat :=
  match g with
  | .mib64 =>
    if sz ≤ 2 ^ 26 then 2
    else if sz ≤ VaGranularity.mib64MedMaxVmaBytes then 6
    else 10
  | _      => 2

theorem vmaTokenSlotCost_ge_two (g : VaGranularity) (sz : Nat) :
    2 ≤ vmaTokenSlotCost g sz := by
  cases g with
  | mib64 =>
    dsimp only [vmaTokenSlotCost]
    split
    · omega
    · split <;> omega
  | gib64 | gib2 | gib1 | mib512 | mib256 => exact Nat.le_refl 2

theorem vmaTokenSlotCost_mono (g : VaGranularity) {a b : Nat} (hab : a ≤ b) :
    vmaTokenSlotCost g a ≤ vmaTokenSlotCost g b := by
  cases g with
  | mib64 =>
    dsimp only [vmaTokenSlotCost, VaGranularity.mib64MedMaxVmaBytes]
    by_cases ha1 : a ≤ 2 ^ 26 <;> by_cases ha2 : a ≤ 2 ^ 28 + 2 ^ 17 <;>
      by_cases hb1 : b ≤ 2 ^ 26 <;> by_cases hb2 : b ≤ 2 ^ 28 + 2 ^ 17 <;>
      simp [ha1, ha2, hb1, hb2] <;> omega
  | gib64 | gib2 | gib1 | mib512 | mib256 => exact Nat.le_refl 2

/-! ## Shared Initial File-Descriptor & Free-FD Helpers -/

/-- Count of closed (`none`) dynamic file-descriptor slots in `[3, 1024)`. -/
@[expose] def countFreeDynamicFds (fs : FsState) : Nat :=
  (List.range (FsState.maxOpenFds - 3)).countP fun i =>
    fs.fds (BitVec.ofNat 64 (i + 3)) == none

/-- Standard input descriptor entry (`fd = 0`) at byte offset `pos`. -/
@[expose] def stdinFdEntry (pos : Nat) : FdEntry :=
  { path := "", accMode := .rdonly, append := false, cloexec := false, offset := pos, kind := .stdio }

/-- Standard output/error descriptor entry (`fd = 1` or `fd = 2`). -/
@[expose] def stdioOutFdEntry : FdEntry :=
  { path := "", accMode := .wronly, append := false, cloexec := false, offset := 0, kind := .stdio }

/-- Initial dynamic free-FD count on `initFsState inputs` is `FsState.maxOpenFds - 3` (`1021`). -/
theorem countFreeDynamicFds_initFsState (inputs : AsmCore.Process.ProcessInputs) :
    countFreeDynamicFds (AsmCore.Process.initFsState inputs) = FsState.maxOpenFds - 3 := by
  have hfold_entry : ∀ (prefs : List FsPath) (fs : FsState),
      (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).fds = fs.fds := by
    intro prefs; induction prefs with
    | nil => intro fs; rfl
    | cons p ps ih => intro fs; exact ih _
  have hfold_dirs : ∀ (ds : List String) (fs : FsState),
      (ds.foldl (fun fs d =>
        (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) fs) fs).fds = fs.fds := by
    intro ds; induction ds with
    | nil => intro fs; rfl
    | cons d ds ih => intro fs; rw [List.foldl_cons, ih, hfold_entry]
  have hfold_files : ∀ (fls : List (String × List (BitVec 8))) (fs : FsState),
      (fls.foldl (fun fs kv =>
        ((FsPath.nonEmptyPrefixes (normalizePath kv.1)).dropLast.foldl
          (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile kv.1 (some (.file kv.2))) fs).fds =
      fs.fds := by
    intro fls; induction fls with
    | nil => intro fs; rfl
    | cons kv fls ih =>
      intro fs
      rw [List.foldl_cons, ih]
      change (((FsPath.nonEmptyPrefixes (normalizePath kv.1)).dropLast.foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs)).fds = fs.fds
      exact hfold_entry _ _
  have hfds : ∀ k : BitVec 64,
      (AsmCore.Process.initFsState inputs).fds k =
        if k == 2#64 then some stdioOutFdEntry
        else if k == 1#64 then some stdioOutFdEntry
        else if k == 0#64 then some (stdinFdEntry 0)
        else none := by
    intro k
    unfold AsmCore.Process.initFsState
    dsimp only [FsState.setFd]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [hfold_files, hfold_dirs]
  have hall : ∀ i ∈ List.range (FsState.maxOpenFds - 3),
      ((AsmCore.Process.initFsState inputs).fds (BitVec.ofNat 64 (i + 3)) == none) = true := by
    intro i hi
    have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
    rw [hfds]
    have hne2 : BitVec.ofNat 64 (i + 3) ≠ 2#64 := fun h => by
      have hv := congrArg BitVec.toNat h; simp [FsState.maxOpenFds] at hlt hv; omega
    have hne1 : BitVec.ofNat 64 (i + 3) ≠ 1#64 := fun h => by
      have hv := congrArg BitVec.toNat h; simp [FsState.maxOpenFds] at hlt hv; omega
    have hne0 : BitVec.ofNat 64 (i + 3) ≠ 0#64 := fun h => by
      have hv := congrArg BitVec.toNat h; simp [FsState.maxOpenFds] at hlt hv; omega
    simp [hne2, hne1, hne0]
  unfold countFreeDynamicFds
  rw [List.countP_eq_length_filter, List.filter_eq_self.mpr hall, List.length_range]

end AtomSep
