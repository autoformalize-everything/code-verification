/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Mm.Mmap
public import ProofLib.Core.VaSlotsCore
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallDefsCore
public import ProofLib.Core.LinuxMemHelpers

/-!
# Architecture-Neutral Virtual-Memory Syscall Core: `brk` & `mmap` (`ProofLib.Core.ModelVmSyscallsCore`)

- **Layer / Role**: Internal engine VM syscall library (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**:
  1. Shared pointwise `AsmCore.Memory` lemmas (`mapZero`, `unmapNonFrozen`, `setPermNonFrozen`,
     `allPerm`, `allAnon`, `countPerm`, `countRw`), composable `RawMunmapRegionCore`, and
     frame-preserving `LinuxMemRel` update lemmas reused downstream by `mprotect`, `munmap`,
     `mremap`, and `madvise` core proofs.
  2. `execMmapAt` evaluation & frame-update helpers shared by anonymous and `MAP_FIXED` `mmap`.
  3. ISA-agnostic `LinuxSyscallStep` soundness theorems for `AsmCore.execBrk` (`query`, `at`,
     `same_det`, `grow_zero_det`) and `AsmCore.execMmapRel` (anonymous `PROT_NONE`, anonymous
     `PROT_READ | PROT_WRITE` with optional zero-fill / redeemable `vmaTokenAt`, large `.mib64`
     multi-slot, `.gib2` 3-slot, and `MAP_FIXED` `PROT_NONE` / `PROT_READ | PROT_WRITE`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore
open AsmCore.Process hiding pageAlignUp

local infixr:65 " ⊙ " => Iris.ORA.op
private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. Pure `Memory` Range, Counting, & VM-Operation Pointwise Lemmas -/

namespace LinuxMem

theorem allPerm_add (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) (k1 k2 : Nat) :
    m.allPerm p addr (k1 + k2) =
      (m.allPerm p addr k1 && m.allPerm p (addr + BitVec.ofNat 64 k1) k2) := by
  induction k1 generalizing addr with
  | zero => simp [Mem.allPerm]
  | succ k1 ih =>
    rw [Nat.succ_add]
    simp only [Mem.allPerm, ih (addr + 1#64), Bool.and_assoc]
    rw [add_one_add_ofNat64]

theorem pointwise_of_allPerm {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (h : m.allPerm p addr n = true) {i : Nat} (hi : i < n) :
    p (m.perm (addr + BitVec.ofNat 64 i)) = true :=
  allPerm_at_offset_core h hi

theorem allAnon_of_pointwise {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.isAnon (addr + BitVec.ofNat 64 i) = true) :
    m.allAnon addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allAnon, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ n), ih fun j hj => ?_⟩
    rw [add_one_add_ofNat64]
    exact h (j + 1) (Nat.succ_lt_succ hj)

theorem countPerm_add (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) (k1 k2 : Nat) :
    m.countPerm p addr (k1 + k2) =
      m.countPerm p addr k1 + m.countPerm p (addr + BitVec.ofNat 64 k1) k2 := by
  induction k1 generalizing addr with
  | zero => simp [Mem.countPerm]
  | succ k1 ih =>
    rw [Nat.succ_add]
    simp only [Mem.countPerm, ih (addr + 1#64), Nat.add_assoc]
    rw [add_one_add_ofNat64]

theorem countPerm_le (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    m.countPerm p addr n ≤ n := by
  induction n generalizing addr with
  | zero => simp [Mem.countPerm]
  | succ n ih =>
    simp only [Mem.countPerm]
    have hrest := ih (addr + 1#64)
    cases p (m.perm addr) <;> simp <;> omega

theorem countPerm_eq_len_of_pointwise {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64}
    {n : Nat} (h : ∀ i, i < n → p (m.perm (addr + BitVec.ofNat 64 i)) = true) :
    m.countPerm p addr n = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.countPerm]
    have h0 : p (m.perm addr) = true := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest : m.countPerm p (addr + 1#64) n = n :=
      ih fun j hj => by rw [add_one_add_ofNat64]; exact h (j + 1) (Nat.succ_lt_succ hj)
    simp [h0, hrest]; omega

theorem countPerm_eq_zero_of_pointwise {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64}
    {n : Nat} (h : ∀ i, i < n → p (m.perm (addr + BitVec.ofNat 64 i)) = false) :
    m.countPerm p addr n = 0 := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.countPerm]
    have h0 : p (m.perm addr) = false := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest : m.countPerm p (addr + 1#64) n = 0 :=
      ih fun j hj => by rw [add_one_add_ofNat64]; exact h (j + 1) (Nat.succ_lt_succ hj)
    simp [h0, hrest]

theorem pointwise_of_countPerm_eq_len {m : Memory} {p : Option Perm → Bool}
    {addr : BitVec 64} {n : Nat}
    (h : m.countPerm p addr n = n) {i : Nat} (hi : i < n) :
    p (m.perm (addr + BitVec.ofNat 64 i)) = true := by
  have hsplit : n = i + (1 + (n - 1 - i)) := by omega
  have hcnt := h
  conv at hcnt => lhs; rw [hsplit]
  rw [countPerm_add, countPerm_add] at hcnt
  have hle1 := countPerm_le m p addr i
  have hle2 := countPerm_le m p (addr + BitVec.ofNat 64 i + BitVec.ofNat 64 1) (n - 1 - i)
  have hmid : m.countPerm p (addr + BitVec.ofNat 64 i) 1 =
      (if p (m.perm (addr + BitVec.ofNat 64 i)) then 1 else 0) := by
    simp [Mem.countPerm]
  rw [hmid] at hcnt
  cases hp : p (m.perm (addr + BitVec.ofNat 64 i))
  · rw [hp] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte] at hcnt; omega
  · rfl

theorem countRw_add (m : Memory) (addr : BitVec 64) (k1 k2 : Nat) :
    m.countRw addr (k1 + k2) = m.countRw addr k1 + m.countRw (addr + BitVec.ofNat 64 k1) k2 :=
  countPerm_add m (· == some Perm.rw) addr k1 k2

theorem countRw_le (m : Memory) (addr : BitVec 64) (n : Nat) :
    m.countRw addr n ≤ n :=
  countPerm_le m (· == some Perm.rw) addr n

theorem countRw_eq_len_of_pointwise {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw) :
    m.countRw addr n = n :=
  countPerm_eq_len_of_pointwise fun i hi => by rw [h i hi]; rfl

theorem countRw_eq_zero_of_pointwise {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → (m.perm (addr + BitVec.ofNat 64 i) == some Perm.rw) = false) :
    m.countRw addr n = 0 :=
  countPerm_eq_zero_of_pointwise h

theorem sub_add_ofNat_toNat_lt_iff {a addr : BitVec 64} {n1 n2 : Nat}
    (hsum : n1 + n2 ≤ 2 ^ 64) :
    ((a - (addr + BitVec.ofNat 64 n1)).toNat < n2 ↔
      n1 ≤ (a - addr).toNat ∧ (a - addr).toNat < n1 + n2) := by
  have hsub : a - (addr + BitVec.ofNat 64 n1) = (a - addr) - BitVec.ofNat 64 n1 := by bv_omega
  rw [hsub, BitVec.toNat_sub]
  have hd_lt := (a - addr).isLt
  by_cases hn1 : n1 = 2 ^ 64
  · have hn2 : n2 = 0 := by omega
    subst hn2; simp
  · have hn1_lt : n1 < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt]
    by_cases hle : n1 ≤ (a - addr).toNat
    · have hmod : (2 ^ 64 - n1 + (a - addr).toNat) % 2 ^ 64 = (a - addr).toNat - n1 := by
        have heq : 2 ^ 64 - n1 + (a - addr).toNat = ((a - addr).toNat - n1) + 1 * 2 ^ 64 := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · have hmod : (2 ^ 64 - n1 + (a - addr).toNat) % 2 ^ 64 = 2 ^ 64 - n1 + (a - addr).toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega

theorem add_sub_toNat_cancel (base a : BitVec 64) :
    base + BitVec.ofNat 64 (a - base).toNat = a := by
  have h1 : BitVec.ofNat 64 (a - base).toNat = a - base :=
    (BitVec.ofNat_toNat 64 (a - base)).trans (BitVec.setWidth_eq _)
  rw [h1, BitVec.add_comm base, BitVec.sub_add_cancel]

/-! ### `mapZero` Pointwise Lemmas -/

theorem mapZero_cells_in (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : (a - base).toNat < len) (hunm : (m.perm a).mapped = false) :
    (m.mapZero base len).cells a =
      some (some (Perm.rw, ({ lazyFree := false, anon := true } : LinuxVmMeta)), 0#8) := by
  unfold Mem.mapZero
  simp only [hidx, hunm, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  rfl

theorem mapZero_cells_out (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : ¬ (a - base).toNat < len) :
    (m.mapZero base len).cells a = m.cells a := by
  unfold Mem.mapZero
  simp only [hidx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem mapZero_cells_mapped (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hm : (m.perm a).mapped = true) :
    (m.mapZero base len).cells a = m.cells a := by
  unfold Mem.mapZero
  simp only [hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem mapZero_perm (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.mapZero base len).perm a =
      if (a - base).toNat < len && !(m.perm a).mapped then some Perm.rw else m.perm a := by
  have hc : (m.mapZero base len).cells a =
      if (a - base).toNat < len && !(m.perm a).mapped then
        some (some (Perm.rw, ({ lazyFree := false, anon := true } : LinuxVmMeta)), 0#8)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte] at hc ⊢; simp only [Mem.perm, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢; simp only [Mem.perm, hc]

theorem mapZero_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.mapZero base len).isAnon a =
      if (a - base).toNat < len && !(m.perm a).mapped then true else m.isAnon a := by
  have hc : (m.mapZero base len).cells a =
      if (a - base).toNat < len && !(m.perm a).mapped then
        some (some (Perm.rw, ({ lazyFree := false, anon := true } : LinuxVmMeta)), 0#8)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte] at hc ⊢; simp only [Mem.isAnon, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢; simp only [Mem.isAnon, hc]

theorem mapZero_isLazyFree (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.mapZero base len).isLazyFree a =
      if (a - base).toNat < len && !(m.perm a).mapped then false else m.isLazyFree a := by
  have hc : (m.mapZero base len).cells a =
      if (a - base).toNat < len && !(m.perm a).mapped then
        some (some (Perm.rw, ({ lazyFree := false, anon := true } : LinuxVmMeta)), 0#8)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte] at hc ⊢; simp only [Mem.isLazyFree, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢; simp only [Mem.isLazyFree, hc]

theorem mapZero_read8 (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.mapZero base len).read8 a =
      if (a - base).toNat < len && !(m.perm a).mapped then 0#8 else m.read8 a := by
  have hc : (m.mapZero base len).cells a =
      if (a - base).toNat < len && !(m.perm a).mapped then
        some (some (Perm.rw, ({ lazyFree := false, anon := true } : LinuxVmMeta)), 0#8)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte] at hc ⊢; simp only [Mem.read8, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢; simp only [Mem.read8, hc]

theorem mapZero_perm_none_of_outside {m : Memory} {base : BitVec 64} {len : Nat}
    (hnowrap : base.toNat + len ≤ 2 ^ 64) {a : BitVec 64}
    (hout : a.toNat < base.toNat ∨ base.toNat + len ≤ a.toNat) (hp0 : m.perm a = none) :
    (m.mapZero base len).perm a = none := by
  have hc := mapZero_cells_out m base len (not_sub_lt_of_outside hnowrap hout)
  simpa [Mem.perm, hc] using hp0

/-! ### `unmapNonFrozen` Pointwise Lemmas -/

theorem unmapNonFrozen_cells_in (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : (a - base).toNat < len) (hnf : (m.perm a).frozen = false) :
    (m.unmapNonFrozen base len).cells a = none := by
  unfold Mem.unmapNonFrozen
  simp only [hidx, hnf, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem unmapNonFrozen_cells_out (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : ¬ (a - base).toNat < len) :
    (m.unmapNonFrozen base len).cells a = m.cells a := by
  unfold Mem.unmapNonFrozen
  simp only [hidx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem unmapNonFrozen_perm (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.unmapNonFrozen base len).perm a =
      if (a - base).toNat < len && !(m.perm a).frozen then none else m.perm a := by
  have hc : (m.unmapNonFrozen base len).cells a =
      if (a - base).toNat < len && !(m.perm a).frozen then none else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte] at hc ⊢; simp only [Mem.perm, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢; simp only [Mem.perm, hc]

theorem unmapNonFrozen_perm_none_mono (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hp0 : m.perm a = none) :
    (m.unmapNonFrozen base len).perm a = none := by
  rw [unmapNonFrozen_perm]
  split
  · rfl
  · exact hp0

/-! ### `setPermNonFrozen` Pointwise Lemmas -/

theorem setPermNonFrozen_cells_in (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    {a : BitVec 64} (hidx : (a - base).toNat < len)
    (hmp : (m.perm a).mapped = true) (hnf : (m.perm a).frozen = false) :
    (m.setPermNonFrozen base len p).cells a =
      some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a) := by
  unfold Mem.setPermNonFrozen
  simp only [hidx, hmp, hnf, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem setPermNonFrozen_cells_out (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    {a : BitVec 64} (hidx : ¬ (a - base).toNat < len) :
    (m.setPermNonFrozen base len p).cells a = m.cells a := by
  unfold Mem.setPermNonFrozen
  simp only [hidx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem setPermNonFrozen_perm (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    (m.setPermNonFrozen base len p).perm a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then some p
      else m.perm a := by
  have hc : (m.setPermNonFrozen base len p).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte] at hc ⊢; simp only [Mem.perm, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢; simp only [Mem.perm, hc]

theorem setPermNonFrozen_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    (m.setPermNonFrozen base len p).isAnon a = m.isAnon a := by
  have hc : (m.setPermNonFrozen base len p).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte] at hc; simp only [Mem.isAnon, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc; simp only [Mem.isAnon, hc]

theorem setPermNonFrozen_isLazyFree (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    (m.setPermNonFrozen base len p).isLazyFree a = m.isLazyFree a := by
  have hc : (m.setPermNonFrozen base len p).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte] at hc; simp only [Mem.isLazyFree, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc; simp only [Mem.isLazyFree, hc]

theorem setPermNonFrozen_read8 (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    (m.setPermNonFrozen base len p).read8 a = m.read8 a := by
  have hc : (m.setPermNonFrozen base len p).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte] at hc; simp only [Mem.read8, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc; simp only [Mem.read8, hc]

theorem setPermNonFrozen_mapped (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    ((m.setPermNonFrozen base len p).perm a).mapped = (m.perm a).mapped := by
  rw [setPermNonFrozen_perm]
  split
  · next h =>
    have hm := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    rw [hm]; rfl
  · rfl

theorem setPermNonFrozen_perm_none_mono (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    {a : BitVec 64} (hp0 : m.perm a = none) :
    (m.setPermNonFrozen base len p).perm a = none := by
  rw [setPermNonFrozen_perm, hp0]
  simp [Option.mapped]

/-! ### `LinuxOsState` & `execMmapAt` Evaluation Helpers -/

theorem setPhysMemAvail_add_zero (os : LinuxOsState) :
    os.setPhysMemAvail (os.physMemAvail + 0) = os := by
  cases os; simp [LinuxOsState.setPhysMemAvail]

theorem execMmapAt_protNone (mem baseMem : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size reclaimed : Nat) (oldMapped oldData : Nat := 0)
    (hrlim : os.rlimits = {}) :
    execMmapAt mem os base size MMAP_PROT_NONE baseMem reclaimed oldMapped oldData =
      SyscallResult.retVal
        ((baseMem.mapZero base size).setPermNonFrozen base size Perm.protNone)
        (((os.setPhysMemAvail (os.physMemAvail + reclaimed)).setVmAccounting
          (os.totalVm + size - oldMapped) (os.dataVm - oldData)).clearStackRange base size)
        base := by
  unfold execMmapAt LinuxOsState.rlimitAsExceeded
  simp only [hrlim, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : reclaimed = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, setPhysMemAvail_add_zero]
  · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]

theorem execMmapAt_rw {mem baseMem : Memory} {os : LinuxOsState}
    {base : BitVec 64} {size reclaimed : Nat} (oldMapped oldData : Nat := 0)
    (hrlim : os.rlimits = {})
    (hphys : size ≤ os.physMemAvail + reclaimed) :
    execMmapAt mem os base size MMAP_PROT_RW baseMem reclaimed oldMapped oldData =
      SyscallResult.retVal
        (baseMem.mapZero base size)
        (((os.setPhysMemAvail (os.physMemAvail + reclaimed - size)).setVmAccounting
          (os.totalVm + size - oldMapped) (os.dataVm + size - oldData)).clearStackRange base size)
        base := by
  unfold execMmapAt LinuxOsState.rlimitAsExceeded LinuxOsState.rlimitDataExceeded
  have hne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  simp only [hne, hrlim, hphys, decide_true, Bool.not_true, Bool.and_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]

theorem execMmapAt_keepsFrozen {mem baseMem : Memory} (hfr : KeepsFrozen mem baseMem)
    (os : LinuxOsState) (base : BitVec 64) (size : Nat) (prot : BitVec 64) (reclaimed : Nat)
    (oldMapped oldData : Nat := 0) :
    KeepsFrozen mem (execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData).mem := by
  unfold execMmapAt
  split
  · split
    · exact keepsFrozen_refl mem
    · exact keepsFrozen_trans hfr
        (keepsFrozen_trans (mapZero_keepsFrozen baseMem base size)
          (setPermNonFrozen_keepsFrozen _ base size Perm.protNone))
  · split
    · exact keepsFrozen_refl mem
    · split
      · exact keepsFrozen_refl mem
      · exact keepsFrozen_trans hfr (mapZero_keepsFrozen baseMem base size)

theorem execMmapAt_userVaMapped {vaLimit : Nat} (hlim64 : vaLimit ≤ 2 ^ 64)
    {mem baseMem : Memory}
    (hva_m : UserVaMappedCore vaLimit mem) (hva_b : UserVaMappedCore vaLimit baseMem)
    (os : LinuxOsState) {base : BitVec 64} {size : Nat}
    (hbound : base.toNat + size ≤ vaLimit) (prot : BitVec 64) (reclaimed : Nat)
    (oldMapped : Nat := 0) :
    UserVaMappedCore vaLimit (execMmapAt mem os base size prot baseMem reclaimed oldMapped).mem := by
  unfold execMmapAt
  split
  · split
    · exact hva_m
    · exact setPermNonFrozen_userVaMapped (mapZero_userVaMapped hlim64 hva_b hbound) base size Perm.protNone
  · split
    · exact hva_m
    · split
      · exact hva_m
      · exact mapZero_userVaMapped hlim64 hva_b hbound

end LinuxMem

/-! ## 2. `LinuxMemFrag` Zero/Split Algebraic Helpers & Exclusive Cell Helpers -/

theorem LinuxMemFrag.fragPtsToUninit_zero (addr : BitVec 64) :
    LinuxMemFrag.fragPtsToUninit addr 0 = {} := by
  apply LinuxMemFrag.ext
  · funext a; simp [LinuxMemFrag.fragPtsToUninit]
  · rfl
  · rfl

theorem LinuxMemFrag.fragProtNone_zero (addr : BitVec 64) :
    LinuxMemFrag.fragProtNone addr 0 = {} := by
  apply LinuxMemFrag.ext
  · funext a; simp [LinuxMemFrag.fragProtNone]
  · rfl
  · rfl

theorem LinuxMemFrag.fragLazyFree_zero (addr : BitVec 64) :
    LinuxMemFrag.fragLazyFree addr 0 = {} := by
  apply LinuxMemFrag.ext
  · funext a; simp [LinuxMemFrag.fragLazyFree]
  · rfl
  · rfl

theorem LinuxMemFrag.fragAnonRange_zero (addr : BitVec 64) :
    LinuxMemFrag.fragAnonRange addr 0 = {} := by
  apply LinuxMemFrag.ext
  · rfl
  · rfl
  · apply LinuxUR.ext
    · funext a; simp [LinuxMemFrag.fragAnonRange]
    all_goals rfl

theorem LinuxMemFrag.fragPhysMem_zero : LinuxMemFrag.fragPhysMem 0 = {} := rfl

theorem LinuxMemFrag.fragVaSlotsAt_add (g : VaGranularity) (a b : Nat) :
    LinuxMemFrag.fragVaSlotsAt g (a + b) =
      LinuxMemFrag.fragVaSlotsAt g a ⊙ LinuxMemFrag.fragVaSlotsAt g b := by
  apply LinuxMemFrag.ext
  · rfl
  · rfl
  · apply LinuxUR.ext <;> try rfl
    cases g <;> (apply VaAccount.ext <;> first | rfl | exact VaPool.ext rfl rfl)

theorem dataCellRel_op_excl_frame_none {m : Memory} {a : BitVec 64} {tag : DataExclTag}
    {fc : Option DataCellUR}
    (h : ∀ c, Iris.ORA.op (some (.inl (.excl (DiscreteVal.mk tag)) : DataCellUR)) fc = some c →
      DataCellRel m a c) :
    fc = none ∧ DataCellRel m a (.inl (.excl ⟨tag⟩)) := by
  cases fc with
  | none => exact ⟨rfl, h _ rfl⟩
  | some c2 =>
    rcases c2 with (_ | _) | _ | _ <;> exact False.elim (h _ rfl)

theorem LinuxMem.dataCellRel_op_own_one_frame_none {m : Memory} {a : BitVec 64} {b : BitVec 8}
    {fc : Option DataCellUR}
    (h : ∀ c, Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR)) fc = some c →
      DataCellRel m a c) :
    fc = none ∧ m.isLazyFree a = false ∧ m.read8 a = b ∧ m.perm a = some Perm.rw := by
  cases fc with
  | none =>
    obtain ⟨_, b', hag, hnlf, hr8, hp⟩ := h _ rfl
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact ⟨rfl, hnlf, hr8, hp⟩
  | some c2 =>
    rcases c2 with (_ | _) | ⟨dq2, _⟩ | _
    · exact False.elim (h _ rfl)
    · exact False.elim (h _ rfl)
    · exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 (h _ rfl).1.validN)
    · exact False.elim (h _ rfl)

theorem linuxMemRel_ptsTo_to_uninit {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {bs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hlen : bs.length ≤ 2 ^ 64)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr (.own 1) bs ⊙ frame)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr bs.length ⊙ frame) := by
  refine linuxMemRel_of_mem_same_perm (f := LinuxMemFrag.fragPtsTo addr (.own 1) bs ⊙ frame)
    (fun _ => rfl) (fun _ => rfl) (keepsFrozen_refl m)
    rfl rfl (fun a c hc => ?_) hrel
  change (LinuxMemFrag.fragPtsToUninit addr bs.length).dataMem a • frame.dataMem a = some c at hc
  by_cases hidx : (a - addr).toNat < bs.length
  · have hfp : (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩)) := by
      simp only [LinuxMemFrag.fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    obtain ⟨hfr_none, hnlf, _, hp⟩ := LinuxMem.dataCellRel_op_own_one_frame_none (m := m) (a := a)
      (fc := frame.dataMem a) fun c0 hc0 => hrel.1 a c0 (by
        change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.dataMem a = some c0
        rw [hfp]; exact hc0)
    have hfu : (LinuxMemFrag.fragPtsToUninit addr bs.length).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen, hidx, ↓reduceIte]
    rw [hfu, hfr_none] at hc
    injection hc with hc_eq; subst hc_eq
    exact ⟨hp, hnlf⟩
  · have hfu : (LinuxMemFrag.fragPtsToUninit addr bs.length).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen, hidx, ↓reduceIte]
    have hfp : (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    rw [hfu] at hc
    exact hrel.1 a c (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.dataMem a = some c
      rw [hfp]; exact hc)

/-! ## 3. Shared `LinuxMemRel` Frame-Preserving VM Updates (`mapZero`, `setPermNonFrozen`, `unmapNonFrozen`) -/

section LinuxMemRelVm

variable {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}

/-- Unified frame-preserving `mapZero` transition on `LinuxMemRel`: maps an unmapped range
    `[base, base + size)` (`m.canMap base size = true`) into either `fragPtsToUninit` (`zeroInit = false`)
    or zero-filled `fragPtsTo` (`zeroInit = true`) plus `fragAnonRange` and an optional VA-only
    output fragment `fVaOut`, given the post-state `VaSlotsRelCore` witness `hvas_out`. -/
theorem linuxMemRel_mapZero_core {base : BitVec 64} {size : Nat} {zeroInit : Bool}
    {fVaOut frame : LinuxMemFrag}
    (hsize64 : size ≤ 2 ^ 64)
    (hmap : m.canMap base size = true)
    (hva_only : fVaOut.dataMem = (fun _ => none) ∧ fVaOut.codeMem = (fun _ => none) ∧
      fVaOut.os = { vaSlots := fVaOut.os.vaSlots })
    (hrel : LinuxMemRel cfg m os frame)
    (hvas_out : VaSlotsRelCore cfg (m.mapZero base size) (fVaOut.os.vaSlots • frame.os.vaSlots)) :
    let fData := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit base size
    LinuxMemRel cfg (m.mapZero base size) os
      (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVaOut ⊙ frame) := by
  intro fData
  obtain ⟨hva_d, hva_c, hva_os⟩ := hva_only
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, _, hsa, hsas, hsm, hsp, hoom⟩
  have hfData_c : fData.codeMem = fun _ => none := by cases zeroInit <;> rfl
  have hfData_os : fData.os = {} := by cases zeroInit <;> rfl
  have hcode_eq : (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVaOut ⊙ frame).codeMem = frame.codeMem := by
    funext a
    change fData.codeMem a • ((LinuxMemFrag.fragAnonRange base size).codeMem a • (fVaOut.codeMem a • frame.codeMem a)) = _
    rw [hfData_c, hva_c]; rfl
  have hos_other : ∀ {α : Type} [Iris.UCMRA α] (proj : LinuxUR → α),
      (proj {} = Iris.UORA.unit) →
      (proj (LinuxMemFrag.fragAnonRange base size).os = Iris.UORA.unit) →
      (proj { vaSlots := fVaOut.os.vaSlots } = Iris.UORA.unit) →
      (∀ x y : LinuxUR, proj (x • y) = proj x • proj y) →
      proj (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVaOut ⊙ frame).os = proj frame.os := by
    intro α _ proj h0 h1 h2 hop
    change proj (fData.os • ((LinuxMemFrag.fragAnonRange base size).os • (fVaOut.os • frame.os))) = _
    rw [hfData_os, hva_os, hop, hop, hop, h0, h1, h2,
      Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
  have hvas_eq : (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVaOut ⊙ frame).os.vaSlots =
      fVaOut.os.vaSlots • frame.os.vaSlots := by
    change fData.os.vaSlots • ((LinuxMemFrag.fragAnonRange base size).os.vaSlots • (fVaOut.os.vaSlots • frame.os.vaSlots)) = _
    rw [hfData_os]
    change Iris.UORA.unit • (Iris.UORA.unit • (fVaOut.os.vaSlots • frame.os.vaSlots)) = _
    rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
  refine ⟨?_,
    by rw [hcode_eq]; exact LinuxMem.codeMem_rel_of_keepsFrozen (LinuxMem.mapZero_keepsFrozen m base size) hc,
    ?_,
    by rw [hos_other (fun u => u.brk) rfl rfl rfl (fun _ _ => rfl)]; exact hbrk,
    by rw [hos_other (fun u => u.physBudget) rfl rfl rfl (fun _ _ => rfl)]; exact hphys,
    by rw [hos_other (fun u => u.fds) rfl rfl rfl (fun _ _ => rfl)]; exact hfds,
    by rw [hos_other (fun u => u.fdCredit) rfl rfl rfl (fun _ _ => rfl)]; exact hfdc,
    by rw [hos_other (fun u => u.stdin) rfl rfl rfl (fun _ _ => rfl),
           hos_other (fun u => u.stdout) rfl rfl rfl (fun _ _ => rfl)]; exact hsi,
    by rw [hos_other (fun u => u.stdout) rfl rfl rfl (fun _ _ => rfl),
           hos_other (fun u => u.stderr) rfl rfl rfl (fun _ _ => rfl)]; exact hso,
    by rw [hos_other (fun u => u.stderr) rfl rfl rfl (fun _ _ => rfl)]; exact hse,
    by rw [hos_other (fun u => u.fsEntries) rfl rfl rfl (fun _ _ => rfl)]; exact hfs,
    by rw [hvas_eq]; exact hvas_out,
    by rw [hos_other (fun u => u.sigActions) rfl rfl rfl (fun _ _ => rfl)]; exact hsa,
    by rw [hos_other (fun u => u.sigAltStack) rfl rfl rfl (fun _ _ => rfl)]; exact hsas,
    by rw [hos_other (fun u => u.sigMask) rfl rfl rfl (fun _ _ => rfl)]; exact hsm,
    by rw [hos_other (fun u => u.sigPending) rfl rfl rfl (fun _ _ => rfl)]; exact hsp,
    by rw [hos_other (fun u => u.oomMode) rfl rfl rfl (fun _ _ => rfl)]; exact hoom⟩
  · -- `dataMem`
    intro a c hca
    change fData.dataMem a • ((LinuxMemFrag.fragAnonRange base size).dataMem a • (fVaOut.dataMem a • frame.dataMem a)) = some c at hca
    rw [hva_d] at hca
    change fData.dataMem a • frame.dataMem a = some c at hca
    by_cases hidx : (a - base).toNat < size
    · have hunm : (m.perm a).mapped = false := by
        have hp := LinuxMem.pointwise_of_allPerm hmap hidx
        rw [LinuxMem.add_sub_toNat_cancel] at hp
        simpa using hp
      have hfr_none : frame.dataMem a = none := by
        cases hfa : frame.dataMem a with
        | none => rfl
        | some c0 =>
          have hm := LinuxMem.dataCellRel_mapped (hd a c0 hfa)
          rw [hm] at hunm; cases hunm
      have hm'_cell := LinuxMem.mapZero_cells_in m base size hidx hunm
      rw [hfr_none] at hca
      cases zeroInit with
      | false =>
        have hfu : fData.dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
          simp only [fData, Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.fragPtsToUninit, hsize64, hidx]
        rw [hfu] at hca; injection hca with hc_eq; subst hc_eq
        exact ⟨by simp [Mem.perm, hm'_cell], by simp [Mem.isLazyFree, hm'_cell]⟩
      | true =>
        have hlen : (List.replicate size (0#8 : BitVec 8)).length = size := List.length_replicate
        have hfp : fData.dataMem a = some (.inr (.own 1, Iris.toAgree ⟨0#8⟩)) := by
          simp only [fData, ↓reduceIte, LinuxMemFrag.fragPtsTo, hlen, hsize64, hidx, ↓reduceDIte,
            List.getElem_replicate]
        rw [hfp] at hca; injection hca with hc_eq; subst hc_eq
        exact ⟨Iris.DFrac.valid_own_one, 0#8, rfl,
          by simp [Mem.isLazyFree, hm'_cell], by simp [Mem.read8, hm'_cell], by simp [Mem.perm, hm'_cell]⟩
    · have hfData_none : fData.dataMem a = none := by
        cases zeroInit with
        | false => simp only [fData, Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.fragPtsToUninit, hsize64, hidx]
        | true =>
          have hlen : (List.replicate size (0#8 : BitVec 8)).length = size := List.length_replicate
          simp only [fData, ↓reduceIte, LinuxMemFrag.fragPtsTo, hlen, hsize64, hidx, ↓reduceDIte]
      rw [hfData_none] at hca
      exact LinuxMem.dataCellRel_congr_cells (LinuxMem.mapZero_cells_out m base size hidx) (hd a c hca)
  · -- `anonMem`
    intro a ag hag
    change fData.os.anonMem a • ((LinuxMemFrag.fragAnonRange base size).os.anonMem a •
      (fVaOut.os.anonMem a • frame.os.anonMem a)) = some ag at hag
    rw [hfData_os, hva_os] at hag
    change (LinuxMemFrag.fragAnonRange base size).os.anonMem a • frame.os.anonMem a = some ag at hag
    by_cases hidx : (a - base).toNat < size
    · have hunm : (m.perm a).mapped = false := by
        have hp := LinuxMem.pointwise_of_allPerm hmap hidx
        rw [LinuxMem.add_sub_toNat_cancel] at hp
        simpa using hp
      have hm'_anon : (m.mapZero base size).isAnon a = true := by
        simp [Mem.isAnon, LinuxMem.mapZero_cells_in m base size hidx hunm]
      have hfan : (LinuxMemFrag.fragAnonRange base size).os.anonMem a = some (Iris.toAgree ⟨true⟩) := by
        simp only [LinuxMemFrag.fragAnonRange, hsize64, hidx, ↓reduceIte]
      rw [hfan] at hag
      cases hfa : frame.os.anonMem a with
      | none =>
        rw [hfa] at hag; injection hag with heq; subst heq
        exact ⟨rfl, fun _ => hm'_anon⟩
      | some ag2 =>
        have hag2 := (ha a ag2 hfa).1
        rw [hfa, hag2] at hag
        change some ((Iris.toAgree (DiscreteVal.mk true) : Iris.Agree (DiscreteVal Bool)) •
          Iris.toAgree (DiscreteVal.mk true)) = some ag at hag
        rw [Iris.Agree.idemp] at hag
        injection hag with heq; subst heq
        exact ⟨rfl, fun _ => hm'_anon⟩
    · have hfan : (LinuxMemFrag.fragAnonRange base size).os.anonMem a = none := by
        simp only [LinuxMemFrag.fragAnonRange, hsize64, hidx, ↓reduceIte]
      rw [hfan] at hag
      have hm'_cell := LinuxMem.mapZero_cells_out m base size hidx
      obtain ⟨heq, han⟩ := ha a ag hag
      refine ⟨heq, fun hmp => ?_⟩
      have hmp0 : (m.perm a).mapped = true := by simpa [Mem.perm, hm'_cell] using hmp
      simpa [Mem.isAnon, hm'_cell] using han hmp0

/-- Frame-preserving `mapZero` consuming `fragVaSlotsAt g 2` (parameterized by `zeroInit` and `withVma`). -/
theorem linuxMemRel_mapZero_gen (g : VaGranularity) (zeroInit withVma : Bool)
    {base : BitVec 64} {size : Nat} {frame : LinuxMemFrag}
    (hpos : withVma = true → 0 < size)
    (hsize : size ≤ g.maxVmaBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64)
    (hmap : m.canMap base size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame)) :
    let fData := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit base size
    let fVma := if withVma then LinuxMemFrag.fragVmaTokenAt g base size else {}
    LinuxMemRel cfg (m.mapZero base size) os
      (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma ⊙ frame) := by
  have hsb := g.maxVmaBytes_le_2_36
  have hsize64 : size ≤ 2 ^ 64 := by omega
  have hrel_fr := linuxMemRel_mono_right hrel
  have hva_in : VaSlotsRelCore cfg m ((LinuxMemFrag.fragVaSlotsAt g 2).os.vaSlots • frame.os.vaSlots) :=
    hrel.2.2.2.2.2.2.2.2.2.2.2.1
  have hunmap_out : ∀ a : BitVec 64, (a.toNat < base.toNat ∨ base.toNat + size ≤ a.toNat) →
      m.perm a = none → (m.mapZero base size).perm a = none :=
    fun _ hout hp0 => LinuxMem.mapZero_perm_none_of_outside hnowrap hout hp0
  cases withVma with
  | false =>
    refine linuxMemRel_mapZero_core (zeroInit := zeroInit) (fVaOut := {}) hsize64 hmap
      ⟨rfl, rfl, rfl⟩ hrel_fr ?_
    change VaSlotsRelCore cfg (m.mapZero base size) (Iris.UORA.unit • frame.os.vaSlots)
    rw [Iris.UORA.unit_left_id]
    exact vaSlotsRelCore_preserve_after_map_at g hva_in hsize hunmap_out
  | true =>
    refine linuxMemRel_mapZero_core (zeroInit := zeroInit)
      (fVaOut := LinuxMemFrag.fragVmaTokenAt g base size) hsize64 hmap
      ⟨rfl, rfl, rfl⟩ hrel_fr ?_
    exact vaSlotsRelCore_issue_vmaToken_at g hva_in (hpos rfl) hsize hnowrap hunmap_out

theorem linuxMemRel_mapZero_at (g : VaGranularity) {base : BitVec 64} {size : Nat}
    {frame : LinuxMemFrag} (hsize : size ≤ g.maxVmaBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64) (hmap : m.canMap base size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame)) :
    LinuxMemRel cfg (m.mapZero base size) os
      (LinuxMemFrag.fragPtsToUninit base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙ frame) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.empty_op] using
    linuxMemRel_mapZero_gen g false false (fun h => by cases h) hsize hnowrap hmap hrel

theorem linuxMemRel_mapZero_zero_at (g : VaGranularity) {base : BitVec 64} {size : Nat}
    {frame : LinuxMemFrag} (hsize : size ≤ g.maxVmaBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64) (hmap : m.canMap base size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame)) :
    LinuxMemRel cfg (m.mapZero base size) os
      (LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8) ⊙
        LinuxMemFrag.fragAnonRange base size ⊙ frame) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.empty_op] using
    linuxMemRel_mapZero_gen g true false (fun h => by cases h) hsize hnowrap hmap hrel

theorem linuxMemRel_mapZero_vma_at (g : VaGranularity) {base : BitVec 64} {size : Nat}
    {frame : LinuxMemFrag} (hpos : 0 < size) (hsize : size ≤ g.maxVmaBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64) (hmap : m.canMap base size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame)) :
    LinuxMemRel cfg (m.mapZero base size) os
      (LinuxMemFrag.fragPtsToUninit base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙
        LinuxMemFrag.fragVmaTokenAt g base size ⊙ frame) :=
  linuxMemRel_mapZero_gen g false true (fun _ => hpos) hsize hnowrap hmap hrel

theorem linuxMemRel_mapZero_zero_vma_at (g : VaGranularity) {base : BitVec 64} {size : Nat}
    {frame : LinuxMemFrag} (hpos : 0 < size) (hsize : size ≤ g.maxVmaBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64) (hmap : m.canMap base size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame)) :
    LinuxMemRel cfg (m.mapZero base size) os
      (LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8) ⊙
        LinuxMemFrag.fragAnonRange base size ⊙
        LinuxMemFrag.fragVmaTokenAt g base size ⊙ frame) :=
  linuxMemRel_mapZero_gen g true true (fun _ => hpos) hsize hnowrap hmap hrel

theorem linuxMemRel_mapZero_vma_large_gen (g : VaGranularity) (zeroInit : Bool)
    {base : BitVec 64} {size : Nat} {frame : LinuxMemFrag}
    (hpos : 0 < size) (hsize : size ≤ g.maxLargeVmaBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64) (hmap : m.canMap base size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt g (vmaTokenSlotCost g size) ⊙ frame)) :
    let fData := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit base size
    LinuxMemRel cfg (m.mapZero base size) os
      (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙
        LinuxMemFrag.fragVmaTokenAt g base size ⊙ frame) := by
  have hsb := g.maxLargeVmaBytes_le_2_36
  have hsize64 : size ≤ 2 ^ 64 := by omega
  have hva_in : VaSlotsRelCore cfg m
      ((LinuxMemFrag.fragVaSlotsAt g (vmaTokenSlotCost g size)).os.vaSlots • frame.os.vaSlots) :=
    hrel.2.2.2.2.2.2.2.2.2.2.2.1
  exact linuxMemRel_mapZero_core (zeroInit := zeroInit)
    (fVaOut := LinuxMemFrag.fragVmaTokenAt g base size) hsize64 hmap
    ⟨rfl, rfl, rfl⟩ (linuxMemRel_mono_right hrel)
    (vaSlotsRelCore_issue_vmaToken_large_at g hva_in hpos hsize hnowrap
      fun _ hout hp0 => LinuxMem.mapZero_perm_none_of_outside hnowrap hout hp0)

theorem linuxMemRel_mapZero_triple_gib2_gen (zeroInit : Bool)
    {base : BitVec 64} {size : Nat} {frame : LinuxMemFrag}
    (hsize : size ≤ 3 * VaGranularity.gib2.slotBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64) (hmap : m.canMap base size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt .gib2 4 ⊙ frame)) :
    let fData := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit base size
    LinuxMemRel cfg (m.mapZero base size) os
      (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ frame) := by
  have hsb : VaGranularity.gib2.slotBytes = 2 ^ 31 := rfl
  have hsize64 : size ≤ 2 ^ 64 := by omega
  have hva_in : VaSlotsRelCore cfg m ((LinuxMemFrag.fragVaSlotsAt .gib2 4).os.vaSlots • frame.os.vaSlots) :=
    hrel.2.2.2.2.2.2.2.2.2.2.2.1
  have h := linuxMemRel_mapZero_core (zeroInit := zeroInit) (fVaOut := {}) hsize64 hmap
    ⟨rfl, rfl, rfl⟩ (linuxMemRel_mono_right hrel) (by
      change VaSlotsRelCore cfg (m.mapZero base size) (Iris.UORA.unit • frame.os.vaSlots)
      rw [Iris.UORA.unit_left_id]
      exact vaSlotsRelCore_preserve_after_map3_gib2 hva_in hsize
        fun _ hout hp0 => LinuxMem.mapZero_perm_none_of_outside hnowrap hout hp0)
  simpa only [LinuxMemFrag.empty_op] using h

theorem linuxMemRel_mapZero_brk {lo hi oldPage newPage : Nat} {frame : LinuxMemFrag}
    (hlo : lo ≤ oldPage) (hgrow : oldPage < newPage) (hhi : newPage + BRK_GUARD_GAP ≤ hi)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragBrkUnmapped lo hi ⊙ frame)) :
    let growBytes := newPage - oldPage
    let base := BitVec.ofNat 64 oldPage
    newPage + BRK_GUARD_GAP ≤ cfg.vaLimit ∧
    base.toNat + growBytes ≤ cfg.vaLimit ∧
    m.canMap base (growBytes + BRK_GUARD_GAP) = true ∧
    LinuxMemRel cfg (m.mapZero base growBytes) os
      (LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate growBytes 0#8) ⊙
        LinuxMemFrag.fragAnonRange base growBytes ⊙
        LinuxMemFrag.fragBrkUnmapped newPage hi ⊙ frame) := by
  intro growBytes base
  have hva_in : VaSlotsRelCore cfg m ((LinuxMemFrag.fragBrkUnmapped lo hi).os.vaSlots • frame.os.vaSlots) :=
    hrel.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hhi_lim, hun_win⟩ := vaSlotsRelCore_brkWindow_extract hva_in
  have hlim48 := cfg.vaLimit_le
  have hguard_lim : newPage + BRK_GUARD_GAP ≤ cfg.vaLimit := by omega
  have hold_lt64 : oldPage < 2 ^ 64 := by omega
  have hbase_nat : base.toNat = oldPage := by
    dsimp only [base]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hbase_va : base.toNat + growBytes ≤ cfg.vaLimit := by rw [hbase_nat]; dsimp only [growBytes]; omega
  have hsize64 : growBytes ≤ 2 ^ 64 := by dsimp only [growBytes]; omega
  have hnowrap : base.toNat + growBytes ≤ 2 ^ 64 := by omega
  have hcanMap_guard : m.canMap base (growBytes + BRK_GUARD_GAP) = true := by
    refine LinuxMem.allPerm_of_pointwise fun i hi_lt => ?_
    let a := base + BitVec.ofNat 64 i
    have ha_nat : a.toNat = oldPage + i := by
      dsimp only [a]
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [growBytes] at hi_lt; omega),
        Nat.mod_eq_of_lt (by dsimp only [growBytes] at hi_lt; omega)]
    have hp0 : m.perm a = none := hun_win a (by omega) (by dsimp only [growBytes] at hi_lt; omega)
    show (!(m.perm a).mapped) = true; rw [hp0]; rfl
  have hcanMap_grow : m.canMap base growBytes = true := by
    unfold Mem.canMap at hcanMap_guard ⊢
    rw [LinuxMem.allPerm_add] at hcanMap_guard
    exact (Bool.and_eq_true _ _).mp hcanMap_guard |>.1
  refine ⟨hguard_lim, hbase_va, hcanMap_guard, ?_⟩
  refine linuxMemRel_mapZero_core (zeroInit := true)
    (fVaOut := LinuxMemFrag.fragBrkUnmapped newPage hi) hsize64 hcanMap_grow
    ⟨rfl, rfl, rfl⟩ (linuxMemRel_mono_right hrel) ?_
  refine vaSlotsRelCore_brkWindow_advance hva_in (by omega) (by omega) (Nat.le_refl hi) fun a ha_lo _ hp0 => ?_
  exact LinuxMem.mapZero_perm_none_of_outside hnowrap (Or.inr (by rw [hbase_nat]; dsimp only [growBytes]; omega)) hp0

/-- In-place `mapZero` after `unmapNonFrozen` on an already-mapped `[addr, addr + size)` range:
    consumes **zero** VA slots. -/
theorem linuxMemRel_mapZero_inplace (zeroInit : Bool) {addr : BitVec 64} {size : Nat}
    {frame : LinuxMemFrag}
    (hsize64 : size ≤ 2 ^ 64)
    (hall_mp : m.allPerm (·.mapped) addr size = true)
    (hcanMap1 : (m.unmapNonFrozen addr size).canMap addr size = true)
    (hvas0 : VaSlotsRelCore cfg m frame.os.vaSlots)
    (hrel1 : LinuxMemRel cfg (m.unmapNonFrozen addr size) os frame) :
    let fData := if zeroInit then LinuxMemFrag.fragPtsTo addr (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit addr size
    LinuxMemRel cfg ((m.unmapNonFrozen addr size).mapZero addr size) os
      (fData ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame) := by
  let m1 := m.unmapNonFrozen addr size
  let m2 := m1.mapZero addr size
  have hvas_out : VaSlotsRelCore cfg m2 (({} : LinuxMemFrag).os.vaSlots • frame.os.vaSlots) := by
    change VaSlotsRelCore cfg m2 (Iris.UORA.unit • frame.os.vaSlots)
    rw [Iris.UORA.unit_left_id]
    refine vaSlotsRelCore_mono_mem hvas0 fun a hp0 => ?_
    have hnidx : ¬ (a - addr).toNat < size := fun hidx => by
      have hmp := LinuxMem.pointwise_of_allPerm hall_mp hidx
      rw [LinuxMem.add_sub_toNat_cancel, hp0] at hmp
      cases hmp
    have hc : m2.cells a = m.cells a :=
      (LinuxMem.mapZero_cells_out m1 addr size hnidx).trans (LinuxMem.unmapNonFrozen_cells_out m addr size hnidx)
    simpa [Mem.perm, hc] using hp0
  simpa only [LinuxMemFrag.empty_op] using
    linuxMemRel_mapZero_core (m := m1) (zeroInit := zeroInit) (fVaOut := {}) hsize64 hcanMap1
      ⟨rfl, rfl, rfl⟩ hrel1 hvas_out

/-- Upgrade any `LinuxMemRel cfg (m0.mapZero base size) os` assertion from `fragPtsToUninit`
    to zero-filled `fragPtsTo base (.own 1) (List.replicate size 0#8)` when `m0.canMap base size = true`. -/
theorem linuxMemRel_upgrade_mapZero_zero {m0 : Memory} {base : BitVec 64} {size : Nat}
    {frame : LinuxMemFrag}
    (hsize64 : size ≤ 2 ^ 64)
    (hmap : m0.canMap base size = true)
    (hrel : LinuxMemRel cfg (m0.mapZero base size) os
      (LinuxMemFrag.fragPtsToUninit base size ⊙ frame)) :
    LinuxMemRel cfg (m0.mapZero base size) os
      (LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8) ⊙ frame) := by
  let bs : List (BitVec 8) := List.replicate size 0#8
  have hbs_len : bs.length = size := List.length_replicate
  have hbs64 : bs.length ≤ 2 ^ 64 := hbs_len ▸ hsize64
  refine linuxMemRel_of_mem_same_perm (f := LinuxMemFrag.fragPtsToUninit base size ⊙ frame)
    (fun _ => rfl) (fun _ => rfl) (keepsFrozen_refl _)
    rfl rfl (fun a c hc => ?_) hrel
  change (LinuxMemFrag.fragPtsTo base (.own 1) bs).dataMem a • frame.dataMem a = some c at hc
  by_cases hidx : (a - base).toNat < size
  · have hidx_bs : (a - base).toNat < bs.length := hbs_len.symm ▸ hidx
    have hfu : (LinuxMemFrag.fragPtsToUninit base size).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
      simp only [LinuxMemFrag.fragPtsToUninit, hsize64, hidx, ↓reduceIte]
    obtain ⟨hfr_none, hp_rw, hnlf⟩ := dataCellRel_op_excl_frame_none (m := m0.mapZero base size)
      (a := a) (tag := .uninit) (fc := frame.dataMem a) fun c0 hc0 => hrel.1 a c0 (by
        change (LinuxMemFrag.fragPtsToUninit base size).dataMem a • frame.dataMem a = some c0
        rw [hfu]; exact hc0)
    have hfp : (LinuxMemFrag.fragPtsTo base (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree ⟨0#8⟩)) := by
      simp only [LinuxMemFrag.fragPtsTo, hbs64, hidx_bs, ↓reduceIte, ↓reduceDIte, bs,
        List.getElem_replicate]
    rw [hfp, hfr_none] at hc; injection hc with hc_eq; subst hc_eq
    have hunm : (m0.perm a).mapped = false := by
      have hp := LinuxMem.pointwise_of_allPerm hmap hidx
      rw [LinuxMem.add_sub_toNat_cancel] at hp; simpa using hp
    have hr8 : (m0.mapZero base size).read8 a = 0#8 := by
      simp [Mem.read8, LinuxMem.mapZero_cells_in m0 base size hidx hunm]
    exact ⟨Iris.DFrac.valid_own_one, 0#8, rfl, hnlf, hr8, hp_rw⟩
  · have hidx_bs : ¬ (a - base).toNat < bs.length := hbs_len.symm ▸ hidx
    have hfu : (LinuxMemFrag.fragPtsToUninit base size).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsToUninit, hsize64, hidx, ↓reduceIte]
    have hfp : (LinuxMemFrag.fragPtsTo base (.own 1) bs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hbs64, hidx_bs, ↓reduceIte, ↓reduceDIte]
    rw [hfp] at hc
    exact hrel.1 a c (by
      change (LinuxMemFrag.fragPtsToUninit base size).dataMem a • frame.dataMem a = some c
      rw [hfu]; exact hc)

/-! ### `setPermNonFrozen` Frame Update (`fragDataExclCore`) -/

/-- Unified selector for exclusive `DataCellUR` ranges (`false` = `fragPtsToUninit`,
    `true` = `fragProtNone`). -/
@[expose] def fragDataExclCore (tag : Bool) (addr : BitVec 64) (size : Nat) : LinuxMemFrag :=
  if tag then LinuxMemFrag.fragProtNone addr size else LinuxMemFrag.fragPtsToUninit addr size

/-- Target `Perm` for `fragDataExclCore` (`false` = `Perm.rw`, `true` = `Perm.protNone`). -/
@[expose] def permOfTagCore (tag : Bool) : Perm :=
  if tag then Perm.protNone else Perm.rw

/-- `DataExclTag` for `fragDataExclCore` (`false` = `.uninit`, `true` = `.protNone`). -/
@[expose] def dataExclTagOfBoolCore (tag : Bool) : DataExclTag :=
  if tag then .protNone else .uninit

/-- Target `Perm` for any `DataExclTag`. -/
@[expose] def permOfDataExclTagCore : DataExclTag → Perm
  | .uninit | .lazyFree => Perm.rw
  | .protNone => Perm.protNone

/-- Frame-preserving `setPermNonFrozen` transition between `fragPtsToUninit` (`false`) and
    `fragProtNone` (`true`), also yielding `allPerm (!·.frozen)`, `allPerm (·.mapped)`,
    and `countRw`. -/
theorem linuxMemRel_setPermNonFrozen_excl {inTag outTag : Bool} {addr : BitVec 64} {size : Nat}
    {frame : LinuxMemFrag}
    (hsize64 : size ≤ 2 ^ 64)
    (hrel : LinuxMemRel cfg m os (fragDataExclCore inTag addr size ⊙ frame)) :
    m.allPerm (fun p => !p.frozen) addr size = true ∧
    m.allPerm (·.mapped) addr size = true ∧
    m.countRw addr size = (if inTag then 0 else size) ∧
    LinuxMemRel cfg (m.setPermNonFrozen addr size (permOfTagCore outTag)) os
      (fragDataExclCore outTag addr size ⊙ frame) := by
  let m' := m.setPermNonFrozen addr size (permOfTagCore outTag)
  have hfr_perm : ∀ a, (a - addr).toNat < size →
      frame.dataMem a = none ∧ m.perm a = some (permOfTagCore inTag) ∧ m.isLazyFree a = false := by
    intro a hidx
    have hin : (fragDataExclCore inTag addr size).dataMem a =
        some (.inl (.excl ⟨dataExclTagOfBoolCore inTag⟩)) := by
      cases inTag <;>
        simp only [fragDataExclCore, dataExclTagOfBoolCore, LinuxMemFrag.fragPtsToUninit,
          LinuxMemFrag.fragProtNone, Bool.false_eq_true, hsize64, hidx, ↓reduceIte]
    obtain ⟨hfr0, hdc⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a)
      (tag := dataExclTagOfBoolCore inTag) (fc := frame.dataMem a) fun c0 hc0 => hrel.1 a c0 (by
        change (fragDataExclCore inTag addr size).dataMem a • frame.dataMem a = some c0
        rw [hin]; exact hc0)
    cases inTag with
    | false => exact ⟨hfr0, hdc.1, hdc.2⟩
    | true => exact ⟨hfr0, hdc.1, hdc.2⟩
  have hpoint : ∀ i, i < size → m.perm (addr + BitVec.ofNat 64 i) = some (permOfTagCore inTag) :=
    fun i hi => (hfr_perm _ (by rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]; exact hi)).2.1
  have hall_nf : m.allPerm (fun p => !p.frozen) addr size = true :=
    LinuxMem.allPerm_of_pointwise fun i hi => by rw [hpoint i hi]; cases inTag <;> rfl
  have hall_mp : m.allPerm (·.mapped) addr size = true :=
    LinuxMem.allPerm_of_pointwise fun i hi => by rw [hpoint i hi]; cases inTag <;> rfl
  have hcnt : m.countRw addr size = (if inTag then 0 else size) := by
    cases inTag with
    | false => exact LinuxMem.countRw_eq_len_of_pointwise hpoint
    | true => exact LinuxMem.countRw_eq_zero_of_pointwise fun i hi => by rw [hpoint i hi]; rfl
  refine ⟨hall_nf, hall_mp, hcnt, ?_⟩
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  have hcode_eq : (fragDataExclCore outTag addr size ⊙ frame).codeMem =
      (fragDataExclCore inTag addr size ⊙ frame).codeMem := by
    cases inTag <;> cases outTag <;> rfl
  have hos_eq : (fragDataExclCore outTag addr size ⊙ frame).os =
      (fragDataExclCore inTag addr size ⊙ frame).os := by
    cases inTag <;> cases outTag <;> rfl
  refine ⟨?_,
    (by
      rw [hcode_eq]
      exact LinuxMem.codeMem_rel_of_keepsFrozen
        (LinuxMem.setPermNonFrozen_keepsFrozen m addr size (permOfTagCore outTag)) hc),
    (by
      rw [hos_eq]
      intro a ag hag
      obtain ⟨heq, han⟩ := ha a ag hag
      refine ⟨heq, fun hmp => ?_⟩
      rw [LinuxMem.setPermNonFrozen_isAnon]
      exact han (by rwa [← LinuxMem.setPermNonFrozen_mapped m addr size (permOfTagCore outTag) a])),
    hos_eq ▸ hbrk, hos_eq ▸ hphys, hos_eq ▸ hfds, hos_eq ▸ hfdc,
    hos_eq ▸ hsi, hos_eq ▸ hso, hos_eq ▸ hse, hos_eq ▸ hfs,
    hos_eq ▸ vaSlotsRelCore_mono_mem hva
      (fun _ hp0 => LinuxMem.setPermNonFrozen_perm_none_mono m addr size _ hp0),
    hos_eq ▸ hsa, hos_eq ▸ hsas, hos_eq ▸ hsm, hos_eq ▸ hsp⟩
  intro a c hca
  change (fragDataExclCore outTag addr size).dataMem a • frame.dataMem a = some c at hca
  by_cases hidx : (a - addr).toNat < size
  · obtain ⟨hfr0, hp_in, hnlf_in⟩ := hfr_perm a hidx
    have hout : (fragDataExclCore outTag addr size).dataMem a =
        some (.inl (.excl ⟨dataExclTagOfBoolCore outTag⟩)) := by
      cases outTag <;>
        simp only [fragDataExclCore, dataExclTagOfBoolCore, LinuxMemFrag.fragPtsToUninit,
          LinuxMemFrag.fragProtNone, Bool.false_eq_true, hsize64, hidx, ↓reduceIte]
    rw [hout, hfr0] at hca; injection hca with hc_eq; subst hc_eq
    have hmp : (m.perm a).mapped = true := by rw [hp_in]; cases inTag <;> rfl
    have hnf : (m.perm a).frozen = false := by rw [hp_in]; cases inTag <;> rfl
    cases outTag <;>
      exact ⟨by
        rw [LinuxMem.setPermNonFrozen_perm]
        simp only [hidx, hmp, hnf, permOfTagCore, decide_true, Bool.not_false, Bool.and_self,
          Bool.false_eq_true, ↓reduceIte],
        by rw [LinuxMem.setPermNonFrozen_isLazyFree]; exact hnlf_in⟩
  · have hout : (fragDataExclCore outTag addr size).dataMem a = none := by
      cases outTag <;>
        simp only [fragDataExclCore, LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragProtNone,
          Bool.false_eq_true, hsize64, hidx, ↓reduceIte]
    have hin : (fragDataExclCore inTag addr size).dataMem a = none := by
      cases inTag <;>
        simp only [fragDataExclCore, LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragProtNone,
          Bool.false_eq_true, hsize64, hidx, ↓reduceIte]
    rw [hout] at hca
    exact LinuxMem.dataCellRel_congr_cells
      (LinuxMem.setPermNonFrozen_cells_out m addr size (permOfTagCore outTag) hidx)
      (hd a c (by change (fragDataExclCore inTag addr size).dataMem a • frame.dataMem a = some c; rw [hin]; exact hca))

/-! ### Composable `RawMunmapRegionCore` & `unmapNonFrozen` Frame Update -/

/-- Composable architecture-neutral region witness over `[addr, addr + size)` with writable
    physical-byte count `refund` (`countRw addr size = refund`), covering `fragPtsToUninit`,
    `fragLazyFree`, `fragProtNone`, full `fragPtsTo`, and contiguous concatenations. -/
inductive RawMunmapRegionCore : LinuxMemFrag → BitVec 64 → Nat → Nat → Prop where
  | zero (addr : BitVec 64) :
      RawMunmapRegionCore {} addr 0 0
  | uninit (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegionCore (LinuxMemFrag.fragPtsToUninit addr len) addr len len
  | lazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegionCore (LinuxMemFrag.fragLazyFree addr len) addr len len
  | protNone (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegionCore (LinuxMemFrag.fragProtNone addr len) addr len 0
  | ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
      RawMunmapRegionCore (LinuxMemFrag.fragPtsTo addr (.own 1) bs) addr bs.length bs.length
  | sep {f1 f2 : LinuxMemFrag} {addr : BitVec 64} {n1 n2 r1 r2 : Nat}
      (h1 : RawMunmapRegionCore f1 addr n1 r1)
      (h2 : RawMunmapRegionCore f2 (addr + BitVec.ofNat 64 n1) n2 r2)
      (hsum : n1 + n2 ≤ 2 ^ 64) :
      RawMunmapRegionCore (f1 ⊙ f2) addr (n1 + n2) (r1 + r2)

theorem rawMunmapRegionCore_bounds {f : LinuxMemFrag} {addr : BitVec 64} {size refund : Nat}
    (h : RawMunmapRegionCore f addr size refund) :
    size ≤ 2 ^ 64 ∧ refund ≤ size := by
  induction h with
  | zero => omega
  | uninit _ _ hlen => exact ⟨hlen, Nat.le_refl _⟩
  | lazyFree _ _ hlen => exact ⟨hlen, Nat.le_refl _⟩
  | protNone _ _ hlen => exact ⟨hlen, Nat.zero_le _⟩
  | ptsTo _ _ hlen => exact ⟨hlen, Nat.le_refl _⟩
  | sep _ _ hsum ih1 ih2 => exact ⟨hsum, by omega⟩

/-- Internal characterization of a pure exclusive-data fragment covering `[addr, addr + size)`. -/
structure IsExclDataFragCore (g : LinuxMemFrag) (addr : BitVec 64) (size : Nat) : Prop where
  hsize     : size ≤ 2 ^ 64
  hcode     : g.codeMem = fun _ => none
  hos       : g.os = {}
  hdata_in  : ∀ a, (a - addr).toNat < size → ∃ tag : DataExclTag, g.dataMem a = some (.inl (.excl ⟨tag⟩))
  hdata_out : ∀ a, ¬ (a - addr).toNat < size → g.dataMem a = none

theorem isExclDataFragCore_of_rawMunmapRegionCore {f frame : LinuxMemFrag}
    {addr : BitVec 64} {size refund : Nat}
    (hr : RawMunmapRegionCore f addr size refund)
    (hrel : LinuxMemRel cfg m os (f ⊙ frame)) :
    ∃ g : LinuxMemFrag,
      IsExclDataFragCore g addr size ∧
      m.countRw addr size = refund ∧
      LinuxMemRel cfg m os (g ⊙ frame) := by
  induction hr generalizing frame with
  | zero addr =>
    exact ⟨{}, ⟨by omega, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩,
      rfl, hrel⟩
  | uninit addr len hlen =>
    obtain ⟨_, _, hcnt, _⟩ := linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := false) hlen hrel
    exact ⟨LinuxMemFrag.fragPtsToUninit addr len,
      ⟨hlen, rfl, rfl, fun a hlt => ⟨.uninit, by simp only [LinuxMemFrag.fragPtsToUninit, hlen, hlt, ↓reduceIte]⟩,
        fun a hnlt => by simp only [LinuxMemFrag.fragPtsToUninit, hlen, hnlt, ↓reduceIte]⟩,
      by simpa using hcnt, hrel⟩
  | lazyFree addr len hlen =>
    have hlf := (linuxMemRel_lazyFree_perm (linuxMemRel_mono_left hrel)).2
    have hcnt : m.countRw addr len = len :=
      LinuxMem.countRw_eq_len_of_pointwise fun i hi =>
        hlf _ (by rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]; exact hi)
    exact ⟨LinuxMemFrag.fragLazyFree addr len,
      ⟨hlen, rfl, rfl, fun a hlt => ⟨.lazyFree, by simp only [LinuxMemFrag.fragLazyFree, hlen, hlt, ↓reduceIte]⟩,
        fun a hnlt => by simp only [LinuxMemFrag.fragLazyFree, hlen, hnlt, ↓reduceIte]⟩,
      hcnt, hrel⟩
  | protNone addr len hlen =>
    obtain ⟨_, _, hcnt, _⟩ := linuxMemRel_setPermNonFrozen_excl (inTag := true) (outTag := true) hlen hrel
    exact ⟨LinuxMemFrag.fragProtNone addr len,
      ⟨hlen, rfl, rfl, fun a hlt => ⟨.protNone, by simp only [LinuxMemFrag.fragProtNone, hlen, hlt, ↓reduceIte]⟩,
        fun a hnlt => by simp only [LinuxMemFrag.fragProtNone, hlen, hnlt, ↓reduceIte]⟩,
      by simpa using hcnt, hrel⟩
  | ptsTo addr bs hlen =>
    have hrel_u := linuxMemRel_ptsTo_to_uninit hlen hrel
    obtain ⟨_, _, hcnt, _⟩ := linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := false) hlen hrel_u
    exact ⟨LinuxMemFrag.fragPtsToUninit addr bs.length,
      ⟨hlen, rfl, rfl, fun a hlt => ⟨.uninit, by simp only [LinuxMemFrag.fragPtsToUninit, hlen, hlt, ↓reduceIte]⟩,
        fun a hnlt => by simp only [LinuxMemFrag.fragPtsToUninit, hlen, hnlt, ↓reduceIte]⟩,
      by simpa using hcnt, hrel_u⟩
  | @sep f1 f2 addr n1 n2 r1 r2 _ _ hsum ih1 ih2 =>
    have hrel1_in : LinuxMemRel cfg m os (f1 ⊙ (f2 ⊙ frame)) := by
      rwa [show f1 ⊙ (f2 ⊙ frame) = (f1 ⊙ f2) ⊙ frame by ac_rfl]
    obtain ⟨g1, hg1, hcnt1, hrel1⟩ := ih1 hrel1_in
    have hrel2_in : LinuxMemRel cfg m os (f2 ⊙ (g1 ⊙ frame)) := by
      rwa [show f2 ⊙ (g1 ⊙ frame) = g1 ⊙ (f2 ⊙ frame) by ac_rfl]
    obtain ⟨g2, hg2, hcnt2, hrel2⟩ := ih2 hrel2_in
    refine ⟨g1 ⊙ g2, ?_, by rw [LinuxMem.countRw_add, hcnt1, hcnt2], by
      rwa [show (g1 ⊙ g2) ⊙ frame = g2 ⊙ (g1 ⊙ frame) by ac_rfl]⟩
    refine ⟨hsum,
      by funext a; change g1.codeMem a • g2.codeMem a = none; rw [hg1.hcode, hg2.hcode]; rfl,
      by change g1.os • g2.os = {}; rw [hg1.hos, hg2.hos, LinuxUR.empty_op],
      fun a hlt => ?_, fun a hnlt => ?_⟩
    · have hiff := LinuxMem.sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) hsum
      by_cases hlt1 : (a - addr).toNat < n1
      · obtain ⟨tag, ht1⟩ := hg1.hdata_in a hlt1
        have ht2 := hg2.hdata_out a (by rw [hiff]; omega)
        refine ⟨tag, ?_⟩; change g1.dataMem a • g2.dataMem a = _; rw [ht1, ht2]; rfl
      · obtain ⟨tag, ht2⟩ := hg2.hdata_in a (by rw [hiff]; omega)
        have ht1 := hg1.hdata_out a hlt1
        refine ⟨tag, ?_⟩; change g1.dataMem a • g2.dataMem a = _; rw [ht1, ht2]; rfl
    · have hiff := LinuxMem.sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) hsum
      change g1.dataMem a • g2.dataMem a = none
      rw [hg1.hdata_out a (by omega), hg2.hdata_out a (by rw [hiff]; omega)]; rfl

/-- Frame-preserving `unmapNonFrozen` soundness for any `RawMunmapRegionCore`: establishes
    that `[addr, addr + size)` is non-frozen and fully mapped, has writable count `refund`,
    becomes unmapped (`canMap` + pointwise `perm = none`) after `unmapNonFrozen`, preserves
    `VaSlotsRelCore cfg m frame.os.vaSlots`, and leaves `LinuxMemRel cfg (m.unmapNonFrozen addr size) os frame`. -/
theorem linuxMemRel_unmapNonFrozen_region {f frame : LinuxMemFrag}
    {addr : BitVec 64} {size refund : Nat}
    (hr : RawMunmapRegionCore f addr size refund)
    (hrel : LinuxMemRel cfg m os (f ⊙ frame)) :
    size ≤ 2 ^ 64 ∧
    refund ≤ size ∧
    m.allPerm (fun p => !p.frozen) addr size = true ∧
    m.allPerm (·.mapped) addr size = true ∧
    m.countRw addr size = refund ∧
    (m.unmapNonFrozen addr size).canMap addr size = true ∧
    (∀ a, (a - addr).toNat < size → (m.unmapNonFrozen addr size).perm a = none) ∧
    (∀ a, m.perm a = none → (m.unmapNonFrozen addr size).perm a = none) ∧
    VaSlotsRelCore cfg m frame.os.vaSlots ∧
    LinuxMemRel cfg (m.unmapNonFrozen addr size) os frame := by
  obtain ⟨hsize64, href_le⟩ := rawMunmapRegionCore_bounds hr
  obtain ⟨g, hg, hcnt, hrel_g⟩ := isExclDataFragCore_of_rawMunmapRegionCore hr hrel
  have hr_only_g := linuxMemRel_mono_left hrel_g
  have hpoint_a : ∀ a, (a - addr).toNat < size →
      ∃ tag : DataExclTag, m.perm a = some (permOfDataExclTagCore tag) := by
    intro a hidx
    obtain ⟨tag, hga⟩ := hg.hdata_in a hidx
    have hdc := hr_only_g.1 a _ hga
    refine ⟨tag, ?_⟩
    cases tag with
    | uninit => exact hdc.1
    | protNone => exact hdc.1
    | lazyFree => exact hdc
  have hpoint : ∀ i, i < size → ∃ tag : DataExclTag,
      m.perm (addr + BitVec.ofNat 64 i) = some (permOfDataExclTagCore tag) :=
    fun i hi => hpoint_a _ (by rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]; exact hi)
  have hall_nf : m.allPerm (fun p => !p.frozen) addr size = true :=
    LinuxMem.allPerm_of_pointwise fun i hi => by obtain ⟨tag, hp⟩ := hpoint i hi; rw [hp]; cases tag <;> rfl
  have hall_mp : m.allPerm (·.mapped) addr size = true :=
    LinuxMem.allPerm_of_pointwise fun i hi => by obtain ⟨tag, hp⟩ := hpoint i hi; rw [hp]; cases tag <;> rfl
  let m' := m.unmapNonFrozen addr size
  have hunmap_in : ∀ a, (a - addr).toNat < size → m'.perm a = none := by
    intro a hidx
    obtain ⟨tag, hp⟩ := hpoint_a a hidx
    have hnf : (m.perm a).frozen = false := by rw [hp]; cases tag <;> rfl
    simp [m', Mem.perm, LinuxMem.unmapNonFrozen_cells_in m addr size hidx hnf]
  have hcanMap : m'.canMap addr size = true :=
    LinuxMem.allPerm_of_pointwise fun i hi => by
      rw [hunmap_in _ (by rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]; exact hi)]; rfl
  have hunmap_mono : ∀ a, m.perm a = none → m'.perm a = none :=
    fun _ hp0 => LinuxMem.unmapNonFrozen_perm_none_mono m addr size hp0
  rcases hrel_g with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  have hcode_eq : (g ⊙ frame).codeMem = frame.codeMem := by
    funext a; change g.codeMem a • frame.codeMem a = _; rw [hg.hcode]; rfl
  have hos_eq : (g ⊙ frame).os = frame.os := by
    change g.os • frame.os = _; rw [hg.hos, LinuxUR.empty_op]
  rw [hos_eq] at ha hbrk hphys hfds hfdc hsi hso hse hfs hva hsa hsas hsm hsp
  rw [hcode_eq] at hc
  refine ⟨hsize64, href_le, hall_nf, hall_mp, hcnt, hcanMap, hunmap_in, hunmap_mono, hva, ?_⟩
  refine ⟨?_,
    LinuxMem.codeMem_rel_of_keepsFrozen (LinuxMem.unmapNonFrozen_keepsFrozen m addr size) hc,
    ?_, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs,
    vaSlotsRelCore_mono_mem hva hunmap_mono, hsa, hsas, hsm, hsp⟩
  · -- `dataMem`
    intro a c hca
    by_cases hidx : (a - addr).toNat < size
    · obtain ⟨tag, hga⟩ := hg.hdata_in a hidx
      obtain ⟨hfr0, _⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a) (tag := tag)
        (fc := frame.dataMem a) fun c0 hc0 => hd a c0 (by
          change g.dataMem a • frame.dataMem a = some c0; rw [hga]; exact hc0)
      rw [hfr0] at hca; cases hca
    · have hdc : DataCellRel m a c := hd a c (by
        change g.dataMem a • frame.dataMem a = some c; rw [hg.hdata_out a hidx]; exact hca)
      exact LinuxMem.dataCellRel_congr_cells (LinuxMem.unmapNonFrozen_cells_out m addr size hidx) hdc
  · -- `anonMem`
    intro a ag hag
    obtain ⟨heq, han⟩ := ha a ag hag
    refine ⟨heq, fun hmp => ?_⟩
    by_cases hidx : (a - addr).toNat < size
    · rw [hunmap_in a hidx] at hmp; cases hmp
    · have hc_eq := LinuxMem.unmapNonFrozen_cells_out m addr size hidx
      have hmp0 : (m.perm a).mapped = true := by simpa [m', Mem.perm, hc_eq] using hmp
      simpa [m', Mem.isAnon, hc_eq] using han hmp0

end LinuxMemRelVm

/-! ## 4. ISA-Agnostic `LinuxSyscallStep` Theorems for `AsmCore.execBrk` -/

/-- `brk` query (`args.a0 = 0#64` or `args.a0 < brkStart`): returns `curBrk` with memory and
    `fragBrk` unchanged. -/
theorem linuxStep_brk_query (env : LinuxSyscallEnv) {args : SyscallArgs}
    {brkStart curBrk : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hq : args.a0 = 0#64 ∨ args.a0.ult brkStart = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk) onExit onOom
      (fun ret fPost => ret = curBrk ∧ fPost = LinuxMemFrag.fragBrk brkStart curBrk) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hbs, hcur⟩ := linuxMemRel_brk_eq hrel
  have hcond : (args.a0 == 0#64 || args.a0.ult brkStart) = true := by
    rcases hq with h0 | hlt
    · simp [h0]
    · simp [hlt]
  have hres : AsmCore.execBrk env.abi args m os = SyscallResult.retVal m os curBrk := by
    simp only [AsmCore.execBrk, hbs, hcur, hcond, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragBrk brkStart curBrk, fun _ h => h, rfl, rfl⟩

/-- `brk` non-shrinking adjustment (`args.a0 ≠ 0`, `brkStart ≤ args.a0`,
    `pageAlignUp curBrk ≤ pageAlignUp args.a0`, `growBytes ≤ g.maxVmaBytes`):
    disjunctively either succeeds (updating `fragBrk` to `args.a0`, mapping `[oldPage, newPage)` as
    `fragPtsToUninit ⊙ fragAnonRange`, and returning `args.a0`) OR fails on guard-gap collision
    (preserving `fragBrk`, `fragPhysMem`, and `fragVaSlotsAt g 2` and returning `curBrk`). -/
theorem linuxStep_brk_at (env : LinuxSyscallEnv) (g : VaGranularity) {args : SyscallArgs}
    {brkStart curBrk : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hne0 : args.a0 ≠ 0#64)
    (hge_start : args.a0.ult brkStart = false)
    (hnosh : pageAlignUp curBrk.toNat ≤ pageAlignUp args.a0.toNat)
    (hgrow_le : pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat ≤ g.maxVmaBytes) :
    let oldPage := pageAlignUp curBrk.toNat
    let newPage := pageAlignUp args.a0.toNat
    let growBytes := newPage - oldPage
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk ⊙
        LinuxMemFrag.fragPhysMem growBytes ⊙
        LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        (ret = args.a0 ∧
          fPost = LinuxMemFrag.fragBrk brkStart args.a0 ⊙
            LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
            LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes) ∨
        (ret = curBrk ∧
          fPost = LinuxMemFrag.fragBrk brkStart curBrk ⊙
            LinuxMemFrag.fragPhysMem growBytes ⊙
            LinuxMemFrag.fragVaSlotsAt g 2)) := by
  intro oldPage newPage growBytes
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hbs, hcur⟩ := linuxMemRel_brk_eq (linuxMemRel_mono_left hrel)
  have hphys_le : growBytes ≤ os.physMemAvail :=
    linuxMemRel_physBudget_le (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  have hq_f : (args.a0 == 0#64 || args.a0.ult brkStart) = false := by
    simp [beq_eq_false_iff_ne.mpr hne0, hge_start]
  by_cases hsame : newPage = oldPage
  · have hgrow0 : growBytes = 0 := by dsimp only [growBytes]; omega
    have hres : AsmCore.execBrk env.abi args m os =
        SyscallResult.retVal m (os.setBrk args.a0) args.a0 := by
      have hsame' : (pageAlignUp args.a0.toNat == pageAlignUp curBrk.toNat) = true := beq_iff_eq.mpr hsame
      simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit, hsig.2.2, hbs, hcur, hq_f, hsame',
        Bool.false_eq_true, ↓reduceIte]
    rw [hres]
    refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
      LinuxMemFrag.fragBrk brkStart args.a0 ⊙
        LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
        LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes,
      fun frame hfr => ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [hgrow0, LinuxMemFrag.fragPhysMem_zero] at hfr
    rw [hgrow0, LinuxMemFrag.fragPtsToUninit_zero, LinuxMemFrag.fragAnonRange_zero, LinuxMemFrag.op_empty, LinuxMemFrag.op_empty]
    have h1 : LinuxMemRel env.cfg m os
        (LinuxMemFrag.fragBrk brkStart curBrk ⊙ (frame ⊙ LinuxMemFrag.fragVaSlotsAt g 2)) := by
      rwa [show LinuxMemFrag.fragBrk brkStart curBrk ⊙ (frame ⊙ LinuxMemFrag.fragVaSlotsAt g 2) =
        (LinuxMemFrag.fragBrk brkStart curBrk ⊙ {} ⊙ LinuxMemFrag.fragVaSlotsAt g 2) ⊙ frame by
          rw [LinuxMemFrag.empty_op]; ac_rfl]
    have h2 := linuxMemRel_upd_brk (brk' := args.a0) h1
    exact linuxMemRel_mono_left (by
      rwa [show (LinuxMemFrag.fragBrk brkStart args.a0 ⊙ frame) ⊙ LinuxMemFrag.fragVaSlotsAt g 2 =
        LinuxMemFrag.fragBrk brkStart args.a0 ⊙ (frame ⊙ LinuxMemFrag.fragVaSlotsAt g 2) by ac_rfl])
  · have hne_pg : (newPage == oldPage) = false := beq_eq_false_iff_ne.mpr hsame
    have hnlt_pg : ¬ newPage < oldPage := by omega
    by_cases hguard : newPage + BRK_GUARD_GAP ≤ env.cfg.vaLimit ∧
        m.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) = true
    · obtain ⟨hva_lim, hcanMap_g⟩ := hguard
      have hlim48 := env.cfg.vaLimit_le
      have hcanMap : m.canMap (BitVec.ofNat 64 oldPage) growBytes = true := by
        unfold Mem.canMap at hcanMap_g ⊢
        rw [LinuxMem.allPerm_add] at hcanMap_g
        exact (Bool.and_eq_true _ _).mp hcanMap_g |>.1
      have hold_lt64 : oldPage < 2 ^ 64 := by omega
      have hbase_nat : (BitVec.ofNat 64 oldPage).toNat = oldPage := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
      have hbase_va : (BitVec.ofNat 64 oldPage).toNat + growBytes ≤ env.cfg.vaLimit := by
        rw [hbase_nat]; dsimp only [growBytes]; omega
      have hnowrap : (BitVec.ofNat 64 oldPage).toNat + growBytes ≤ 2 ^ 64 := by omega
      have hres : AsmCore.execBrk env.abi args m os =
          SyscallResult.retVal (m.mapZero (BitVec.ofNat 64 oldPage) growBytes)
            (((os.setBrk args.a0).setPhysMemAvail (os.physMemAvail - growBytes)).setVmAccounting
              (os.totalVm + growBytes) (os.dataVm + growBytes)) args.a0 := by
        have hne_pg' : (pageAlignUp args.a0.toNat == pageAlignUp curBrk.toNat) = false := hne_pg
        have hnlt_pg' : ¬ pageAlignUp args.a0.toNat < pageAlignUp curBrk.toNat := hnlt_pg
        have hva_lim' : pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ env.cfg.vaLimit := hva_lim
        have hcanMap_g' : m.canMap (BitVec.ofNat 64 (pageAlignUp curBrk.toNat))
            (pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat + BRK_GUARD_GAP) = true := hcanMap_g
        have hphys_le' : pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat ≤ os.physMemAvail := hphys_le
        simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit,
          LinuxOsState.rlimitAsExceeded, LinuxOsState.rlimitDataExceeded, hsig.2.2,
          hbs, hcur, env.vaLimit_eq, hq_f, hne_pg', hnlt_pg',
          hva_lim', hcanMap_g', hphys_le', decide_true, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hres]
      refine ⟨LinuxMem.mapZero_keepsFrozen m _ _, rfl, rfl, rfl,
        LinuxMem.mapZero_userVaMapped (by omega) hva hbase_va, hsig,
        LinuxMemFrag.fragBrk brkStart args.a0 ⊙
          LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
          LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes,
        fun frame hfr => ?_, Or.inl ⟨rfl, rfl⟩⟩
      have h1 := linuxMemRel_upd_brk (brk' := args.a0) (by
        rwa [show LinuxMemFrag.fragBrk brkStart curBrk ⊙
            (LinuxMemFrag.fragPhysMem growBytes ⊙ LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame) =
          (LinuxMemFrag.fragBrk brkStart curBrk ⊙ LinuxMemFrag.fragPhysMem growBytes ⊙
            LinuxMemFrag.fragVaSlotsAt g 2) ⊙ frame by ac_rfl])
      have h2 := linuxMemRel_mapZero_at g hgrow_le hnowrap hcanMap (by
        rwa [show LinuxMemFrag.fragVaSlotsAt g 2 ⊙
            (LinuxMemFrag.fragPhysMem growBytes ⊙ LinuxMemFrag.fragBrk brkStart args.a0 ⊙ frame) =
          LinuxMemFrag.fragBrk brkStart args.a0 ⊙
            (LinuxMemFrag.fragPhysMem growBytes ⊙ LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame) by ac_rfl])
      have h3 := (linuxMemRel_sub_physBudget (n := growBytes) (by
        rwa [show LinuxMemFrag.fragPhysMem growBytes ⊙
            ((LinuxMemFrag.fragBrk brkStart args.a0 ⊙
              LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
              LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes) ⊙ frame) =
          LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
            LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes ⊙
            (LinuxMemFrag.fragPhysMem growBytes ⊙ LinuxMemFrag.fragBrk brkStart args.a0 ⊙ frame) by ac_rfl])).2
      exact h3
    · have hfail : (!decide (newPage + BRK_GUARD_GAP ≤ env.cfg.vaLimit) ||
          !m.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP)) = true := by
        by_cases h1 : newPage + BRK_GUARD_GAP ≤ env.cfg.vaLimit
        · have h2 : m.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) = false :=
            Bool.eq_false_iff.mpr fun ht => hguard ⟨h1, ht⟩
          simp [h1, h2]
        · simp [h1]
      have hres : AsmCore.execBrk env.abi args m os = SyscallResult.retVal m os curBrk := by
        have hne_pg' : (pageAlignUp args.a0.toNat == pageAlignUp curBrk.toNat) = false := hne_pg
        have hnlt_pg' : ¬ pageAlignUp args.a0.toNat < pageAlignUp curBrk.toNat := hnlt_pg
        have hfail' : (!decide (pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ env.cfg.vaLimit) ||
            !m.canMap (BitVec.ofNat 64 (pageAlignUp curBrk.toNat))
              (pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat + BRK_GUARD_GAP)) = true := hfail
        simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit, hsig.2.2,
          hbs, hcur, env.vaLimit_eq, hq_f, hne_pg', hnlt_pg',
          hfail', Bool.false_eq_true, ↓reduceIte]
      rw [hres]
      exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
        LinuxMemFrag.fragBrk brkStart curBrk ⊙
          LinuxMemFrag.fragPhysMem growBytes ⊙
          LinuxMemFrag.fragVaSlotsAt g 2,
        fun _ h => h, Or.inr ⟨rfl, rfl⟩⟩

/-- Deterministic same-page `brk` adjustment (`args.a0 ≠ 0`, `brkStart ≤ args.a0`,
    `pageAlignUp args.a0 = pageAlignUp curBrk`): updates `fragBrk` to `args.a0` and returns
    `args.a0` at zero physical-memory or VA-slot cost. -/
theorem linuxStep_brk_same_det (env : LinuxSyscallEnv) {args : SyscallArgs}
    {brkStart curBrk : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hne0 : args.a0 ≠ 0#64)
    (hge_start : args.a0.ult brkStart = false)
    (hsame_pg : pageAlignUp args.a0.toNat = pageAlignUp curBrk.toNat) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk) onExit onOom
      (fun ret fPost => ret = args.a0 ∧ fPost = LinuxMemFrag.fragBrk brkStart args.a0) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hbs, hcur⟩ := linuxMemRel_brk_eq hrel
  have hq_f : (args.a0 == 0#64 || args.a0.ult brkStart) = false := by
    simp [beq_eq_false_iff_ne.mpr hne0, hge_start]
  have hres : AsmCore.execBrk env.abi args m os =
      SyscallResult.retVal m (os.setBrk args.a0) args.a0 := by
    simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit, hsig.2.2, hbs, hcur, hq_f,
      beq_iff_eq.mpr hsame_pg, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragBrk brkStart args.a0,
    fun _ hfr => linuxMemRel_upd_brk (brk' := args.a0) hfr, rfl, rfl⟩

/-- Exclusive deterministic zero-filled `brk` growth: when `lo ≤ oldPage`, `oldPage < newPage`,
    and `newPage + BRK_GUARD_GAP ≤ hi` inside `fragBrkUnmapped lo hi`, `execBrk` deterministically
    succeeds (returning `args.a0`, updating `fragBrk` to `args.a0`, advancing `fragBrkUnmapped
    newPage hi`, consuming `fragPhysMem growBytes`, and yielding zero-initialized `fragPtsTo` +
    `fragAnonRange`). -/
theorem linuxStep_brk_grow_zero_det (env : LinuxSyscallEnv) {args : SyscallArgs}
    {brkStart curBrk : BitVec 64} {lo hi : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hne0 : args.a0 ≠ 0#64)
    (hge_start : args.a0.ult brkStart = false)
    (hlo : lo ≤ pageAlignUp curBrk.toNat)
    (hgrow : pageAlignUp curBrk.toNat < pageAlignUp args.a0.toNat)
    (hhi : pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ hi) :
    let oldPage := pageAlignUp curBrk.toNat
    let newPage := pageAlignUp args.a0.toNat
    let growBytes := newPage - oldPage
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk ⊙
        LinuxMemFrag.fragBrkUnmapped lo hi ⊙
        LinuxMemFrag.fragPhysMem growBytes) onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = LinuxMemFrag.fragBrk brkStart args.a0 ⊙
          LinuxMemFrag.fragBrkUnmapped newPage hi ⊙
          LinuxMemFrag.fragPtsTo (BitVec.ofNat 64 oldPage) (.own 1) (List.replicate growBytes 0#8) ⊙
          LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes) := by
  intro oldPage newPage growBytes
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hbs, hcur⟩ := linuxMemRel_brk_eq (linuxMemRel_mono_left hrel)
  have hphys_le : growBytes ≤ os.physMemAvail :=
    linuxMemRel_physBudget_le (linuxMemRel_mono_right (linuxMemRel_mono_right hrel))
  obtain ⟨hva_lim, hbase_va, hcanMap_g, _⟩ := linuxMemRel_mapZero_brk hlo hgrow hhi (by
    rwa [show LinuxMemFrag.fragBrkUnmapped lo hi ⊙
        (LinuxMemFrag.fragBrk brkStart curBrk ⊙ LinuxMemFrag.fragPhysMem growBytes) =
      LinuxMemFrag.fragBrk brkStart curBrk ⊙ LinuxMemFrag.fragBrkUnmapped lo hi ⊙
        LinuxMemFrag.fragPhysMem growBytes by ac_rfl])
  have hlim48 := env.cfg.vaLimit_le
  have hq_f : (args.a0 == 0#64 || args.a0.ult brkStart) = false := by
    simp [beq_eq_false_iff_ne.mpr hne0, hge_start]
  have hne_pg : (newPage == oldPage) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hnlt_pg : ¬ newPage < oldPage := by omega
  have hres : AsmCore.execBrk env.abi args m os =
      SyscallResult.retVal (m.mapZero (BitVec.ofNat 64 oldPage) growBytes)
        (((os.setBrk args.a0).setPhysMemAvail (os.physMemAvail - growBytes)).setVmAccounting
          (os.totalVm + growBytes) (os.dataVm + growBytes)) args.a0 := by
    have hne_pg' : (pageAlignUp args.a0.toNat == pageAlignUp curBrk.toNat) = false := hne_pg
    have hnlt_pg' : ¬ pageAlignUp args.a0.toNat < pageAlignUp curBrk.toNat := hnlt_pg
    have hva_lim' : pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ env.cfg.vaLimit := hva_lim
    have hcanMap_g' : m.canMap (BitVec.ofNat 64 (pageAlignUp curBrk.toNat))
        (pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat + BRK_GUARD_GAP) = true := hcanMap_g
    have hphys_le' : pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat ≤ os.physMemAvail := hphys_le
    simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit,
      LinuxOsState.rlimitAsExceeded, LinuxOsState.rlimitDataExceeded, hsig.2.2,
      hbs, hcur, env.vaLimit_eq, hq_f, hne_pg', hnlt_pg',
      hva_lim', hcanMap_g', hphys_le', decide_true, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hres]
  refine ⟨LinuxMem.mapZero_keepsFrozen m _ _, rfl, rfl, rfl,
    LinuxMem.mapZero_userVaMapped (by omega) hva hbase_va, hsig,
    LinuxMemFrag.fragBrk brkStart args.a0 ⊙
      LinuxMemFrag.fragBrkUnmapped newPage hi ⊙
      LinuxMemFrag.fragPtsTo (BitVec.ofNat 64 oldPage) (.own 1) (List.replicate growBytes 0#8) ⊙
      LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes,
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 := linuxMemRel_upd_brk (brk' := args.a0) (by
    rwa [show LinuxMemFrag.fragBrk brkStart curBrk ⊙
        (LinuxMemFrag.fragBrkUnmapped lo hi ⊙ LinuxMemFrag.fragPhysMem growBytes ⊙ frame) =
      (LinuxMemFrag.fragBrk brkStart curBrk ⊙ LinuxMemFrag.fragBrkUnmapped lo hi ⊙
        LinuxMemFrag.fragPhysMem growBytes) ⊙ frame by ac_rfl])
  obtain ⟨_, _, _, h2⟩ := linuxMemRel_mapZero_brk hlo hgrow hhi (by
    rwa [show LinuxMemFrag.fragBrkUnmapped lo hi ⊙
        (LinuxMemFrag.fragPhysMem growBytes ⊙ LinuxMemFrag.fragBrk brkStart args.a0 ⊙ frame) =
      LinuxMemFrag.fragBrk brkStart args.a0 ⊙
        (LinuxMemFrag.fragBrkUnmapped lo hi ⊙ LinuxMemFrag.fragPhysMem growBytes ⊙ frame) by ac_rfl])
  exact (linuxMemRel_sub_physBudget (n := growBytes) (by
    rwa [show LinuxMemFrag.fragPhysMem growBytes ⊙
        ((LinuxMemFrag.fragBrk brkStart args.a0 ⊙ LinuxMemFrag.fragBrkUnmapped newPage hi ⊙
          LinuxMemFrag.fragPtsTo (BitVec.ofNat 64 oldPage) (.own 1) (List.replicate growBytes 0#8) ⊙
          LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes) ⊙ frame) =
      LinuxMemFrag.fragPtsTo (BitVec.ofNat 64 oldPage) (.own 1) (List.replicate growBytes 0#8) ⊙
        LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes ⊙
        LinuxMemFrag.fragBrkUnmapped newPage hi ⊙
        (LinuxMemFrag.fragPhysMem growBytes ⊙ LinuxMemFrag.fragBrk brkStart args.a0 ⊙ frame) by ac_rfl])).2

/-! ## 5. ISA-Agnostic `LinuxSyscallStep` Theorems for `AsmCore.execMmapRel` -/

private theorem execMmapRel_anon_iff (env : LinuxSyscallEnv) {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {P : SyscallResult → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hprot : args.a2 = MMAP_PROT_RW ∨ args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    AsmCore.execMmapRel env.abi args m os P ↔
      ((∃ base, ValidMmapAddr env.cfg.vaLimit m base size ∧
          P (execMmapAt m os base size args.a2)) ∨
       ((¬ ∃ base, ValidMmapAddr env.cfg.vaLimit m base size) ∧
          P (SyscallResult.oom m os))) := by
  intro size
  unfold AsmCore.execMmapRel
  rw [env.vaLimit_eq, hoff0]
  have hp_bad : (args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_NONE) = false := by
    rcases hprot with hp | hp <;> (rw [hp]; decide)
  have hfl_bad : (args.a3 != MMAP_FLAGS_PRIVATE_ANON && args.a3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
      args.a3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) = false := by
    rcases hflags with hf | hf <;> (rw [hf]; decide)
  have hfl_fix : (args.a3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = false := by
    rcases hflags with hf | hf <;> (rw [hf]; decide)
  have hlen_beq : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [hp_bad, hfl_bad, hfl_fix, hlen_beq, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, size]

private theorem execMmapRel_fixed_iff (env : LinuxSyscallEnv) {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {P : SyscallResult → Prop}
    (hprot : args.a2 = MMAP_PROT_RW ∨ args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : args.a5 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ args.a0.toNat)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hall_nf : m.allPerm (fun p => !p.frozen) args.a0 (pageAlignUp args.a1.toNat) = true) :
    let size := pageAlignUp args.a1.toNat
    AsmCore.execMmapRel env.abi args m os P ↔
      P (execMmapAt m os args.a0 size args.a2 (m.unmapNonFrozen args.a0 size) (m.countRw args.a0 size)
          (m.countPerm (·.mapped) args.a0 size) (m.countDataRw os.isStackByte args.a0 size)) := by
  intro size
  unfold AsmCore.execMmapRel
  rw [env.vaLimit_eq, hflags, hoff0]
  have hp_bad : (args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_NONE) = false := by
    rcases hprot with hp | hp <;> (rw [hp]; decide)
  have hlen_beq : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
  have hmin_not : ¬ args.a0.toNat < MMAP_MIN_ADDR := Nat.not_lt.mpr hmin
  simp only [hp_bad, hlen_beq, hpg_ok, decide_eq_false hmin_not, decide_eq_true hlim,
    hall_nf, beq_self_eq_true, bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, size]

/-! ### 5a. Anonymous `mmap` with `PROT_NONE` -/

/-- Unified anonymous `mmap` with `PROT_NONE` (`0` physical memory charged, `fragVaSlotsAt g 2`
    consumed, optional `vmaTokenAt g`). -/
theorem linuxStep_mmap_anon_protNone_gen (env : LinuxSyscallEnv) (g : VaGranularity) (withVma : Bool)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragProtNone ret size ⊙ LinuxMemFrag.fragAnonRange ret size ⊙
          (if withVma then LinuxMemFrag.fragVmaTokenAt g ret size else {})) := by
  intro size m os hva hsig hrel
  have hex : ∃ base, ValidMmapAddr env.cfg.vaLimit m base size :=
    vaSlotsRelCore_validMmapAddr_exists_at env.cfg g (by decide)
      (linuxMemRel_vaSlots hrel) (pageAlignUp_pos hlen_pos) hsize (pageAlignUp_mod args.a1.toNat)
  have hiff := fun P => execMmapRel_anon_iff env (m := m) (os := os) (P := P)
    hlen_pos (Or.inr hprot) hflags hoff0
  constructor
  · obtain ⟨base0, hval0⟩ := hex
    exact ⟨execMmapAt m os base0 size args.a2, fun P hP => (hiff P).mpr (Or.inl ⟨base0, hval0, hP⟩)⟩
  · intro P hP
    rcases (hiff P).mp hP with ⟨base, ⟨_, _, hmin, hpg, hlim, hcanMap⟩, hPb⟩ | ⟨hno, _⟩
    · have hlim48 := env.cfg.vaLimit_le
      have hnowrap : base.toNat + size ≤ 2 ^ 64 := by omega
      have hsize64 : size ≤ 2 ^ 64 := by omega
      have hres := LinuxMem.execMmapAt_protNone m m os base size 0 0 0 hsig.2.2
      rw [hprot] at hPb
      refine ⟨execMmapAt m os base size MMAP_PROT_NONE, hPb,
        LinuxMem.execMmapAt_keepsFrozen (keepsFrozen_refl m) os base size MMAP_PROT_NONE 0,
        Or.inr (Or.inr ?_)⟩
      rw [hres, LinuxMem.setPhysMemAvail_add_zero]
      refine ⟨rfl, rfl, rfl,
        LinuxMem.setPermNonFrozen_userVaMapped
          (LinuxMem.mapZero_userVaMapped (by omega) hva hlim) base size Perm.protNone,
        hsig,
        LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙
          (if withVma then LinuxMemFrag.fragVmaTokenAt g base size else {}),
        fun frame hfr => ?_, hmin, hpg, hlim, rfl⟩
      have hm1 := linuxMemRel_mapZero_gen g false withVma (fun _ => pageAlignUp_pos hlen_pos)
        hsize hnowrap hcanMap hfr
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hm1
      have hm2 := (linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := true)
        (addr := base) (size := size) hsize64 (by
          rwa [show fragDataExclCore false base size ⊙
              (LinuxMemFrag.fragAnonRange base size ⊙
                (if withVma then LinuxMemFrag.fragVmaTokenAt g base size else {}) ⊙ frame) =
            LinuxMemFrag.fragPtsToUninit base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙
              (if withVma then LinuxMemFrag.fragVmaTokenAt g base size else {}) ⊙ frame by
                simp only [fragDataExclCore, Bool.false_eq_true, ↓reduceIte]])).2.2.2
      rwa [show (LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙
            (if withVma then LinuxMemFrag.fragVmaTokenAt g base size else {})) ⊙ frame =
          fragDataExclCore true base size ⊙
            (LinuxMemFrag.fragAnonRange base size ⊙
              (if withVma then LinuxMemFrag.fragVmaTokenAt g base size else {}) ⊙ frame) by
              simp only [fragDataExclCore, ↓reduceIte]; ac_rfl]
    · exact absurd hex hno

theorem linuxStep_mmap_anon_protNone_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragProtNone ret size ⊙ LinuxMemFrag.fragAnonRange ret size) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.op_empty] using
    linuxStep_mmap_anon_protNone_gen env g false (onExit := onExit) (onOom := onOom)
      hlen_pos hsize hprot hflags hoff0

theorem linuxStep_mmap_anon_protNone_vma_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragProtNone ret size ⊙ LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size) :=
  linuxStep_mmap_anon_protNone_gen env g true hlen_pos hsize hprot hflags hoff0

/-! ### 5b. Anonymous `mmap` with `PROT_READ | PROT_WRITE` (Standard, Zero, VMA, Large, & `.gib2` Triple) -/

/-- Unified anonymous `mmap` with `PROT_READ | PROT_WRITE` (`zeroInit` / `withVma` flags). -/
theorem linuxStep_mmap_anon_rw_gen (env : LinuxSyscallEnv) (g : VaGranularity)
    (zeroInit withVma : Bool) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = (if zeroInit then LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit ret size) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          (if withVma then LinuxMemFrag.fragVmaTokenAt g ret size else {})) := by
  intro size m os hva hsig hrel
  have hphys_le : size ≤ os.physMemAvail := linuxMemRel_physBudget_le (linuxMemRel_mono_left hrel)
  have hex : ∃ base, ValidMmapAddr env.cfg.vaLimit m base size :=
    vaSlotsRelCore_validMmapAddr_exists_at env.cfg g (by decide)
      (linuxMemRel_vaSlots (linuxMemRel_mono_right hrel))
      (pageAlignUp_pos hlen_pos) hsize (pageAlignUp_mod args.a1.toNat)
  have hiff := fun P => execMmapRel_anon_iff env (m := m) (os := os) (P := P)
    hlen_pos (Or.inl hprot) hflags hoff0
  constructor
  · obtain ⟨base0, hval0⟩ := hex
    exact ⟨execMmapAt m os base0 size args.a2, fun P hP => (hiff P).mpr (Or.inl ⟨base0, hval0, hP⟩)⟩
  · intro P hP
    rcases (hiff P).mp hP with ⟨base, ⟨_, _, hmin, hpg, hlim, hcanMap⟩, hPb⟩ | ⟨hno, _⟩
    · have hlim48 := env.cfg.vaLimit_le
      have hnowrap : base.toNat + size ≤ 2 ^ 64 := by omega
      have hres := LinuxMem.execMmapAt_rw (mem := m) (baseMem := m) (os := os) (base := base)
        (size := size) (reclaimed := 0) (oldMapped := 0) (oldData := 0) hsig.2.2 (by omega)
      rw [hprot] at hPb
      let fData := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                   else LinuxMemFrag.fragPtsToUninit base size
      let fVma := if withVma then LinuxMemFrag.fragVmaTokenAt g base size else {}
      refine ⟨execMmapAt m os base size MMAP_PROT_RW, hPb,
        LinuxMem.execMmapAt_keepsFrozen (keepsFrozen_refl m) os base size MMAP_PROT_RW 0,
        Or.inr (Or.inr ?_)⟩
      rw [hres, Nat.add_zero]
      refine ⟨rfl, rfl, rfl, LinuxMem.mapZero_userVaMapped (by omega) hva hlim, hsig,
        fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma,
        fun frame hfr => ?_, hmin, hpg, hlim, rfl⟩
      have hm1 : LinuxMemRel env.cfg (m.mapZero base size) os
          (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma ⊙
            (LinuxMemFrag.fragPhysMem size ⊙ frame)) :=
        linuxMemRel_mapZero_gen g zeroInit withVma (fun _ => pageAlignUp_pos hlen_pos)
          hsize hnowrap hcanMap (by
            rwa [show LinuxMemFrag.fragVaSlotsAt g 2 ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame) =
              (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) ⊙ frame by ac_rfl])
      exact (linuxMemRel_sub_physBudget (n := size) (by
        rwa [show LinuxMemFrag.fragPhysMem size ⊙
            ((fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma) ⊙ frame) =
          fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma ⊙
            (LinuxMemFrag.fragPhysMem size ⊙ frame) by ac_rfl])).2
    · exact absurd hex hno

theorem linuxStep_mmap_anon_rw_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size ⊙ LinuxMemFrag.fragAnonRange ret size) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.op_empty] using
    linuxStep_mmap_anon_rw_gen env g false false (onExit := onExit) (onOom := onOom)
      hlen_pos hsize hprot hflags hoff0

theorem linuxStep_mmap_anon_rw_zero_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange ret size) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.op_empty] using
    linuxStep_mmap_anon_rw_gen env g true false (onExit := onExit) (onOom := onOom)
      hlen_pos hsize hprot hflags hoff0

theorem linuxStep_mmap_anon_rw_vma_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size ⊙ LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size) :=
  linuxStep_mmap_anon_rw_gen env g false true hlen_pos hsize hprot hflags hoff0

theorem linuxStep_mmap_anon_rw_zero_vma_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size) :=
  linuxStep_mmap_anon_rw_gen env g true true hlen_pos hsize hprot hflags hoff0

private theorem linuxStep_mmap_anon_rw_vma_large_gen (env : LinuxSyscallEnv) (g : VaGranularity)
    (zeroInit : Bool)
    (hmib : g = .mib64 → 2 ^ 48 ≤ env.cfg.vaLimit ∧ env.cfg.initSupply .mib64 ≤ 4190000)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk_res : g.largeMmapReserve (pageAlignUp args.a1.toNat) ≤
      k + vmaTokenSlotCost g (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g (k + vmaTokenSlotCost g size))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = (if zeroInit then LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit ret size) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size ⊙
          LinuxMemFrag.fragVaSlotsAt g k) := by
  intro size m os hva hsig hrel
  let cost := vmaTokenSlotCost g size
  have hcost_ge2 : 2 ≤ cost := vmaTokenSlotCost_ge_two g size
  have hphys_le : size ≤ os.physMemAvail := linuxMemRel_physBudget_le (linuxMemRel_mono_left hrel)
  have hex : ∃ base, ValidMmapAddr env.cfg.vaLimit m base size :=
    vaSlotsRelCore_validMmapAddr_exists_large_at env.cfg g hmib (by dsimp only [cost, size] at hcost_ge2; omega) hk_res
      (linuxMemRel_vaSlots (linuxMemRel_mono_right hrel))
      (pageAlignUp_pos hlen_pos) hsize (pageAlignUp_mod args.a1.toNat)
  have hiff := fun P => execMmapRel_anon_iff env (m := m) (os := os) (P := P)
    hlen_pos (Or.inl hprot) hflags hoff0
  constructor
  · obtain ⟨base0, hval0⟩ := hex
    exact ⟨execMmapAt m os base0 size args.a2, fun P hP => (hiff P).mpr (Or.inl ⟨base0, hval0, hP⟩)⟩
  · intro P hP
    rcases (hiff P).mp hP with ⟨base, ⟨_, _, hmin, hpg, hlim, hcanMap⟩, hPb⟩ | ⟨hno, _⟩
    · have hlim48 := env.cfg.vaLimit_le
      have hnowrap : base.toNat + size ≤ 2 ^ 64 := by omega
      have hres := LinuxMem.execMmapAt_rw (mem := m) (baseMem := m) (os := os) (base := base)
        (size := size) (reclaimed := 0) (oldMapped := 0) (oldData := 0) hsig.2.2 (by omega)
      rw [hprot] at hPb
      let fData := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                   else LinuxMemFrag.fragPtsToUninit base size
      refine ⟨execMmapAt m os base size MMAP_PROT_RW, hPb,
        LinuxMem.execMmapAt_keepsFrozen (keepsFrozen_refl m) os base size MMAP_PROT_RW 0,
        Or.inr (Or.inr ?_)⟩
      rw [hres, Nat.add_zero]
      refine ⟨rfl, rfl, rfl, LinuxMem.mapZero_userVaMapped (by omega) hva hlim, hsig,
        fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙
          LinuxMemFrag.fragVmaTokenAt g base size ⊙ LinuxMemFrag.fragVaSlotsAt g k,
        fun frame hfr => ?_, hmin, hpg, hlim, rfl⟩
      have hsplit : LinuxMemFrag.fragVaSlotsAt g (k + cost) =
          LinuxMemFrag.fragVaSlotsAt g cost ⊙ LinuxMemFrag.fragVaSlotsAt g k := by
        rw [Nat.add_comm k cost]; exact LinuxMemFrag.fragVaSlotsAt_add g cost k
      have hm1 : LinuxMemRel env.cfg (m.mapZero base size) os
          (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙
            LinuxMemFrag.fragVmaTokenAt g base size ⊙
            (LinuxMemFrag.fragVaSlotsAt g k ⊙ LinuxMemFrag.fragPhysMem size ⊙ frame)) :=
        linuxMemRel_mapZero_vma_large_gen g zeroInit (pageAlignUp_pos hlen_pos) hsize hnowrap hcanMap (by
          rwa [show LinuxMemFrag.fragVaSlotsAt g cost ⊙
              (LinuxMemFrag.fragVaSlotsAt g k ⊙ LinuxMemFrag.fragPhysMem size ⊙ frame) =
            (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g (k + cost)) ⊙ frame by
              rw [hsplit]; ac_rfl])
      exact (linuxMemRel_sub_physBudget (n := size) (by
        rwa [show LinuxMemFrag.fragPhysMem size ⊙
            ((fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙
              LinuxMemFrag.fragVmaTokenAt g base size ⊙ LinuxMemFrag.fragVaSlotsAt g k) ⊙ frame) =
          fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙
            LinuxMemFrag.fragVmaTokenAt g base size ⊙
            (LinuxMemFrag.fragVaSlotsAt g k ⊙ LinuxMemFrag.fragPhysMem size ⊙ frame) by ac_rfl])).2
    · exact absurd hex hno

theorem linuxStep_mmap_anon_rw_vma_large_at (env : LinuxSyscallEnv) (g : VaGranularity)
    (hmib : g = .mib64 → 2 ^ 48 ≤ env.cfg.vaLimit ∧ env.cfg.initSupply .mib64 ≤ 4190000)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk_res : g.largeMmapReserve (pageAlignUp args.a1.toNat) ≤
      k + vmaTokenSlotCost g (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g (k + vmaTokenSlotCost g size))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size ⊙
          LinuxMemFrag.fragVaSlotsAt g k) :=
  linuxStep_mmap_anon_rw_vma_large_gen env g false hmib hlen_pos hsize hprot hflags hoff0 hk_res

theorem linuxStep_mmap_anon_rw_zero_vma_large_at (env : LinuxSyscallEnv) (g : VaGranularity)
    (hmib : g = .mib64 → 2 ^ 48 ≤ env.cfg.vaLimit ∧ env.cfg.initSupply .mib64 ≤ 4190000)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk_res : g.largeMmapReserve (pageAlignUp args.a1.toNat) ≤
      k + vmaTokenSlotCost g (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g (k + vmaTokenSlotCost g size))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size ⊙
          LinuxMemFrag.fragVaSlotsAt g k) :=
  linuxStep_mmap_anon_rw_vma_large_gen env g true hmib hlen_pos hsize hprot hflags hoff0 hk_res

private theorem linuxStep_mmap_anon_rw_gib2_triple_gen (env : LinuxSyscallEnv) (zeroInit : Bool)
    (hlim : 2 ^ 48 ≤ env.cfg.vaLimit)
    (hsup : env.cfg.initSupply .gib2 ≤ 130800)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk : 87380 ≤ k + 4) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 (k + 4))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = (if zeroInit then LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit ret size) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVaSlotsAt .gib2 k) := by
  intro size m os hva hsig hrel
  have hphys_le : size ≤ os.physMemAvail := linuxMemRel_physBudget_le (linuxMemRel_mono_left hrel)
  have hex : ∃ base, ValidMmapAddr env.cfg.vaLimit m base size :=
    vaSlotsRelCore_validMmapAddr_exists_gib2_triple env.cfg hlim hsup hk
      (linuxMemRel_vaSlots (linuxMemRel_mono_right hrel))
      (pageAlignUp_pos hlen_pos) hsize (pageAlignUp_mod args.a1.toNat)
  have hiff := fun P => execMmapRel_anon_iff env (m := m) (os := os) (P := P)
    hlen_pos (Or.inl hprot) hflags hoff0
  constructor
  · obtain ⟨base0, hval0⟩ := hex
    exact ⟨execMmapAt m os base0 size args.a2, fun P hP => (hiff P).mpr (Or.inl ⟨base0, hval0, hP⟩)⟩
  · intro P hP
    rcases (hiff P).mp hP with ⟨base, ⟨_, _, hmin, hpg, hlim_b, hcanMap⟩, hPb⟩ | ⟨hno, _⟩
    · have hlim48 := env.cfg.vaLimit_le
      have hnowrap : base.toNat + size ≤ 2 ^ 64 := by omega
      have hres := LinuxMem.execMmapAt_rw (mem := m) (baseMem := m) (os := os) (base := base)
        (size := size) (reclaimed := 0) (oldMapped := 0) (oldData := 0) hsig.2.2 (by omega)
      rw [hprot] at hPb
      let fData := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                   else LinuxMemFrag.fragPtsToUninit base size
      refine ⟨execMmapAt m os base size MMAP_PROT_RW, hPb,
        LinuxMem.execMmapAt_keepsFrozen (keepsFrozen_refl m) os base size MMAP_PROT_RW 0,
        Or.inr (Or.inr ?_)⟩
      rw [hres, Nat.add_zero]
      refine ⟨rfl, rfl, rfl, LinuxMem.mapZero_userVaMapped (by omega) hva hlim_b, hsig,
        fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 k,
        fun frame hfr => ?_, hmin, hpg, hlim_b, rfl⟩
      have hsplit : LinuxMemFrag.fragVaSlotsAt .gib2 (k + 4) =
          LinuxMemFrag.fragVaSlotsAt .gib2 4 ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 k := by
        rw [Nat.add_comm k 4]; exact LinuxMemFrag.fragVaSlotsAt_add .gib2 4 k
      have hm1 : LinuxMemRel env.cfg (m.mapZero base size) os
          (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙
            (LinuxMemFrag.fragVaSlotsAt .gib2 k ⊙ LinuxMemFrag.fragPhysMem size ⊙ frame)) :=
        linuxMemRel_mapZero_triple_gib2_gen zeroInit hsize hnowrap hcanMap (by
          rwa [show LinuxMemFrag.fragVaSlotsAt .gib2 4 ⊙
              (LinuxMemFrag.fragVaSlotsAt .gib2 k ⊙ LinuxMemFrag.fragPhysMem size ⊙ frame) =
            (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 (k + 4)) ⊙ frame by
              rw [hsplit]; ac_rfl])
      exact (linuxMemRel_sub_physBudget (n := size) (by
        rwa [show LinuxMemFrag.fragPhysMem size ⊙
            ((fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 k) ⊙ frame) =
          fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙
            (LinuxMemFrag.fragVaSlotsAt .gib2 k ⊙ LinuxMemFrag.fragPhysMem size ⊙ frame) by ac_rfl])).2
    · exact absurd hex hno

theorem linuxStep_mmap_anon_rw_gib2_triple (env : LinuxSyscallEnv)
    (hlim : 2 ^ 48 ≤ env.cfg.vaLimit)
    (hsup : env.cfg.initSupply .gib2 ≤ 130800)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk : 87380 ≤ k + 4) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 (k + 4))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVaSlotsAt .gib2 k) :=
  linuxStep_mmap_anon_rw_gib2_triple_gen env false hlim hsup hlen_pos hsize hprot hflags hoff0 hk

theorem linuxStep_mmap_anon_rw_zero_gib2_triple (env : LinuxSyscallEnv)
    (hlim : 2 ^ 48 ≤ env.cfg.vaLimit)
    (hsup : env.cfg.initSupply .gib2 ≤ 130800)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk : 87380 ≤ k + 4) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 (k + 4))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVaSlotsAt .gib2 k) :=
  linuxStep_mmap_anon_rw_gib2_triple_gen env true hlim hsup hlen_pos hsize hprot hflags hoff0 hk

/-! ### 5c. `MAP_FIXED` Anonymous `mmap` (`PROT_NONE` & `PROT_READ | PROT_WRITE`) -/

/-- `MAP_FIXED` anonymous `mmap` with `PROT_NONE` overwriting any owned `RawMunmapRegionCore`:
    refunds `fragPhysMem refund`, consumes `0` VA slots, produces `fragProtNone ⊙ fragAnonRange`,
    and returns `args.a0`. -/
theorem linuxStep_mmap_fixed_protNone (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : args.a5 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ args.a0.toNat)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args f onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = LinuxMemFrag.fragProtNone args.a0 size ⊙
          LinuxMemFrag.fragAnonRange args.a0 size ⊙
          LinuxMemFrag.fragPhysMem refund) := by
  intro size m os hva hsig hrel
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ {}) := by simpa only [LinuxMemFrag.op_empty] using hrel
  obtain ⟨hsize64, _, hall_nf, _, hcnt, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hreg hrel0
  have hiff := fun P => execMmapRel_fixed_iff env (m := m) (os := os) (P := P)
    (Or.inr hprot) hflags hoff0 hpg hmin hlen_pos hlim hall_nf
  have hlim48 := env.cfg.vaLimit_le
  let m1 := m.unmapNonFrozen args.a0 size
  let oldMapped := m.countPerm (·.mapped) args.a0 size
  let oldData := m.countDataRw os.isStackByte args.a0 size
  let rDet := execMmapAt m os args.a0 size args.a2 m1 (m.countRw args.a0 size) oldMapped oldData
  refine ⟨⟨rDet, fun P hP => (hiff P).mpr hP⟩, fun P hP => ⟨rDet, (hiff P).mp hP, ?_⟩⟩
  have hr_eq : rDet = SyscallResult.retVal
      ((m1.mapZero args.a0 size).setPermNonFrozen args.a0 size Perm.protNone)
      (((os.setPhysMemAvail (os.physMemAvail + refund)).setVmAccounting
        (os.totalVm + size - oldMapped) (os.dataVm - oldData)).clearStackRange args.a0 size) args.a0 := by
    dsimp only [rDet]; rw [hprot, hcnt]; exact LinuxMem.execMmapAt_protNone m m1 os args.a0 size refund oldMapped oldData hsig.2.2
  refine ⟨LinuxMem.execMmapAt_keepsFrozen (LinuxMem.unmapNonFrozen_keepsFrozen m args.a0 size)
      os args.a0 size args.a2 (m.countRw args.a0 size) oldMapped oldData, Or.inr (Or.inr ?_)⟩
  rw [hr_eq]
  refine ⟨rfl, rfl, rfl,
    LinuxMem.setPermNonFrozen_userVaMapped
      (LinuxMem.mapZero_userVaMapped (by omega)
        (LinuxMem.unmapNonFrozen_userVaMapped hva args.a0 size) hlim)
      args.a0 size Perm.protNone,
    hsig,
    LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙
      LinuxMemFrag.fragPhysMem refund,
    fun frame hfr => ?_, rfl, rfl⟩
  obtain ⟨_, _, _, hall_mp, _, hcanMap1, _, _, hvas0, hr1⟩ :=
    linuxMemRel_unmapNonFrozen_region hreg hfr
  have hr2 := linuxMemRel_mapZero_inplace false hsize64 hall_mp hcanMap1 hvas0 hr1
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hr2
  have hr3 := (linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := true)
    (addr := args.a0) (size := size) hsize64 (by
      rwa [show fragDataExclCore false args.a0 size ⊙ (LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame) =
        LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame by
          simp only [fragDataExclCore, Bool.false_eq_true, ↓reduceIte]])).2.2.2
  have hr4 := linuxMemRel_add_physBudget (n := refund) hr3
  rwa [show (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙
        LinuxMemFrag.fragPhysMem refund) ⊙ frame =
      LinuxMemFrag.fragPhysMem refund ⊙
        (fragDataExclCore true args.a0 size ⊙ (LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame)) by
          simp only [fragDataExclCore, ↓reduceIte]; ac_rfl]

private theorem linuxStep_mmap_fixed_rw_gen (env : LinuxSyscallEnv) (zeroInit : Bool)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : args.a5 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ args.a0.toNat)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (f ⊙ LinuxMemFrag.fragPhysMem (size - refund)) onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = (if zeroInit then LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit args.a0 size) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size m os hva hsig hrel
  obtain ⟨hsize64, href_le, hall_nf, _, hcnt, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hreg hrel
  have hphys_net : size - refund ≤ os.physMemAvail :=
    linuxMemRel_physBudget_le (linuxMemRel_mono_right hrel)
  have hphys_ok : size ≤ os.physMemAvail + refund := by omega
  have hiff := fun P => execMmapRel_fixed_iff env (m := m) (os := os) (P := P)
    (Or.inl hprot) hflags hoff0 hpg hmin hlen_pos hlim hall_nf
  have hlim48 := env.cfg.vaLimit_le
  let m1 := m.unmapNonFrozen args.a0 size
  let oldMapped := m.countPerm (·.mapped) args.a0 size
  let oldData := m.countDataRw os.isStackByte args.a0 size
  let rDet := execMmapAt m os args.a0 size args.a2 m1 (m.countRw args.a0 size) oldMapped oldData
  refine ⟨⟨rDet, fun P hP => (hiff P).mpr hP⟩, fun P hP => ⟨rDet, (hiff P).mp hP, ?_⟩⟩
  have hr_eq : rDet = SyscallResult.retVal
      (m1.mapZero args.a0 size)
      (((os.setPhysMemAvail (os.physMemAvail + refund - size)).setVmAccounting
        (os.totalVm + size - oldMapped) (os.dataVm + size - oldData)).clearStackRange args.a0 size) args.a0 := by
    dsimp only [rDet]; rw [hprot, hcnt]; exact LinuxMem.execMmapAt_rw oldMapped oldData hsig.2.2 hphys_ok
  let fData := if zeroInit then LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8)
               else LinuxMemFrag.fragPtsToUninit args.a0 size
  refine ⟨LinuxMem.execMmapAt_keepsFrozen (LinuxMem.unmapNonFrozen_keepsFrozen m args.a0 size)
      os args.a0 size args.a2 (m.countRw args.a0 size) oldMapped oldData, Or.inr (Or.inr ?_)⟩
  rw [hr_eq]
  refine ⟨rfl, rfl, rfl,
    LinuxMem.mapZero_userVaMapped (by omega)
      (LinuxMem.unmapNonFrozen_userVaMapped hva args.a0 size) hlim,
    hsig,
    fData ⊙ LinuxMemFrag.fragAnonRange args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  obtain ⟨_, _, _, hall_mp, _, hcanMap1, _, _, hvas0, hr1⟩ :=
    linuxMemRel_unmapNonFrozen_region hreg (by
      rwa [show f ⊙ (LinuxMemFrag.fragPhysMem (size - refund) ⊙ frame) =
        (f ⊙ LinuxMemFrag.fragPhysMem (size - refund)) ⊙ frame by ac_rfl])
  have hr2 : LinuxMemRel env.cfg (m1.mapZero args.a0 size) os
      (fData ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙
        (LinuxMemFrag.fragPhysMem (size - refund) ⊙ frame)) :=
    linuxMemRel_mapZero_inplace zeroInit hsize64 hall_mp hcanMap1 hvas0 hr1
  have hr3 := (linuxMemRel_sub_physBudget (n := size - refund) (by
    rwa [show LinuxMemFrag.fragPhysMem (size - refund) ⊙
        ((fData ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame) =
      fData ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙
        (LinuxMemFrag.fragPhysMem (size - refund) ⊙ frame) by ac_rfl])).2
  have hphys_eq : os.physMemAvail + refund - size = os.physMemAvail - (size - refund) := by omega
  rwa [hphys_eq]

/-- `MAP_FIXED` anonymous `mmap` with `PROT_READ | PROT_WRITE` overwriting any owned
    `RawMunmapRegionCore` plus net physical commitment `fragPhysMem (size - refund)`:
    consumes `0` VA slots, produces `fragPtsToUninit ⊙ fragAnonRange`, and returns `args.a0`. -/
theorem linuxStep_mmap_fixed_rw (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : args.a5 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ args.a0.toNat)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (f ⊙ LinuxMemFrag.fragPhysMem (size - refund)) onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = LinuxMemFrag.fragPtsToUninit args.a0 size ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxStep_mmap_fixed_rw_gen env false hprot hflags hoff0 hpg hmin hlen_pos hlim hreg

/-- Zero-filled `MAP_FIXED` anonymous `mmap` with `PROT_READ | PROT_WRITE` overwriting any owned
    `RawMunmapRegionCore` plus net physical commitment `fragPhysMem (size - refund)`:
    consumes `0` VA slots, produces zero-initialized `fragPtsTo ⊙ fragAnonRange`, and returns `args.a0`. -/
theorem linuxStep_mmap_fixed_rw_zero (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : args.a5 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ args.a0.toNat)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMmapRel args
      (f ⊙ LinuxMemFrag.fragPhysMem (size - refund)) onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxStep_mmap_fixed_rw_gen env true hprot hflags hoff0 hpg hmin hlen_pos hlim hreg

/-! ## 6. OOM-Mode-Parameterized `LinuxSyscallStepOom` Rules (`brk` & `mmap`) -/

theorem rawMunmapRegionCore_os {f : LinuxMemFrag} {addr : BitVec 64} {size refund : Nat}
    (h : RawMunmapRegionCore f addr size refund) : f.os = {} := by
  induction h with
  | zero | uninit | lazyFree | protNone | ptsTo => rfl
  | sep _ _ _ ih1 ih2 =>
    change _ ⊙ _ = ({} : LinuxUR)
    rw [ih1, ih2, LinuxUR.empty_op]

private theorem vaAccount_empty_op (x : VaAccount) : ({} : VaAccount) ⊙ x = x :=
  Iris.UORA.unit_left_id

private theorem vaAccount_op_empty (x : VaAccount) : x ⊙ ({} : VaAccount) = x :=
  Iris.ORA.comm.trans Iris.UORA.unit_left_id

/-- `AsmCore.execBrk` is monotonic under increasing `os.physMemAvail`. -/
theorem physOomMono_execBrk (abi : SyscallAbi) (args : SyscallArgs) :
    PhysOomMono abi (SyscallHandlerRel.ofFn AsmCore.execBrk) args := by
  refine PhysOomMono.ofDet fun m os big hle => ?_
  unfold AsmCore.execBrk
  have hbrkS : (os.setPhysMemAvail big).brkStart = os.brkStart := rfl
  have hbrk : (os.setPhysMemAvail big).brk = os.brk := rfl
  have hchk : (os.setPhysMemAvail big).checkBrkDataRlimit args.a0 = os.checkBrkDataRlimit args.a0 := rfl
  have hras : ∀ n, (os.setPhysMemAvail big).rlimitAsExceeded n = os.rlimitAsExceeded n := fun _ => rfl
  have hrda : ∀ n, (os.setPhysMemAvail big).rlimitDataExceeded n = os.rlimitDataExceeded n := fun _ => rfl
  have hpa : (os.setPhysMemAvail big).physMemAvail = big := rfl
  by_cases h1 : (args.a0 == 0#64 || args.a0.ult os.brkStart) = true
  · simp only [hbrkS, h1, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hbrkS, h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : os.checkBrkDataRlimit args.a0 = true
    · simp only [hchk, h2, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hchk, h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (pageAlignUp args.a0.toNat == pageAlignUp os.brk.toNat) = true
      · simp only [hbrk, h3, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hbrk, h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : pageAlignUp args.a0.toNat < pageAlignUp os.brk.toNat
        · simp only [h4, ↓reduceIte]
          by_cases h5 : m.canMap (BitVec.ofNat 64 (pageAlignUp args.a0.toNat))
              (pageAlignUp os.brk.toNat - pageAlignUp args.a0.toNat) = true
          · simp only [h5, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (!m.allPerm (fun p => !p.frozen) (BitVec.ofNat 64 (pageAlignUp args.a0.toNat))
                (pageAlignUp os.brk.toNat - pageAlignUp args.a0.toNat)) = true
            · simp only [h6, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [h4, ↓reduceIte]
          by_cases h5 : (!decide (pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ abi.userVaLimit.toNat) ||
              !m.canMap (BitVec.ofNat 64 (pageAlignUp os.brk.toNat))
                (pageAlignUp args.a0.toNat - pageAlignUp os.brk.toNat + BRK_GUARD_GAP)) = true
          · simp only [h5, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (os.rlimitAsExceeded (pageAlignUp args.a0.toNat - pageAlignUp os.brk.toNat) ||
                os.rlimitDataExceeded (pageAlignUp args.a0.toNat - pageAlignUp os.brk.toNat)) = true
            · simp only [hras, hrda, h6, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [hras, hrda, h6, Bool.false_eq_true, ↓reduceIte]
              by_cases hphys : pageAlignUp args.a0.toNat - pageAlignUp os.brk.toNat ≤ os.physMemAvail
              · have hphys_big : pageAlignUp args.a0.toNat - pageAlignUp os.brk.toNat ≤ big :=
                  Nat.le_trans hphys hle
                simp only [hpa, decide_eq_true hphys, decide_eq_true hphys_big, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte]
                exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              · simp only [decide_eq_false hphys, Bool.not_false, ↓reduceIte]
                exact Or.inl ⟨keepsFrozen_refl m, rfl⟩

private theorem execMmapAt_phys_mono (mem baseMem : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (reclaimed oldMapped oldData big : Nat) (hle : os.physMemAvail ≤ big) :
    (KeepsFrozen mem (execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData).mem ∧
      (execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData).status = .OutOfMemory) ∨
    SyscallResultEqModPhys
      (execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData)
      (execMmapAt mem (os.setPhysMemAvail big) base size prot baseMem reclaimed oldMapped oldData) := by
  unfold execMmapAt
  have hras : ∀ n, (os.setPhysMemAvail big).rlimitAsExceeded n = os.rlimitAsExceeded n := fun _ => rfl
  have hrda : ∀ n, (os.setPhysMemAvail big).rlimitDataExceeded n = os.rlimitDataExceeded n := fun _ => rfl
  rw [hras, hrda]
  by_cases hp : (prot == MMAP_PROT_NONE) = true
  · simp only [hp, ↓reduceIte]
    by_cases hrl : (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) = true
    · simp only [hrl, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hrl, Bool.false_eq_true, ↓reduceIte]
      by_cases hr0 : (reclaimed == 0) = true <;>
        simp only [hr0, ↓reduceIte, Bool.false_eq_true] <;>
        exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    by_cases hrl : ((decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
        (decide (oldData < size) && os.rlimitDataExceeded (size - oldData))) = true
    · simp only [hrl, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hrl, Bool.false_eq_true, ↓reduceIte]
      by_cases hphys : size ≤ os.physMemAvail + reclaimed
      · have hphys_big : size ≤ (os.setPhysMemAvail big).physMemAvail + reclaimed := by
          dsimp only [LinuxOsState.setPhysMemAvail]; omega
        simp only [decide_eq_true hphys, decide_eq_true hphys_big, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [decide_eq_false hphys, Bool.not_false, ↓reduceIte]
        exact Or.inl ⟨keepsFrozen_refl mem, rfl⟩

/-- `AsmCore.execMmapRel` is monotonic under increasing `os.physMemAvail`. -/
theorem physOomMono_execMmapRel (abi : SyscallAbi) (args : SyscallArgs) :
    PhysOomMono abi AsmCore.execMmapRel args := by
  intro m os big hle
  unfold AsmCore.execMmapRel
  dsimp only [LinuxOsState.setPhysMemAvail]
  split
  · exact ⟨⟨_, fun _ h => h⟩, fun _ hP => Or.inr ⟨_, hP, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · split
    · exact ⟨⟨_, fun _ h => h⟩, fun _ hP => Or.inr ⟨_, hP, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
    · split
      · split
        · exact ⟨⟨_, fun _ h => h⟩, fun _ hP => Or.inr ⟨_, hP, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
        · split
          · exact ⟨⟨_, fun _ h => h⟩, fun _ hP => Or.inr ⟨_, hP, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
          · refine ⟨⟨_, fun _ h => h⟩, fun P hP => ?_⟩
            rcases execMmapAt_phys_mono m (m.unmapNonFrozen args.a0 (pageAlignUp args.a1.toNat))
                os args.a0 (pageAlignUp args.a1.toNat) args.a2
                (m.countRw args.a0 (pageAlignUp args.a1.toNat))
                (m.countPerm (·.mapped) args.a0 (pageAlignUp args.a1.toNat))
                (m.countDataRw os.isStackByte args.a0 (pageAlignUp args.a1.toNat)) big hle with
              ⟨hfr, hoom⟩ | heq
            · exact Or.inl ⟨_, hP, hfr, hoom⟩
            · exact Or.inr ⟨_, hP, heq⟩
      · constructor
        · by_cases hex : ∃ base, ValidMmapAddr abi.userVaLimit.toNat m base (pageAlignUp args.a1.toNat)
          · obtain ⟨base, hval⟩ := hex
            exact ⟨_, fun P hP => Or.inl ⟨base, hval, hP⟩⟩
          · exact ⟨_, fun P hP => Or.inr ⟨hex, hP⟩⟩
        · intro P hP
          rcases hP with ⟨base, hval, hPb⟩ | ⟨hno, hPoom⟩
          · rcases execMmapAt_phys_mono m m os base (pageAlignUp args.a1.toNat) args.a2 0 0 0 big hle with
              ⟨hfr, hoom⟩ | heq
            · exact Or.inl ⟨_, hPb, hfr, hoom⟩
            · exact Or.inr (Or.inl ⟨base, hval, ⟨_, hPb, heq⟩⟩)
          · exact Or.inl ⟨SyscallResult.oom m os, hPoom, keepsFrozen_refl m, rfl⟩

private theorem vaPool_not_empty_of_val_pos {n : Nat} (hn : 0 < n) :
    ¬ VaPool.Empty { val := n } := by
  intro h; have h0 := h.1; dsimp only at h0; omega

private theorem nonGib64Active_of_fragVaSlotsAt {g : VaGranularity} {k : Nat}
    (hg : g ≠ .gib64) (hk : 0 < k) :
    (LinuxMemFrag.fragVaSlotsAt g k).os.vaSlots.nonGib64Active := by
  refine Or.inr ⟨g, hg, ?_⟩
  change ¬ VaPool.Empty ((VaAccount.ofPool g { val := k }).pool g)
  rw [VaAccount.pool_ofPool_self]
  exact vaPool_not_empty_of_val_pos hk

private theorem nonGib64Active_op_left {a b : VaAccount}
    (h : ∃ g : VaGranularity, g ≠ .gib64 ∧ ¬ VaPool.Empty (a.pool g)) :
    (a • b).nonGib64Active := by
  obtain ⟨g, hg, hne⟩ := h
  refine Or.inr ⟨g, hg, fun he => ?_⟩
  rw [VaAccount.pool_op] at he
  exact hne (VaPool.empty_of_add he).1

/-! ### 6a. OOM-Mode `brk` Rules -/

/-- OOM-mode `brk` query (`args.a0 = 0#64` or `args.a0 < brkStart`). -/
theorem linuxStep_brk_query_oom (env : LinuxSyscallEnv) {allowOom : Bool} {args : SyscallArgs}
    {brkStart curBrk : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hq : args.a0 = 0#64 ∨ args.a0.ult brkStart = true) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk) onExit onOom
      (fun ret fPost => ret = curBrk ∧ fPost = LinuxMemFrag.fragBrk brkStart curBrk) := by
  refine (linuxStep_brk_query env hq).to_oom_of_det_perm_mono rfl rfl rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ hrel a ha => ?_
  obtain ⟨hbs, hcur⟩ := linuxMemRel_brk_eq hrel
  have hcond : (args.a0 == 0#64 || args.a0.ult brkStart) = true := by
    rcases hq with h0 | hlt
    · simp [h0]
    · simp [hlt]
  have hres : AsmCore.execBrk env.abi args m os = SyscallResult.retVal m os curBrk := by
    simp only [AsmCore.execBrk, hbs, hcur, hcond, ↓reduceIte]
  rw [hres]; exact ha

/-- OOM-mode deterministic same-page `brk` adjustment. -/
theorem linuxStep_brk_same_det_oom (env : LinuxSyscallEnv) {allowOom : Bool} {args : SyscallArgs}
    {brkStart curBrk : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hne0 : args.a0 ≠ 0#64)
    (hge_start : args.a0.ult brkStart = false)
    (hsame_pg : pageAlignUp args.a0.toNat = pageAlignUp curBrk.toNat) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk) onExit onOom
      (fun ret fPost => ret = args.a0 ∧ fPost = LinuxMemFrag.fragBrk brkStart args.a0) := by
  refine (linuxStep_brk_same_det env hne0 hge_start hsame_pg).to_oom_of_det_perm_mono rfl rfl rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ hsig hrel a ha => ?_
  obtain ⟨hbs, hcur⟩ := linuxMemRel_brk_eq hrel
  have hq_f : (args.a0 == 0#64 || args.a0.ult brkStart) = false := by
    simp [beq_eq_false_iff_ne.mpr hne0, hge_start]
  have hres : AsmCore.execBrk env.abi args m os = SyscallResult.retVal m (os.setBrk args.a0) args.a0 := by
    simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit, hsig.2.2, hbs, hcur, hq_f,
      beq_iff_eq.mpr hsame_pg, Bool.false_eq_true, ↓reduceIte]
  rw [hres]; exact ha

/-- OOM-mode exclusive deterministic zero-filled `brk` growth over `fragBrkUnmapped lo hi`. -/
theorem linuxStep_brk_grow_zero_det_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    {args : SyscallArgs} {brkStart curBrk : BitVec 64} {lo hi : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hne0 : args.a0 ≠ 0#64)
    (hge_start : args.a0.ult brkStart = false)
    (hlo : lo ≤ pageAlignUp curBrk.toNat)
    (hgrow : pageAlignUp curBrk.toNat < pageAlignUp args.a0.toNat)
    (hhi : pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ hi) :
    let oldPage := pageAlignUp curBrk.toNat
    let newPage := pageAlignUp args.a0.toNat
    let growBytes := newPage - oldPage
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk ⊙
        LinuxMemFrag.fragBrkUnmapped lo hi ⊙
        LinuxMemFrag.fragPhysMem growBytes) onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = LinuxMemFrag.fragBrk brkStart args.a0 ⊙
          LinuxMemFrag.fragBrkUnmapped newPage hi ⊙
          LinuxMemFrag.fragPtsTo (BitVec.ofNat 64 oldPage) (.own 1) (List.replicate growBytes 0#8) ⊙
          LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes) := by
  intro oldPage newPage growBytes
  refine (linuxStep_brk_grow_zero_det env hne0 hge_start hlo hgrow hhi).to_oom_of_phys_non_gib64
    (physOomMono_execBrk env.abi args) ?_ rfl (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
  refine Or.inl ?_
  intro h; cases h

/-- OOM-mode `brk` non-shrinking adjustment over `fragVaSlotsAt g 2`. -/
theorem linuxStep_brk_at_oom (env : LinuxSyscallEnv) {allowOom : Bool} (g : VaGranularity)
    {args : SyscallArgs} {brkStart curBrk : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hne0 : args.a0 ≠ 0#64)
    (hge_start : args.a0.ult brkStart = false)
    (hnosh : pageAlignUp curBrk.toNat ≤ pageAlignUp args.a0.toNat)
    (hgrow_le : pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat ≤ g.maxVmaBytes) :
    let oldPage := pageAlignUp curBrk.toNat
    let newPage := pageAlignUp args.a0.toNat
    let growBytes := newPage - oldPage
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execBrk) args
      (LinuxMemFrag.fragBrk brkStart curBrk ⊙
        LinuxMemFrag.fragPhysMem growBytes ⊙
        LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        (ret = args.a0 ∧
          fPost = LinuxMemFrag.fragBrk brkStart args.a0 ⊙
            LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
            LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes) ∨
        (ret = curBrk ∧
          fPost = LinuxMemFrag.fragBrk brkStart curBrk ⊙
            LinuxMemFrag.fragPhysMem growBytes ⊙
            LinuxMemFrag.fragVaSlotsAt g 2)) := by
  intro oldPage newPage growBytes
  cases allowOom with
  | false => exact (linuxStep_brk_at env g hne0 hge_start hnosh hgrow_le).toOomFalse
  | true =>
    by_cases hg : g = .gib64
    · subst hg
      refine LinuxSyscallStepOom.ofDet fun m os hva hsig hrel => ?_
      have hrel_brk : LinuxMemRel env.cfg m os (LinuxMemFrag.fragBrk brkStart curBrk) :=
        linuxMemRelOom_stripOom (linuxMemRelOom_mono_left hrel)
      obtain ⟨hbs, hcur⟩ := linuxMemRel_brk_eq hrel_brk
      have hq_f : (args.a0 == 0#64 || args.a0.ult brkStart) = false := by
        simp [beq_eq_false_iff_ne.mpr hne0, hge_start]
      have hpre_va : (LinuxMemFrag.fragBrk brkStart curBrk ⊙
          LinuxMemFrag.fragPhysMem growBytes ⊙
          LinuxMemFrag.fragVaSlotsAt .gib64 2).os.vaSlots =
          VaAccount.ofPool .gib64 { val := 2 } := by
        change ({} : VaAccount) ⊙ (({} : VaAccount) ⊙ VaAccount.ofPool .gib64 { val := 2 }) = _
        rw [vaAccount_empty_op, vaAccount_empty_op]
      have hpre_strip : (LinuxMemFrag.fragBrk brkStart curBrk ⊙
          LinuxMemFrag.fragPhysMem growBytes ⊙
          LinuxMemFrag.fragVaSlotsAt .gib64 2).stripOom =
          LinuxMemFrag.fragBrk brkStart curBrk := by
        rw [LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op]
        have h1 : (LinuxMemFrag.fragBrk brkStart curBrk).stripOom = LinuxMemFrag.fragBrk brkStart curBrk := rfl
        have h2 : (LinuxMemFrag.fragPhysMem growBytes).stripOom = {} := rfl
        have h3 : (LinuxMemFrag.fragVaSlotsAt .gib64 2).stripOom = {} := rfl
        rw [h1, h2, h3, LinuxMemFrag.op_empty, LinuxMemFrag.op_empty]
      by_cases hsame : newPage = oldPage
      · have hgrow0 : growBytes = 0 := by dsimp only [growBytes]; omega
        have hres : AsmCore.execBrk env.abi args m os =
            SyscallResult.retVal m (os.setBrk args.a0) args.a0 := by
          have hsame' : (pageAlignUp args.a0.toNat == pageAlignUp curBrk.toNat) = true :=
            beq_iff_eq.mpr hsame
          simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit, hsig.2.2, hbs, hcur, hq_f,
            hsame', Bool.false_eq_true, ↓reduceIte]
        rw [hres]
        refine ⟨keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig,
          LinuxMemFrag.fragBrk brkStart args.a0 ⊙
            LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
            LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes,
          fun frame hfr => ?_, Or.inl ⟨rfl, rfl⟩⟩)⟩
        refine linuxMemRelOom_true_of_gib64_strip_upd (p1 := { val := 2 }) (p2 := {})
          hpre_va (vaPool_not_empty_of_val_pos (by omega))
          (by change ({} : VaAccount) ⊙ (({} : VaAccount) ⊙ ({} : VaAccount)) = _;
              rw [vaAccount_empty_op, vaAccount_empty_op]; rfl)
          (Or.inl rfl) (fun hin => ?_) hfr
        rw [hpre_strip] at hin
        have hpost_strip : (LinuxMemFrag.fragBrk brkStart args.a0 ⊙
            LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
            LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes).stripOom =
            LinuxMemFrag.fragBrk brkStart args.a0 := by
          rw [hgrow0, LinuxMemFrag.fragPtsToUninit_zero, LinuxMemFrag.fragAnonRange_zero,
            LinuxMemFrag.op_empty, LinuxMemFrag.op_empty]; rfl
        rw [hpost_strip]
        exact linuxMemRel_upd_brk (brk' := args.a0) hin
      · have hne_pg : (newPage == oldPage) = false := beq_eq_false_iff_ne.mpr hsame
        have hnlt_pg : ¬ newPage < oldPage := by omega
        by_cases hguard : newPage + BRK_GUARD_GAP ≤ env.cfg.vaLimit ∧
            m.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) = true
        · obtain ⟨hva_lim, hcanMap_g⟩ := hguard
          by_cases hphys : growBytes ≤ os.physMemAvail
          · have hlim48 := env.cfg.vaLimit_le
            have hcanMap : m.canMap (BitVec.ofNat 64 oldPage) growBytes = true := by
              unfold Mem.canMap at hcanMap_g ⊢
              rw [LinuxMem.allPerm_add] at hcanMap_g
              exact (Bool.and_eq_true _ _).mp hcanMap_g |>.1
            have hold_lt64 : oldPage < 2 ^ 64 := by omega
            have hbase_nat : (BitVec.ofNat 64 oldPage).toNat = oldPage := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
            have hbase_va : (BitVec.ofNat 64 oldPage).toNat + growBytes ≤ env.cfg.vaLimit := by
              rw [hbase_nat]; dsimp only [growBytes]; omega
            have hgrow64 : growBytes ≤ 2 ^ 64 := by omega
            have hres : AsmCore.execBrk env.abi args m os =
                SyscallResult.retVal (m.mapZero (BitVec.ofNat 64 oldPage) growBytes)
                  (((os.setBrk args.a0).setPhysMemAvail (os.physMemAvail - growBytes)).setVmAccounting
                    (os.totalVm + growBytes) (os.dataVm + growBytes)) args.a0 := by
              have hne_pg' : (pageAlignUp args.a0.toNat == pageAlignUp curBrk.toNat) = false := hne_pg
              have hnlt_pg' : ¬ pageAlignUp args.a0.toNat < pageAlignUp curBrk.toNat := hnlt_pg
              have hva_lim' : pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ env.cfg.vaLimit := hva_lim
              have hcanMap_g' : m.canMap (BitVec.ofNat 64 (pageAlignUp curBrk.toNat))
                  (pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat + BRK_GUARD_GAP) = true := hcanMap_g
              have hphys' : pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat ≤ os.physMemAvail := hphys
              simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit,
                LinuxOsState.rlimitAsExceeded, LinuxOsState.rlimitDataExceeded, hsig.2.2,
                hbs, hcur, env.vaLimit_eq, hq_f, hne_pg', hnlt_pg',
                hva_lim', hcanMap_g', hphys', decide_true, Bool.not_true, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte]
              rfl
            rw [hres]
            refine ⟨LinuxMem.mapZero_keepsFrozen m _ _, Or.inr (Or.inr ⟨rfl, rfl, rfl,
              LinuxMem.mapZero_userVaMapped (by omega) hva hbase_va, hsig,
              LinuxMemFrag.fragBrk brkStart args.a0 ⊙
                LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
                LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes,
              fun frame hfr => ?_, Or.inl ⟨rfl, rfl⟩⟩)⟩
            refine linuxMemRelOom_true_of_gib64_strip_upd (p1 := { val := 2 }) (p2 := {})
              hpre_va (vaPool_not_empty_of_val_pos (by omega))
              (by change ({} : VaAccount) ⊙ (({} : VaAccount) ⊙ ({} : VaAccount)) = _;
                  rw [vaAccount_empty_op, vaAccount_empty_op]; rfl)
              (Or.inl rfl) (fun hin => ?_) hfr
            rw [hpre_strip] at hin
            have h1 := linuxMemRel_upd_brk (brk' := args.a0) hin
            have h2 := linuxMemRel_mapZero_core (cfg := env.cfg) (zeroInit := false) (fVaOut := {})
              hgrow64 hcanMap ⟨rfl, rfl, rfl⟩ h1 (by
                have hunit_va : (LinuxMemFrag.fragBrk brkStart args.a0 ⊙ frame.stripOom).os.vaSlots = {} := by
                  change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op _
                rw [show ({} : LinuxMemFrag).os.vaSlots ⊙
                  (LinuxMemFrag.fragBrk brkStart args.a0 ⊙ frame.stripOom).os.vaSlots = {} by
                    rw [hunit_va]; exact vaAccount_empty_op _]
                exact vaSlotsRelCore_unit env.cfg _)
            dsimp only [Bool.false_eq_true, ↓reduceIte] at h2
            have h3 : LinuxMemRel env.cfg (m.mapZero (BitVec.ofNat 64 oldPage) growBytes)
                (((os.setBrk args.a0).setPhysMemAvail (os.physMemAvail - growBytes)).setVmAccounting
                  (os.totalVm + growBytes) (os.dataVm + growBytes))
                ((LinuxMemFrag.fragBrk brkStart args.a0 ⊙
                  LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
                  LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes).stripOom ⊙
                  frame.stripOom) := by
              have hstrip_post : (LinuxMemFrag.fragBrk brkStart args.a0 ⊙
                  LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
                  LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes).stripOom =
                  LinuxMemFrag.fragBrk brkStart args.a0 ⊙
                    LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
                    LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes := by
                apply LinuxMemFrag.ext <;> first | rfl | (apply LinuxUR.ext <;> rfl)
              rw [hstrip_post]
              have h2' : LinuxMemRel env.cfg (m.mapZero (BitVec.ofNat 64 oldPage) growBytes)
                  (os.setBrk args.a0)
                  ((LinuxMemFrag.fragBrk brkStart args.a0 ⊙
                    LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
                    LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes) ⊙
                    frame.stripOom) := by
                rwa [show (LinuxMemFrag.fragBrk brkStart args.a0 ⊙
                      LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
                      LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes) ⊙
                      frame.stripOom =
                    LinuxMemFrag.fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes ⊙
                      LinuxMemFrag.fragAnonRange (BitVec.ofNat 64 oldPage) growBytes ⊙ {} ⊙
                      (LinuxMemFrag.fragBrk brkStart args.a0 ⊙ frame.stripOom) by
                        rw [LinuxMemFrag.empty_op]; ac_rfl]
              rcases h2' with ⟨hd, hc, ha, hbrk', _, hfds, hfdc, hsi, hso, hse, hfs, hva',
                hsa, hsas, hsm, hsp, hoom'⟩
              exact ⟨hd, hc, ha, hbrk', Nat.zero_le _, hfds, hfdc, hsi, hso, hse, hfs, hva',
                hsa, hsas, hsm, hsp, hoom'⟩
            exact h3
          · have hres : AsmCore.execBrk env.abi args m os = SyscallResult.oom m os := by
              have hne_pg' : (pageAlignUp args.a0.toNat == pageAlignUp curBrk.toNat) = false := hne_pg
              have hnlt_pg' : ¬ pageAlignUp args.a0.toNat < pageAlignUp curBrk.toNat := hnlt_pg
              have hva_lim' : pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ env.cfg.vaLimit := hva_lim
              have hcanMap_g' : m.canMap (BitVec.ofNat 64 (pageAlignUp curBrk.toNat))
                  (pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat + BRK_GUARD_GAP) = true := hcanMap_g
              have hphys' : ¬ pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat ≤ os.physMemAvail := hphys
              simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit,
                LinuxOsState.rlimitAsExceeded, LinuxOsState.rlimitDataExceeded, hsig.2.2,
                hbs, hcur, env.vaLimit_eq, hq_f, hne_pg', hnlt_pg',
                hva_lim', hcanMap_g', decide_eq_false hphys', decide_true, Bool.not_true,
                Bool.not_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [hres]
            exact ⟨keepsFrozen_refl m, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
        · have hfail : (!decide (newPage + BRK_GUARD_GAP ≤ env.cfg.vaLimit) ||
              !m.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP)) = true := by
            by_cases h1 : newPage + BRK_GUARD_GAP ≤ env.cfg.vaLimit
            · have h2 : m.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) = false :=
                Bool.eq_false_iff.mpr fun ht => hguard ⟨h1, ht⟩
              simp [h1, h2]
            · simp [h1]
          have hres : AsmCore.execBrk env.abi args m os = SyscallResult.retVal m os curBrk := by
            have hne_pg' : (pageAlignUp args.a0.toNat == pageAlignUp curBrk.toNat) = false := hne_pg
            have hnlt_pg' : ¬ pageAlignUp args.a0.toNat < pageAlignUp curBrk.toNat := hnlt_pg
            have hfail' : (!decide (pageAlignUp args.a0.toNat + BRK_GUARD_GAP ≤ env.cfg.vaLimit) ||
                !m.canMap (BitVec.ofNat 64 (pageAlignUp curBrk.toNat))
                  (pageAlignUp args.a0.toNat - pageAlignUp curBrk.toNat + BRK_GUARD_GAP)) = true := hfail
            simp only [AsmCore.execBrk, LinuxOsState.checkBrkDataRlimit, hsig.2.2,
              hbs, hcur, env.vaLimit_eq, hq_f, hne_pg', hnlt_pg',
              hfail', Bool.false_eq_true, ↓reduceIte]
          rw [hres]
          exact ⟨keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig,
            LinuxMemFrag.fragBrk brkStart curBrk ⊙
              LinuxMemFrag.fragPhysMem growBytes ⊙
              LinuxMemFrag.fragVaSlotsAt .gib64 2,
            fun _ h => h, Or.inr ⟨rfl, rfl⟩⟩)⟩
    · refine (linuxStep_brk_at env g hne0 hge_start hnosh hgrow_le).to_oom_of_phys_non_gib64
        (physOomMono_execBrk env.abi args) ?_ rfl fun _ _ h => by
          rcases h with ⟨_, hf⟩ | ⟨_, hf⟩ <;> rw [hf] <;> rfl
      refine Or.inr ⟨g, hg, ?_⟩
      change ¬ VaPool.Empty (((({} : VaAccount) ⊙ (({} : VaAccount) ⊙ VaAccount.ofPool g { val := 2 })).pool g))
      rw [vaAccount_empty_op, vaAccount_empty_op, VaAccount.pool_ofPool_self]
      exact vaPool_not_empty_of_val_pos (by omega)

/-! ### 6b. OOM-Mode Anonymous `mmap` (`PROT_NONE` Unlimited & Bounded, `PROT_READ | PROT_WRITE`) -/

/-- Unlimited-size OOM-mode anonymous `mmap(..., PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS)` for any
    positive length `0 < args.a1.toNat`: requires `fragOomAllowed ⊙ fragVaSlotsAt .gib64 1` (zero
    physical memory, zero VA slot consumption), returning `fragOomAllowed ⊙ fragVaSlotsAt .gib64 1
    ⊙ fragProtNone base alignedLen ⊙ fragAnonRange base alignedLen` on success or transitioning to
    `.OutOfMemory` on virtual-address exhaustion. -/
theorem linuxStep_mmap_anon_protNone_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1 ⊙
          LinuxMemFrag.fragProtNone ret size ⊙ LinuxMemFrag.fragAnonRange ret size) := by
  intro size m os hva hsig hrel
  have hallow : allowOom = true := linuxMemRelOom_oomAllowed_eq_true hrel
  subst hallow
  have hiff := fun P => execMmapRel_anon_iff env (m := m) (os := os) (P := P)
    hlen_pos (Or.inr hprot) hflags hoff0
  constructor
  · by_cases hex : ∃ base, ValidMmapAddr env.cfg.vaLimit m base size
    · obtain ⟨base0, hval0⟩ := hex
      exact ⟨execMmapAt m os base0 size args.a2, fun P hP => (hiff P).mpr (Or.inl ⟨base0, hval0, hP⟩)⟩
    · exact ⟨SyscallResult.oom m os, fun P hP => (hiff P).mpr (Or.inr ⟨hex, hP⟩)⟩
  · intro P hP
    rcases (hiff P).mp hP with ⟨base, ⟨_, _, hmin, hpg, hlim, hcanMap⟩, hPb⟩ | ⟨_, hPoom⟩
    · have hlim48 := env.cfg.vaLimit_le
      have hsize64 : size ≤ 2 ^ 64 := by omega
      have hres := LinuxMem.execMmapAt_protNone m m os base size 0 0 0 hsig.2.2
      rw [hprot] at hPb
      refine ⟨execMmapAt m os base size MMAP_PROT_NONE, hPb,
        LinuxMem.execMmapAt_keepsFrozen (keepsFrozen_refl m) os base size MMAP_PROT_NONE 0,
        Or.inr (Or.inr ?_)⟩
      rw [hres, LinuxMem.setPhysMemAvail_add_zero]
      refine ⟨rfl, rfl, rfl,
        LinuxMem.setPermNonFrozen_userVaMapped
          (LinuxMem.mapZero_userVaMapped (by omega) hva hlim) base size Perm.protNone,
        hsig,
        LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1 ⊙
          LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size,
        fun frame hfr => ?_, hmin, hpg, hlim, rfl⟩
      have hpre_va : (LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1).os.vaSlots =
          VaAccount.ofPool .gib64 { val := 1 } := by
        change ({} : VaAccount) ⊙ VaAccount.ofPool .gib64 { val := 1 } = _
        exact vaAccount_empty_op _
      have hpost_va : (LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1 ⊙
          LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size).os.vaSlots =
          VaAccount.ofPool .gib64 { val := 1 } := by
        change ({} : VaAccount) ⊙ (VaAccount.ofPool .gib64 { val := 1 } ⊙ (({} : VaAccount) ⊙ {})) = _
        rw [vaAccount_empty_op, vaAccount_empty_op, vaAccount_op_empty]
      have hoom_eq : (LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1 ⊙
          LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size).os.oomMode =
          (LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1).os.oomMode := rfl
      refine linuxMemRelOom_true_of_gib64_strip_upd (p1 := { val := 1 }) (p2 := { val := 1 })
        hpre_va (vaPool_not_empty_of_val_pos (by omega)) hpost_va (Or.inr hoom_eq) (fun hin => ?_) hfr
      have hpre_strip : (LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1).stripOom = {} := by
        rw [LinuxMemFrag.stripOom_op]; exact LinuxMemFrag.empty_op {}
      rw [hpre_strip, LinuxMemFrag.empty_op] at hin
      have hm1 := linuxMemRel_mapZero_core (cfg := env.cfg) (zeroInit := false) (fVaOut := {})
        hsize64 hcanMap ⟨rfl, rfl, rfl⟩ hin (by
          change VaSlotsRelCore env.cfg _ (({} : VaAccount) ⊙ ({} : VaAccount))
          rw [vaAccount_empty_op]; exact vaSlotsRelCore_unit env.cfg _)
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hm1
      have hm2 := (linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := true)
        (addr := base) (size := size) hsize64 (by
          rwa [show fragDataExclCore false base size ⊙
              (LinuxMemFrag.fragAnonRange base size ⊙ frame.stripOom) =
            LinuxMemFrag.fragPtsToUninit base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙ {} ⊙
              frame.stripOom by
                simp only [fragDataExclCore, Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.empty_op]])).2.2.2
      have hpost_strip : (LinuxMemFrag.fragOomAllowed ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 1 ⊙
          LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size).stripOom =
          fragDataExclCore true base size ⊙ LinuxMemFrag.fragAnonRange base size := by
        rw [LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op]
        have h1 : LinuxMemFrag.fragOomAllowed.stripOom = {} := rfl
        have h2 : (LinuxMemFrag.fragVaSlotsAt .gib64 1).stripOom = {} := rfl
        have h3 : (LinuxMemFrag.fragProtNone base size).stripOom = fragDataExclCore true base size := rfl
        have h4 : (LinuxMemFrag.fragAnonRange base size).stripOom = LinuxMemFrag.fragAnonRange base size := rfl
        rw [h1, h2, h3, h4, LinuxMemFrag.empty_op, LinuxMemFrag.empty_op]
      rw [hpost_strip]
      rwa [show (fragDataExclCore true base size ⊙ LinuxMemFrag.fragAnonRange base size) ⊙ frame.stripOom =
        fragDataExclCore true base size ⊙ (LinuxMemFrag.fragAnonRange base size ⊙ frame.stripOom) by ac_rfl]
    · exact ⟨SyscallResult.oom m os, hPoom, keepsFrozen_refl m, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩

/-- OOM-mode unified anonymous `mmap` with `PROT_NONE`. -/
theorem linuxStep_mmap_anon_protNone_gen_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) (withVma : Bool) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragProtNone ret size ⊙ LinuxMemFrag.fragAnonRange ret size ⊙
          (if withVma then LinuxMemFrag.fragVmaTokenAt g ret size else {})) := by
  intro size
  cases allowOom with
  | false => exact (linuxStep_mmap_anon_protNone_gen env g withVma hlen_pos hsize hprot hflags hoff0).toOomFalse
  | true =>
    by_cases hg : g = .gib64
    · subst hg
      intro m os hva hsig _
      have hiff := fun P => execMmapRel_anon_iff env (m := m) (os := os) (P := P)
        hlen_pos (Or.inr hprot) hflags hoff0
      constructor
      · by_cases hex : ∃ base, ValidMmapAddr env.cfg.vaLimit m base size
        · obtain ⟨base0, hval0⟩ := hex
          exact ⟨execMmapAt m os base0 size args.a2, fun P hP => (hiff P).mpr (Or.inl ⟨base0, hval0, hP⟩)⟩
        · exact ⟨SyscallResult.oom m os, fun P hP => (hiff P).mpr (Or.inr ⟨hex, hP⟩)⟩
      · intro P hP
        rcases (hiff P).mp hP with ⟨base, ⟨_, _, hmin, hpg, hlim, hcanMap⟩, hPb⟩ | ⟨_, hPoom⟩
        · have hlim48 := env.cfg.vaLimit_le
          have hsize64 : size ≤ 2 ^ 64 := by omega
          have hres := LinuxMem.execMmapAt_protNone m m os base size 0 0 0 hsig.2.2
          rw [hprot] at hPb
          refine ⟨execMmapAt m os base size MMAP_PROT_NONE, hPb,
            LinuxMem.execMmapAt_keepsFrozen (keepsFrozen_refl m) os base size MMAP_PROT_NONE 0,
            Or.inr (Or.inr ?_)⟩
          rw [hres, LinuxMem.setPhysMemAvail_add_zero]
          let fVma := if withVma then LinuxMemFrag.fragVmaTokenAt .gib64 base size else {}
          refine ⟨rfl, rfl, rfl,
            LinuxMem.setPermNonFrozen_userVaMapped
              (LinuxMem.mapZero_userVaMapped (by omega) hva hlim) base size Perm.protNone,
            hsig,
            LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma,
            fun frame hfr => ?_, hmin, hpg, hlim, rfl⟩
          let p2 : VaPool := if withVma then
            { tokens := fun a sz => if (size != 0) && (a == base && sz == size) then 1 else 0 }
          else {}
          have hpost_va : (LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma).os.vaSlots =
              VaAccount.ofPool .gib64 p2 := by
            change ({} : VaAccount) ⊙ (({} : VaAccount) ⊙ fVma.os.vaSlots) = _
            rw [vaAccount_empty_op, vaAccount_empty_op]
            cases withVma <;> rfl
          have hpost_oom : (LinuxMemFrag.fragProtNone base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma).os.oomMode = none := by
            cases withVma <;> rfl
          refine linuxMemRelOom_true_of_gib64_strip_upd (p1 := { val := 2 }) (p2 := p2)
            rfl (vaPool_not_empty_of_val_pos (by omega)) hpost_va (Or.inl hpost_oom) (fun hin => ?_) hfr
          have hpre_strip : (LinuxMemFrag.fragVaSlotsAt .gib64 2).stripOom = {} := rfl
          rw [hpre_strip, LinuxMemFrag.empty_op] at hin
          have hm1 := linuxMemRel_mapZero_core (cfg := env.cfg) (zeroInit := false) (fVaOut := {})
            hsize64 hcanMap ⟨rfl, rfl, rfl⟩ hin (by
              change VaSlotsRelCore env.cfg _ (({} : VaAccount) ⊙ ({} : VaAccount))
              rw [vaAccount_empty_op]; exact vaSlotsRelCore_unit env.cfg _)
          dsimp only [Bool.false_eq_true, ↓reduceIte] at hm1
          have hm2 := (linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := true)
            (addr := base) (size := size) hsize64 (by
              rwa [show fragDataExclCore false base size ⊙
                  (LinuxMemFrag.fragAnonRange base size ⊙ frame.stripOom) =
                LinuxMemFrag.fragPtsToUninit base size ⊙ LinuxMemFrag.fragAnonRange base size ⊙ {} ⊙
                  frame.stripOom by
                    simp only [fragDataExclCore, Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.empty_op]])).2.2.2
          have hpost_strip : (LinuxMemFrag.fragProtNone base size ⊙
              LinuxMemFrag.fragAnonRange base size ⊙ fVma).stripOom =
              fragDataExclCore true base size ⊙ LinuxMemFrag.fragAnonRange base size := by
            rw [LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op]
            have h1 : (LinuxMemFrag.fragProtNone base size).stripOom = fragDataExclCore true base size := rfl
            have h2 : (LinuxMemFrag.fragAnonRange base size).stripOom = LinuxMemFrag.fragAnonRange base size := rfl
            have h3 : fVma.stripOom = {} := by cases withVma <;> rfl
            rw [h1, h2, h3, LinuxMemFrag.op_empty]
          rw [hpost_strip]
          rwa [show (fragDataExclCore true base size ⊙ LinuxMemFrag.fragAnonRange base size) ⊙ frame.stripOom =
            fragDataExclCore true base size ⊙ (LinuxMemFrag.fragAnonRange base size ⊙ frame.stripOom) by ac_rfl]
        · exact ⟨SyscallResult.oom m os, hPoom, keepsFrozen_refl m, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · refine (linuxStep_mmap_anon_protNone_gen env g withVma hlen_pos hsize hprot hflags hoff0).to_oom_of_phys_non_gib64
        (physOomMono_execMmapRel env.abi args) (nonGib64Active_of_fragVaSlotsAt hg (by omega)) rfl
        fun _ _ ⟨_, _, _, hf⟩ => by rw [hf]; cases withVma <;> rfl

theorem linuxStep_mmap_anon_protNone_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragProtNone ret size ⊙ LinuxMemFrag.fragAnonRange ret size) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.op_empty] using
    linuxStep_mmap_anon_protNone_gen_oom env (allowOom := allowOom) g false
      (onExit := onExit) (onOom := onOom) hlen_pos hsize hprot hflags hoff0

theorem linuxStep_mmap_anon_protNone_vma_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragProtNone ret size ⊙ LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size) :=
  linuxStep_mmap_anon_protNone_gen_oom env g true hlen_pos hsize hprot hflags hoff0

/-- Shared `.gib64` OOM-mode `mmap(..., PROT_READ | PROT_WRITE)` helper parameterized by
    input slot count `kIn > 0`, output slot count `kOut`, `zeroInit`, and `withVma`. -/
private theorem linuxStep_mmap_anon_rw_gib64_oom_core (env : LinuxSyscallEnv)
    (zeroInit withVma : Bool) (kIn kOut : Nat) (hkIn : 0 < kIn) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env true AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 kIn) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = (if zeroInit then LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit ret size) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          (if withVma then LinuxMemFrag.fragVmaTokenAt .gib64 ret size else {}) ⊙
          (if kOut == 0 then {} else LinuxMemFrag.fragVaSlotsAt .gib64 kOut)) := by
  intro size m os hva hsig _
  have hiff := fun P => execMmapRel_anon_iff env (m := m) (os := os) (P := P)
    hlen_pos (Or.inl hprot) hflags hoff0
  constructor
  · by_cases hex : ∃ base, ValidMmapAddr env.cfg.vaLimit m base size
    · obtain ⟨base0, hval0⟩ := hex
      exact ⟨execMmapAt m os base0 size args.a2, fun P hP => (hiff P).mpr (Or.inl ⟨base0, hval0, hP⟩)⟩
    · exact ⟨SyscallResult.oom m os, fun P hP => (hiff P).mpr (Or.inr ⟨hex, hP⟩)⟩
  · intro P hP
    rcases (hiff P).mp hP with ⟨base, ⟨_, _, hmin, hpg, hlim, hcanMap⟩, hPb⟩ | ⟨_, hPoom⟩
    · rw [hprot] at hPb
      by_cases hphys : size ≤ os.physMemAvail
      · have hlim48 := env.cfg.vaLimit_le
        have hsize64 : size ≤ 2 ^ 64 := by omega
        have hres := LinuxMem.execMmapAt_rw (mem := m) (baseMem := m) (os := os) (base := base)
          (size := size) (reclaimed := 0) (oldMapped := 0) (oldData := 0) hsig.2.2 (by omega)
        let fData := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                     else LinuxMemFrag.fragPtsToUninit base size
        let fVma := if withVma then LinuxMemFrag.fragVmaTokenAt .gib64 base size else {}
        let fSlots := if kOut == 0 then {} else LinuxMemFrag.fragVaSlotsAt .gib64 kOut
        refine ⟨execMmapAt m os base size MMAP_PROT_RW, hPb,
          LinuxMem.execMmapAt_keepsFrozen (keepsFrozen_refl m) os base size MMAP_PROT_RW 0,
          Or.inr (Or.inr ?_)⟩
        rw [hres, Nat.add_zero]
        refine ⟨rfl, rfl, rfl, LinuxMem.mapZero_userVaMapped (by omega) hva hlim, hsig,
          fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma ⊙ fSlots,
          fun frame hfr => ?_, hmin, hpg, hlim, rfl⟩
        have hpre_va : (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 kIn).os.vaSlots =
            VaAccount.ofPool .gib64 { val := kIn } := by
          change ({} : VaAccount) ⊙ VaAccount.ofPool .gib64 { val := kIn } = _
          exact vaAccount_empty_op _
        let pVma : VaPool := if withVma then
          { tokens := fun a sz => if (size != 0) && (a == base && sz == size) then 1 else 0 }
        else {}
        let pSlots : VaPool := if kOut == 0 then {} else { val := kOut }
        have hpost_va : (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma ⊙ fSlots).os.vaSlots =
            VaAccount.ofPool .gib64 (VaPool.add pVma pSlots) := by
          have hfd_va : fData.os.vaSlots = {} := by cases zeroInit <;> rfl
          change fData.os.vaSlots ⊙ (({} : VaAccount) ⊙ (fVma.os.vaSlots ⊙ fSlots.os.vaSlots)) = _
          rw [hfd_va, vaAccount_empty_op, vaAccount_empty_op]
          cases withVma <;> cases hko : (kOut == 0) <;>
            simp [fVma, fSlots, pVma, pSlots, hko, LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragVaSlotsAt] <;>
            rfl
        have hpost_oom : (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma ⊙ fSlots).os.oomMode = none := by
          dsimp only [fData, fVma, fSlots]
          cases zeroInit <;> cases withVma <;> cases (kOut == 0) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
        refine linuxMemRelOom_true_of_gib64_strip_upd (p1 := { val := kIn })
          (p2 := VaPool.add pVma pSlots) hpre_va (vaPool_not_empty_of_val_pos hkIn)
          hpost_va (Or.inl hpost_oom) (fun hin => ?_) hfr
        have hpre_strip : (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 kIn).stripOom = {} := by
          rw [LinuxMemFrag.stripOom_op]; exact LinuxMemFrag.empty_op {}
        rw [hpre_strip, LinuxMemFrag.empty_op] at hin
        have hm1 := linuxMemRel_mapZero_core (cfg := env.cfg) (zeroInit := zeroInit) (fVaOut := {})
          hsize64 hcanMap ⟨rfl, rfl, rfl⟩ hin (by
            change VaSlotsRelCore env.cfg _ (({} : VaAccount) ⊙ ({} : VaAccount))
            rw [vaAccount_empty_op]; exact vaSlotsRelCore_unit env.cfg _)
        have hpost_strip : (fData ⊙ LinuxMemFrag.fragAnonRange base size ⊙ fVma ⊙ fSlots).stripOom =
            fData ⊙ LinuxMemFrag.fragAnonRange base size := by
          have hfd_s : fData.stripOom = fData := by cases zeroInit <;> rfl
          have han_s : (LinuxMemFrag.fragAnonRange base size).stripOom = LinuxMemFrag.fragAnonRange base size := rfl
          have hvma_s : fVma.stripOom = {} := by cases withVma <;> rfl
          have hsl_s : fSlots.stripOom = {} := by
            dsimp only [fSlots]; cases (kOut == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
          rw [LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op,
            hfd_s, han_s, hvma_s, hsl_s, LinuxMemFrag.op_empty, LinuxMemFrag.op_empty]
        rw [hpost_strip]
        have hm1' : LinuxMemRel env.cfg (m.mapZero base size) os
            ((fData ⊙ LinuxMemFrag.fragAnonRange base size) ⊙ frame.stripOom) := by
          simpa only [fData, LinuxMemFrag.empty_op, Iris.ORA.assoc] using hm1
        rcases hm1' with ⟨hd, hc, ha, hbrk', _, hfds, hfdc, hsi, hso, hse, hfs, hva',
          hsa, hsas, hsm, hsp, hoom'⟩
        exact ⟨hd, hc, ha, hbrk', by cases zeroInit <;> exact Nat.zero_le _, hfds, hfdc, hsi, hso, hse, hfs, hva',
          hsa, hsas, hsm, hsp, hoom'⟩
      · have hoom_eq : execMmapAt m os base size MMAP_PROT_RW = SyscallResult.oom m os := by
          unfold execMmapAt LinuxOsState.rlimitAsExceeded LinuxOsState.rlimitDataExceeded
          have hp_ne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
          simp only [hp_ne, hsig.2.2, Nat.add_zero, decide_eq_false hphys, Bool.not_false,
            Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hoom_eq] at hPb
        exact ⟨SyscallResult.oom m os, hPb, keepsFrozen_refl m, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨SyscallResult.oom m os, hPoom, keepsFrozen_refl m, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩

/-- OOM-mode unified anonymous `mmap` with `PROT_READ | PROT_WRITE`. -/
theorem linuxStep_mmap_anon_rw_gen_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) (zeroInit withVma : Bool) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = (if zeroInit then LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit ret size) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          (if withVma then LinuxMemFrag.fragVmaTokenAt g ret size else {})) := by
  intro size
  cases allowOom with
  | false => exact (linuxStep_mmap_anon_rw_gen env g zeroInit withVma hlen_pos hsize hprot hflags hoff0).toOomFalse
  | true =>
    by_cases hg : g = .gib64
    · subst hg
      simpa only [beq_self_eq_true, ↓reduceIte, LinuxMemFrag.op_empty] using
        linuxStep_mmap_anon_rw_gib64_oom_core env zeroInit withVma 2 0 (by omega)
          (onExit := onExit) (onOom := onOom) hlen_pos hprot hflags hoff0
    · refine (linuxStep_mmap_anon_rw_gen env g zeroInit withVma hlen_pos hsize hprot hflags hoff0).to_oom_of_phys_non_gib64
        (physOomMono_execMmapRel env.abi args) ?_ rfl fun _ _ ⟨_, _, _, hf⟩ => by
          rw [hf]; cases zeroInit <;> cases withVma <;> rfl
      refine Or.inr ⟨g, hg, ?_⟩
      change ¬ VaPool.Empty (((({} : VaAccount) ⊙ VaAccount.ofPool g { val := 2 }).pool g))
      rw [vaAccount_empty_op, VaAccount.pool_ofPool_self]
      exact vaPool_not_empty_of_val_pos (by omega)

theorem linuxStep_mmap_anon_rw_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size ⊙ LinuxMemFrag.fragAnonRange ret size) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.op_empty] using
    linuxStep_mmap_anon_rw_gen_oom env (allowOom := allowOom) g false false
      (onExit := onExit) (onOom := onOom) hlen_pos hsize hprot hflags hoff0

theorem linuxStep_mmap_anon_rw_zero_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange ret size) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.op_empty] using
    linuxStep_mmap_anon_rw_gen_oom env (allowOom := allowOom) g true false
      (onExit := onExit) (onOom := onOom) hlen_pos hsize hprot hflags hoff0

theorem linuxStep_mmap_anon_rw_vma_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size ⊙ LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size) :=
  linuxStep_mmap_anon_rw_gen_oom env g false true hlen_pos hsize hprot hflags hoff0

theorem linuxStep_mmap_anon_rw_zero_vma_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g 2) onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size) :=
  linuxStep_mmap_anon_rw_gen_oom env g true true hlen_pos hsize hprot hflags hoff0

private theorem linuxStep_mmap_anon_rw_vma_large_gen_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) (zeroInit : Bool)
    (hmib : g = .mib64 → 2 ^ 48 ≤ env.cfg.vaLimit ∧ env.cfg.initSupply .mib64 ≤ 4190000)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk_res : g.largeMmapReserve (pageAlignUp args.a1.toNat) ≤
      k + vmaTokenSlotCost g (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g (k + vmaTokenSlotCost g size))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = (if zeroInit then LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8)
                 else LinuxMemFrag.fragPtsToUninit ret size) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size ⊙
          LinuxMemFrag.fragVaSlotsAt g k) := by
  intro size
  have hcost_pos : 0 < k + vmaTokenSlotCost g size := by
    have := vmaTokenSlotCost_ge_two g size; omega
  cases allowOom with
  | false =>
    exact (linuxStep_mmap_anon_rw_vma_large_gen env g zeroInit hmib hlen_pos hsize hprot hflags hoff0 hk_res).toOomFalse
  | true =>
    by_cases hg : g = .gib64
    · subst hg
      have hm := linuxStep_mmap_anon_rw_gib64_oom_core env zeroInit true
        (k + vmaTokenSlotCost .gib64 size) k hcost_pos
        (onExit := onExit) (onOom := onOom) hlen_pos hprot hflags hoff0
      refine LinuxSyscallStepOom.mono hm (fun _ h => h) (fun _ _ h => h) fun ret fPost h => ?_
      rcases h with ⟨hmin, hpg, hlim, hf⟩
      refine ⟨hmin, hpg, hlim, ?_⟩
      rw [hf]
      dsimp only [size]
      cases k with
      | zero =>
        have h0 : LinuxMemFrag.fragVaSlotsAt .gib64 0 = {} := rfl
        simp only [beq_self_eq_true, ↓reduceIte, h0]
      | succ k' =>
        have hne : (Nat.succ k' == 0) = false := rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
    · refine (linuxStep_mmap_anon_rw_vma_large_gen env g zeroInit hmib hlen_pos hsize hprot hflags hoff0 hk_res).to_oom_of_phys_non_gib64
        (physOomMono_execMmapRel env.abi args) ?_ rfl fun _ _ ⟨_, _, _, hf⟩ => by
          rw [hf]; cases zeroInit <;> rfl
      refine Or.inr ⟨g, hg, ?_⟩
      change ¬ VaPool.Empty (((({} : VaAccount) ⊙ VaAccount.ofPool g { val := k + vmaTokenSlotCost g size }).pool g))
      rw [vaAccount_empty_op, VaAccount.pool_ofPool_self]
      exact vaPool_not_empty_of_val_pos hcost_pos

theorem linuxStep_mmap_anon_rw_vma_large_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity)
    (hmib : g = .mib64 → 2 ^ 48 ≤ env.cfg.vaLimit ∧ env.cfg.initSupply .mib64 ≤ 4190000)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk_res : g.largeMmapReserve (pageAlignUp args.a1.toNat) ≤
      k + vmaTokenSlotCost g (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g (k + vmaTokenSlotCost g size))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size ⊙
          LinuxMemFrag.fragVaSlotsAt g k) :=
  linuxStep_mmap_anon_rw_vma_large_gen_oom env g false hmib hlen_pos hsize hprot hflags hoff0 hk_res

theorem linuxStep_mmap_anon_rw_zero_vma_large_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity)
    (hmib : g = .mib64 → 2 ^ 48 ≤ env.cfg.vaLimit ∧ env.cfg.initSupply .mib64 ≤ 4190000)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk_res : g.largeMmapReserve (pageAlignUp args.a1.toNat) ≤
      k + vmaTokenSlotCost g (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt g (k + vmaTokenSlotCost g size))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVmaTokenAt g ret size ⊙
          LinuxMemFrag.fragVaSlotsAt g k) :=
  linuxStep_mmap_anon_rw_vma_large_gen_oom env g true hmib hlen_pos hsize hprot hflags hoff0 hk_res

theorem linuxStep_mmap_anon_rw_gib2_triple_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (hlim : 2 ^ 48 ≤ env.cfg.vaLimit)
    (hsup : env.cfg.initSupply .gib2 ≤ 130800)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk : 87380 ≤ k + 4) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 (k + 4))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsToUninit ret size ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVaSlotsAt .gib2 k) := by
  refine (linuxStep_mmap_anon_rw_gib2_triple env hlim hsup hlen_pos hsize hprot hflags hoff0 hk).to_oom_of_phys_non_gib64
    (physOomMono_execMmapRel env.abi args) ?_ rfl fun _ _ ⟨_, _, _, hf⟩ => by rw [hf]; rfl
  refine Or.inr ⟨.gib2, by decide, ?_⟩
  change ¬ VaPool.Empty (((({} : VaAccount) ⊙ VaAccount.ofPool .gib2 { val := k + 4 }).pool .gib2))
  rw [vaAccount_empty_op, VaAccount.pool_ofPool_self]
  exact vaPool_not_empty_of_val_pos (by omega)

theorem linuxStep_mmap_anon_rw_zero_gib2_triple_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (hlim : 2 ^ 48 ≤ env.cfg.vaLimit)
    (hsup : env.cfg.initSupply .gib2 ≤ 130800)
    {args : SyscallArgs} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hsize : pageAlignUp args.a1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64)
    (hk : 87380 ≤ k + 4) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (LinuxMemFrag.fragPhysMem size ⊙ LinuxMemFrag.fragVaSlotsAt .gib2 (k + 4))
      onExit onOom
      (fun ret fPost =>
        MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
        ret.toNat + size ≤ env.cfg.vaLimit ∧
        fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange ret size ⊙
          LinuxMemFrag.fragVaSlotsAt .gib2 k) := by
  refine (linuxStep_mmap_anon_rw_zero_gib2_triple env hlim hsup hlen_pos hsize hprot hflags hoff0 hk).to_oom_of_phys_non_gib64
    (physOomMono_execMmapRel env.abi args) ?_ rfl fun _ _ ⟨_, _, _, hf⟩ => by rw [hf]; rfl
  refine Or.inr ⟨.gib2, by decide, ?_⟩
  change ¬ VaPool.Empty (((({} : VaAccount) ⊙ VaAccount.ofPool .gib2 { val := k + 4 }).pool .gib2))
  rw [vaAccount_empty_op, VaAccount.pool_ofPool_self]
  exact vaPool_not_empty_of_val_pos (by omega)

/-! ### 6c. OOM-Mode `MAP_FIXED` Anonymous `mmap` -/

private theorem execMmapAt_fixed_perm_none_mono {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {size : Nat} {prot : BitVec 64}
    (hall_mp : m.allPerm (·.mapped) addr size = true)
    (reclaimed oldMapped oldData : Nat) {a : BitVec 64} (ha : m.perm a = none) :
    (execMmapAt m os addr size prot (m.unmapNonFrozen addr size) reclaimed oldMapped oldData).mem.perm a = none := by
  have hout : ¬ (a - addr).toNat < size := by
    intro hlt
    have hmp := LinuxMem.pointwise_of_allPerm hall_mp hlt
    rw [LinuxMem.add_sub_toNat_cancel, ha] at hmp
    cases hmp
  unfold execMmapAt
  split
  · split
    · exact ha
    · dsimp only [SyscallResult.retVal]
      rw [LinuxMem.setPermNonFrozen_perm_none_mono]
      rw [LinuxMem.mapZero_perm]
      simp only [hout, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact LinuxMem.unmapNonFrozen_perm_none_mono m addr size ha
  · split
    · exact ha
    · split
      · exact ha
      · dsimp only [SyscallResult.retVal]
        rw [LinuxMem.mapZero_perm]
        simp only [hout, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact LinuxMem.unmapNonFrozen_perm_none_mono m addr size ha

theorem linuxStep_mmap_fixed_protNone_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : args.a5 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ args.a0.toNat)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args f onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = LinuxMemFrag.fragProtNone args.a0 size ⊙
          LinuxMemFrag.fragAnonRange args.a0 size ⊙
          LinuxMemFrag.fragPhysMem refund) := by
  intro size
  have hfos := rawMunmapRegionCore_os hreg
  refine (linuxStep_mmap_fixed_protNone env hprot hflags hoff0 hpg hmin hlen_pos hlim hreg).to_oom_of_phys_perm_mono
    (physOomMono_execMmapRel env.abi args)
    (by rw [hfos]) (by rw [hfos])
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os P _ _ hrel hP => ?_
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ {}) := by simpa only [LinuxMemFrag.op_empty] using hrel
  obtain ⟨_, _, hall_nf, hall_mp, _, _, _, _, _, _⟩ := linuxMemRel_unmapNonFrozen_region hreg hrel0
  have hiff := fun Q => execMmapRel_fixed_iff env (m := m) (os := os) (P := Q)
    (Or.inr hprot) hflags hoff0 hpg hmin hlen_pos hlim hall_nf
  exact (hiff _).mpr ⟨(hiff P).mp hP, fun a ha => execMmapAt_fixed_perm_none_mono hall_mp _ _ _ ha⟩

theorem linuxStep_mmap_fixed_rw_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : args.a5 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ args.a0.toNat)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (f ⊙ LinuxMemFrag.fragPhysMem (size - refund)) onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = LinuxMemFrag.fragPtsToUninit args.a0 size ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  have hfos := rawMunmapRegionCore_os hreg
  refine (linuxStep_mmap_fixed_rw env hprot hflags hoff0 hpg hmin hlen_pos hlim hreg).to_oom_of_phys_perm_mono
    (physOomMono_execMmapRel env.abi args)
    (by change f.os.vaSlots ⊙ ({} : VaAccount) = {}; rw [hfos]; exact vaAccount_empty_op _)
    (by change f.os.oomMode ⊙ none = none; rw [hfos]; rfl)
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os P _ _ hrel hP => ?_
  obtain ⟨_, _, hall_nf, hall_mp, _, _, _, _, _, _⟩ := linuxMemRel_unmapNonFrozen_region hreg hrel
  have hiff := fun Q => execMmapRel_fixed_iff env (m := m) (os := os) (P := Q)
    (Or.inl hprot) hflags hoff0 hpg hmin hlen_pos hlim hall_nf
  exact (hiff _).mpr ⟨(hiff P).mp hP, fun a ha => execMmapAt_fixed_perm_none_mono hall_mp _ _ _ ha⟩

theorem linuxStep_mmap_fixed_rw_zero_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : args.a5 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ args.a0.toNat)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom AsmCore.execMmapRel args
      (f ⊙ LinuxMemFrag.fragPhysMem (size - refund)) onExit onOom
      (fun ret fPost =>
        ret = args.a0 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  have hfos := rawMunmapRegionCore_os hreg
  refine (linuxStep_mmap_fixed_rw_zero env hprot hflags hoff0 hpg hmin hlen_pos hlim hreg).to_oom_of_phys_perm_mono
    (physOomMono_execMmapRel env.abi args)
    (by change f.os.vaSlots ⊙ ({} : VaAccount) = {}; rw [hfos]; exact vaAccount_empty_op _)
    (by change f.os.oomMode ⊙ none = none; rw [hfos]; rfl)
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os P _ _ hrel hP => ?_
  obtain ⟨_, _, hall_nf, hall_mp, _, _, _, _, _, _⟩ := linuxMemRel_unmapNonFrozen_region hreg hrel
  have hiff := fun Q => execMmapRel_fixed_iff env (m := m) (os := os) (P := Q)
    (Or.inl hprot) hflags hoff0 hpg hmin hlen_pos hlim hall_nf
  exact (hiff _).mpr ⟨(hiff P).mp hP, fun a ha => execMmapAt_fixed_perm_none_mono hall_mp _ _ _ ha⟩

end AtomSep
