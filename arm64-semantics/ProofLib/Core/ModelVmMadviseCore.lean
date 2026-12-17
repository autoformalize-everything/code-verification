/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Mm.Madvise
public import ProofLib.Core.ModelVmSyscallsCore

/-!
# Architecture-Neutral Virtual-Memory `madvise` Syscall Core (`ProofLib.Core.ModelVmMadviseCore`)

- **Layer / Role**: Internal engine VM syscall library (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**:
  1. Pointwise `AsmCore.Memory` preservation lemmas for `Mem.zeroNonFrozen` and
     `Mem.madvFreeNonFrozen`.
  2. Frame-preserving `LinuxMemRel` update lemmas for `MADV_DONTNEED` (`zeroNonFrozen`) and
     `MADV_FREE` (`madvFreeNonFrozen`), plus anonymous-range extraction (`fragAnonRange`).
  3. ISA-agnostic `LinuxSyscallStep` soundness theorems for `AsmCore.execMadvise`:
     `invalid_advice`, `zero`, `noop`, `wipeonfork`, `dontneed`, and `free`.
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

/-! ## 1. Pure `Memory` Pointwise Lemmas (`zeroNonFrozen` & `madvFreeNonFrozen`) -/

namespace LinuxMem

theorem zeroNonFrozen_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    KeepsFrozen m (m.zeroNonFrozen base len) := fun _ hf => by
  simp only [Mem.zeroNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem madvFreeNonFrozen_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    KeepsFrozen m (m.madvFreeNonFrozen base len) := fun _ hf => by
  simp only [Mem.madvFreeNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem zeroNonFrozen_cells_in (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : (a - base).toNat < len)
    (hmp : (m.perm a).mapped = true) (hnf : (m.perm a).frozen = false) :
    (m.zeroNonFrozen base len).cells a =
      some ((m.perm a).map (fun p => (p, { lazyFree := false, anon := m.isAnon a })), 0#8) := by
  unfold Mem.zeroNonFrozen
  simp only [hidx, hmp, hnf, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem zeroNonFrozen_cells_out (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : ¬ (a - base).toNat < len) :
    (m.zeroNonFrozen base len).cells a = m.cells a := by
  unfold Mem.zeroNonFrozen
  simp only [hidx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem zeroNonFrozen_perm (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.zeroNonFrozen base len).perm a = m.perm a := by
  have hc : (m.zeroNonFrozen base len).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map (fun p => (p, { lazyFree := false, anon := m.isAnon a })), 0#8)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hmp : (m.perm a).mapped = true :=
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    obtain ⟨p0, hp0⟩ : ∃ p0, m.perm a = some p0 := Option.isSome_iff_exists.mp hmp
    simp only [h, ↓reduceIte] at hc
    rw [hp0] at hc ⊢
    simp only [Mem.perm, hc, Option.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Mem.perm, hc]

theorem zeroNonFrozen_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.zeroNonFrozen base len).isAnon a = m.isAnon a := by
  have hc : (m.zeroNonFrozen base len).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map (fun p => (p, { lazyFree := false, anon := m.isAnon a })), 0#8)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hmp : (m.perm a).mapped = true :=
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    obtain ⟨p0, hp0⟩ : ∃ p0, m.perm a = some p0 := Option.isSome_iff_exists.mp hmp
    simp only [h, ↓reduceIte] at hc
    rw [hp0] at hc
    simp only [Mem.isAnon, hc, Option.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Mem.isAnon, hc]

theorem zeroNonFrozen_userVaMapped {vaLimit : Nat} {m : Memory}
    (hva : UserVaMappedCore vaLimit m) (base : BitVec 64) (len : Nat) :
    UserVaMappedCore vaLimit (m.zeroNonFrozen base len) :=
  fun a hm => hva a (zeroNonFrozen_perm m base len a ▸ hm)

theorem madvFreeNonFrozen_cells_in (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : (a - base).toNat < len)
    (hmp : (m.perm a).mapped = true) (hnf : (m.perm a).frozen = false) :
    (m.madvFreeNonFrozen base len).cells a =
      some ((m.perm a).map (fun p => (p, { lazyFree := true, anon := m.isAnon a })), m.read8 a) := by
  unfold Mem.madvFreeNonFrozen
  simp only [hidx, hmp, hnf, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem madvFreeNonFrozen_cells_out (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : ¬ (a - base).toNat < len) :
    (m.madvFreeNonFrozen base len).cells a = m.cells a := by
  unfold Mem.madvFreeNonFrozen
  simp only [hidx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem madvFreeNonFrozen_perm (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.madvFreeNonFrozen base len).perm a = m.perm a := by
  have hc : (m.madvFreeNonFrozen base len).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map (fun p => (p, { lazyFree := true, anon := m.isAnon a })), m.read8 a)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hmp : (m.perm a).mapped = true :=
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    obtain ⟨p0, hp0⟩ : ∃ p0, m.perm a = some p0 := Option.isSome_iff_exists.mp hmp
    simp only [h, ↓reduceIte] at hc
    rw [hp0] at hc ⊢
    simp only [Mem.perm, hc, Option.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Mem.perm, hc]

theorem madvFreeNonFrozen_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.madvFreeNonFrozen base len).isAnon a = m.isAnon a := by
  have hc : (m.madvFreeNonFrozen base len).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map (fun p => (p, { lazyFree := true, anon := m.isAnon a })), m.read8 a)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hmp : (m.perm a).mapped = true :=
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    obtain ⟨p0, hp0⟩ : ∃ p0, m.perm a = some p0 := Option.isSome_iff_exists.mp hmp
    simp only [h, ↓reduceIte] at hc
    rw [hp0] at hc
    simp only [Mem.isAnon, hc, Option.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Mem.isAnon, hc]

theorem madvFreeNonFrozen_userVaMapped {vaLimit : Nat} {m : Memory}
    (hva : UserVaMappedCore vaLimit m) (base : BitVec 64) (len : Nat) :
    UserVaMappedCore vaLimit (m.madvFreeNonFrozen base len) :=
  fun a hm => hva a (madvFreeNonFrozen_perm m base len a ▸ hm)

end LinuxMem

/-! ## 2. `LinuxMemRel` Frame-Preserving Updates (`allAnon`, `zeroNonFrozen`, `madvFreeNonFrozen`) -/

section LinuxMemRelMadvise

variable {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}

/-- Extract `m.allAnon addr size = true` from `fragAnonRange addr size` on a mapped range. -/
theorem linuxMemRel_allAnon_of_fragAnonRange {addr : BitVec 64} {size : Nat} {frame : LinuxMemFrag}
    (hsize64 : size ≤ 2 ^ 64)
    (hall_mp : m.allPerm (·.mapped) addr size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragAnonRange addr size ⊙ frame)) :
    m.allAnon addr size = true := by
  have hr_an := linuxMemRel_mono_left hrel
  refine LinuxMem.allAnon_of_pointwise fun i hi => ?_
  let a := addr + BitVec.ofNat 64 i
  have hsub : (a - addr).toNat = i := LinuxMem.sub_add_ofNat64_toNat (by omega)
  have hlt : (a - addr).toNat < size := by omega
  have hfan : (LinuxMemFrag.fragAnonRange addr size).os.anonMem a = some (Iris.toAgree ⟨true⟩) := by
    simp only [LinuxMemFrag.fragAnonRange, hsize64, hlt, ↓reduceIte]
  have hmp : (m.perm a).mapped = true := LinuxMem.pointwise_of_allPerm hall_mp hi
  exact (hr_an.2.2.1 a _ hfan).2 hmp

/-- Frame-preserving `zeroNonFrozen` update (`MADV_DONTNEED`) on an owned RW anonymous region
    `RawMunmapRegionCore f addr size size ⊙ fragAnonRange addr size`: yields zero-filled
    `fragPtsTo addr (.own 1) (List.replicate size 0#8)` (with `lazyFree = false`) and preserves
    `fragAnonRange addr size`. -/
theorem linuxMemRel_zeroNonFrozen_rw {f frame : LinuxMemFrag} {addr : BitVec 64} {size : Nat}
    (hr : RawMunmapRegionCore f addr size size)
    (hrel : LinuxMemRel cfg m os (f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame)) :
    m.allPerm (fun p => !p.frozen) addr size = true ∧
    m.allPerm (·.mapped) addr size = true ∧
    m.allAnon addr size = true ∧
    LinuxMemRel cfg (m.zeroNonFrozen addr size) os
      (LinuxMemFrag.fragPtsTo addr (.own 1) (List.replicate size 0#8) ⊙
        LinuxMemFrag.fragAnonRange addr size ⊙ frame) := by
  obtain ⟨hsize64, _, hall_nf, hall_mp, hcnt, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hr (by
      rwa [show f ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  have hall_an : m.allAnon addr size = true :=
    linuxMemRel_allAnon_of_fragAnonRange hsize64 hall_mp (by
      rwa [show LinuxMemFrag.fragAnonRange addr size ⊙ (f ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  obtain ⟨g, hg, _, hrel_g⟩ :=
    isExclDataFragCore_of_rawMunmapRegionCore hr (by
      rwa [show f ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  refine ⟨hall_nf, hall_mp, hall_an, ?_⟩
  let bs : List (BitVec 8) := List.replicate size 0#8
  have hbs64 : bs.length ≤ 2 ^ 64 := by simp [bs, hsize64]
  have hperm_rw_in : ∀ a : BitVec 64, (a - addr).toNat < size → m.perm a = some Perm.rw := by
    intro a hidx
    have hbeq := LinuxMem.pointwise_of_countPerm_eq_len (p := (· == some Perm.rw)) hcnt hidx
    rw [LinuxMem.add_sub_toNat_cancel] at hbeq
    exact eq_of_beq hbeq
  refine linuxMemRel_of_mem_same_perm (f := g ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame))
    (LinuxMem.zeroNonFrozen_perm m addr size)
    (LinuxMem.zeroNonFrozen_isAnon m addr size)
    (LinuxMem.zeroNonFrozen_keepsFrozen m addr size)
    (by
      funext a
      change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).codeMem a •
          ((LinuxMemFrag.fragAnonRange addr size).codeMem a • frame.codeMem a) =
        g.codeMem a • ((LinuxMemFrag.fragAnonRange addr size).codeMem a • frame.codeMem a)
      rw [hg.hcode]; rfl)
    (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).os •
          ((LinuxMemFrag.fragAnonRange addr size).os • frame.os) =
        g.os • ((LinuxMemFrag.fragAnonRange addr size).os • frame.os)
      rw [hg.hos]; rfl)
    (fun a c hc => ?_) hrel_g
  change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a •
    ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c at hc
  change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.dataMem a = some c at hc
  by_cases hidx : (a - addr).toNat < bs.length
  · have hidx_sz : (a - addr).toNat < size := by simpa [bs] using hidx
    obtain ⟨tag, hga⟩ := hg.hdata_in a hidx_sz
    obtain ⟨hfr_none, _⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a) (tag := tag)
      (fc := frame.dataMem a) fun c0 hc0 => hrel_g.1 a c0 (by
        change g.dataMem a • ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c0
        change g.dataMem a • frame.dataMem a = some c0
        rw [hga]; exact hc0)
    have hfp : (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree ⟨0#8⟩)) := by
      simp only [LinuxMemFrag.fragPtsTo, hbs64, hidx, ↓reduceIte, ↓reduceDIte, bs, List.getElem_replicate]
    rw [hfp, hfr_none] at hc
    injection hc with hc_eq; subst hc_eq
    have hperm_a := hperm_rw_in a hidx_sz
    have hmp : (m.perm a).mapped = true := by rw [hperm_a]; rfl
    have hnf : (m.perm a).frozen = false := by rw [hperm_a]; rfl
    have hm'_cell := LinuxMem.zeroNonFrozen_cells_in m addr size hidx_sz hmp hnf
    rw [hperm_a] at hm'_cell
    refine ⟨Iris.DFrac.valid_own_one, 0#8, rfl, ?_, ?_, ?_⟩
    · simp [Mem.isLazyFree, hm'_cell]
    · simp [Mem.read8, hm'_cell]
    · simp [Mem.perm, hm'_cell]
  · have hidx_sz : ¬ (a - addr).toNat < size := by simpa [bs] using hidx
    have hfp : (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
    rw [hfp] at hc
    have hdc : DataCellRel m a c := hrel_g.1 a c (by
      change g.dataMem a • ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c
      change g.dataMem a • frame.dataMem a = some c
      rw [hg.hdata_out a hidx_sz]; exact hc)
    exact LinuxMem.dataCellRel_congr_cells (LinuxMem.zeroNonFrozen_cells_out m addr size hidx_sz) hdc

/-- Frame-preserving `madvFreeNonFrozen` update (`MADV_FREE`) on an owned RW anonymous region
    `RawMunmapRegionCore f addr size size ⊙ fragAnonRange addr size`: marks `[addr, addr + size)`
    as `fragLazyFree addr size` and preserves `fragAnonRange addr size`. -/
theorem linuxMemRel_madvFreeNonFrozen_rw {f frame : LinuxMemFrag} {addr : BitVec 64} {size : Nat}
    (hr : RawMunmapRegionCore f addr size size)
    (hrel : LinuxMemRel cfg m os (f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame)) :
    m.allPerm (fun p => !p.frozen) addr size = true ∧
    m.allPerm (·.mapped) addr size = true ∧
    m.allAnon addr size = true ∧
    LinuxMemRel cfg (m.madvFreeNonFrozen addr size) os
      (LinuxMemFrag.fragLazyFree addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame) := by
  obtain ⟨hsize64, _, hall_nf, hall_mp, hcnt, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hr (by
      rwa [show f ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  have hall_an : m.allAnon addr size = true :=
    linuxMemRel_allAnon_of_fragAnonRange hsize64 hall_mp (by
      rwa [show LinuxMemFrag.fragAnonRange addr size ⊙ (f ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  obtain ⟨g, hg, _, hrel_g⟩ :=
    isExclDataFragCore_of_rawMunmapRegionCore hr (by
      rwa [show f ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  refine ⟨hall_nf, hall_mp, hall_an, ?_⟩
  have hperm_rw_in : ∀ a : BitVec 64, (a - addr).toNat < size → m.perm a = some Perm.rw := by
    intro a hidx
    have hbeq := LinuxMem.pointwise_of_countPerm_eq_len (p := (· == some Perm.rw)) hcnt hidx
    rw [LinuxMem.add_sub_toNat_cancel] at hbeq
    exact eq_of_beq hbeq
  refine linuxMemRel_of_mem_same_perm (f := g ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame))
    (LinuxMem.madvFreeNonFrozen_perm m addr size)
    (LinuxMem.madvFreeNonFrozen_isAnon m addr size)
    (LinuxMem.madvFreeNonFrozen_keepsFrozen m addr size)
    (by
      funext a
      change (LinuxMemFrag.fragLazyFree addr size).codeMem a •
          ((LinuxMemFrag.fragAnonRange addr size).codeMem a • frame.codeMem a) =
        g.codeMem a • ((LinuxMemFrag.fragAnonRange addr size).codeMem a • frame.codeMem a)
      rw [hg.hcode]; rfl)
    (by
      change (LinuxMemFrag.fragLazyFree addr size).os •
          ((LinuxMemFrag.fragAnonRange addr size).os • frame.os) =
        g.os • ((LinuxMemFrag.fragAnonRange addr size).os • frame.os)
      rw [hg.hos]; rfl)
    (fun a c hc => ?_) hrel_g
  change (LinuxMemFrag.fragLazyFree addr size).dataMem a •
    ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c at hc
  change (LinuxMemFrag.fragLazyFree addr size).dataMem a • frame.dataMem a = some c at hc
  by_cases hidx : (a - addr).toNat < size
  · obtain ⟨tag, hga⟩ := hg.hdata_in a hidx
    obtain ⟨hfr_none, _⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a) (tag := tag)
      (fc := frame.dataMem a) fun c0 hc0 => hrel_g.1 a c0 (by
        change g.dataMem a • ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c0
        change g.dataMem a • frame.dataMem a = some c0
        rw [hga]; exact hc0)
    have hfl : (LinuxMemFrag.fragLazyFree addr size).dataMem a = some (.inl (.excl ⟨.lazyFree⟩)) := by
      simp only [LinuxMemFrag.fragLazyFree, hsize64, hidx, ↓reduceIte]
    rw [hfl, hfr_none] at hc
    injection hc with hc_eq; subst hc_eq
    show (m.madvFreeNonFrozen addr size).perm a = some Perm.rw
    rw [LinuxMem.madvFreeNonFrozen_perm]
    exact hperm_rw_in a hidx
  · have hfl : (LinuxMemFrag.fragLazyFree addr size).dataMem a = none := by
      simp only [LinuxMemFrag.fragLazyFree, hsize64, hidx, ↓reduceIte]
    rw [hfl] at hc
    have hdc : DataCellRel m a c := hrel_g.1 a c (by
      change g.dataMem a • ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c
      change g.dataMem a • frame.dataMem a = some c
      rw [hg.hdata_out a hidx]; exact hc)
    exact LinuxMem.dataCellRel_congr_cells (LinuxMem.madvFreeNonFrozen_cells_out m addr size hidx) hdc

end LinuxMemRelMadvise

/-! ## 3. ISA-Agnostic `LinuxSyscallStep` Theorems for `AsmCore.execMadvise` -/

private theorem signExtend_truncate32_of_isMadviseNoopHint {x : BitVec 64}
    (h : isMadviseNoopHint x = true) :
    (x.truncate 32).signExtend 64 = x := by
  unfold isMadviseNoopHint at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

private theorem madvise_guards_of_le_vaLimit (env : LinuxSyscallEnv) {x0 x1 : BitVec 64}
    (hpg : x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < x1.toNat)
    (hlim : x0.toNat + pageAlignUp x1.toNat ≤ env.cfg.vaLimit) :
    env.abi.untagAddr x0 = x0 ∧
    (x0.toNat % PAGE_SIZE != 0 || !decide (x1.toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (x0.toNat + pageAlignUp x1.toNat < 2 ^ 64)) = false ∧
    (x1.toNat == 0) = false ∧
    (!decide (x0.toNat + pageAlignUp x1.toNat ≤ env.abi.userVaLimit.toNat)) = false := by
  have hlim48 := env.cfg.vaLimit_le
  have hle_pg : x1.toNat ≤ pageAlignUp x1.toNat := le_pageAlignUp x1.toNat
  have hps : PAGE_SIZE = 4096 := rfl
  have hlen_bound : x1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by omega
  have hsum_lt64 : x0.toNat + pageAlignUp x1.toNat < 2 ^ 64 := by omega
  have hsum_lim : x0.toNat + pageAlignUp x1.toNat ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; exact hlim
  refine ⟨env.untag_of_le x0 (by omega), ?_, ?_, ?_⟩
  · rw [decide_eq_true hlen_bound, decide_eq_true hsum_lt64]; simp [hpg]
  · exact beq_eq_false_iff_ne.mpr (by omega)
  · rw [decide_eq_true hsum_lim]; rfl

/-- `madvise` with any `advice` whose sign-extended 32-bit value fails Linux `7.3`'s upfront
    `madvise_behavior_valid` check: returns `-EINVAL` immediately before alignment, length, or
    VMA checks, preserving memory and `physMemAvail`. -/
theorem linuxStep_madvise_invalid_advice (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hinv : isMadviseBehaviorValid ((args.a2.truncate 32).signExtend 64) = false) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args {} onExit onOom
      (fun ret fPost => ret = -EINVAL ∧ fPost = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold AsmCore.execMadvise
  dsimp only
  change (if !isMadviseBehaviorValid ((args.a2.truncate 32).signExtend 64) then
    SyscallResult.retVal m os (-EINVAL) else _) = SyscallResult.retVal m os (-EINVAL)
  rw [hinv]; rfl

/-- `madvise` with `len = 0` (`args.a1 = 0#64`) and any modeled `advice`: returns `0` without
    modifying memory or `physMemAvail`. -/
theorem linuxStep_madvise_zero (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED ∨ args.a2 = MADV_FREE ∨ args.a2 = MADV_WIPEONFORK ∨
      isMadviseNoopHint args.a2 = true)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  have hse : (args.a2.truncate 32).signExtend 64 = args.a2 := by
    rcases hadv with hdn | hfr | hwf | hnoop
    · rw [hdn]; decide
    · rw [hfr]; decide
    · rw [hwf]; decide
    · exact signExtend_truncate32_of_isMadviseNoopHint hnoop
  have hvalid :
      (BitVec.ult args.a2 5#64 ||
       (!BitVec.ult args.a2 8#64 && BitVec.ult args.a2 26#64) ||
       (!BitVec.ult args.a2 100#64 && BitVec.ult args.a2 104#64)) = true := by
    change isMadviseBehaviorValid args.a2 = true
    rcases hadv with hdn | hfr | hwf | hnoop
    · rw [hdn]; rfl
    · rw [hfr]; rfl
    · rw [hwf]; rfl
    · exact isMadviseBehaviorValid_of_isMadviseNoopHint hnoop
  have hadv_ok :
      (args.a2 != MADV_DONTNEED && args.a2 != MADV_FREE && args.a2 != MADV_WIPEONFORK &&
       !(args.a2 == MADV_NORMAL || args.a2 == MADV_RANDOM || args.a2 == MADV_SEQUENTIAL ||
         args.a2 == MADV_WILLNEED || args.a2 == MADV_HUGEPAGE || args.a2 == MADV_NOHUGEPAGE ||
         args.a2 == MADV_DONTDUMP || args.a2 == MADV_DODUMP || args.a2 == MADV_KEEPONFORK)) = false := by
    rcases hadv with hdn | hfr | hwf | hnoop
    · rw [hdn]; decide
    · rw [hfr]; decide
    · rw [hwf]; decide
    · unfold isMadviseNoopHint at hnoop; rw [hnoop]; simp
  have hlim48 := env.cfg.vaLimit_le
  have heinval_f :
      (args.a0.toNat % PAGE_SIZE != 0 || !decide ((0#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide (args.a0.toNat + pageAlignUp (0#64).toNat < 2 ^ 64)) = false := by
    have hp0 : pageAlignUp (0#64).toNat = 0 := by decide
    have hlen_bound : (0#64).toNat ≤ 2 ^ 64 - PAGE_SIZE := by decide
    have hlt64 : args.a0.toNat + pageAlignUp (0#64).toNat < 2 ^ 64 := by omega
    rw [decide_eq_true hlen_bound, decide_eq_true hlt64]
    simp [hpg]
  have hlen_eq : ((0#64).toNat == 0) = true := by decide
  unfold AsmCore.execMadvise
  dsimp only
  rw [hlen0, hse]
  simp only [hvalid, hadv_ok, heinval_f, hlen_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- `madvise` with any behavioral, transparent-hugepage (`MADV_HUGEPAGE`, `MADV_NOHUGEPAGE`),
    coredump (`MADV_DONTDUMP`, `MADV_DODUMP`), or `MADV_KEEPONFORK` no-op hint on an owned
    `RawMunmapRegionCore f args.a0 size refund`: returns `0` and preserves `f` and `physMemAvail`. -/
theorem linuxStep_madvise_noop (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : isMadviseNoopHint args.a2 = true)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args f onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = f) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ {}) := by simpa only [LinuxMemFrag.op_empty] using hrel
  obtain ⟨_, _, hall_nf, hall_mp, _, _, _, _, _, _⟩ := linuxMemRel_unmapNonFrozen_region hreg hrel0
  obtain ⟨hne_dn, hne_fr, hne_wf⟩ := isMadviseNoopHint_ne_dontneed_free_wipe hadv
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse := signExtend_truncate32_of_isMadviseNoopHint hadv
  have hvalid :
      (BitVec.ult args.a2 5#64 ||
       (!BitVec.ult args.a2 8#64 && BitVec.ult args.a2 26#64) ||
       (!BitVec.ult args.a2 100#64 && BitVec.ult args.a2 104#64)) = true :=
    isMadviseBehaviorValid_of_isMadviseNoopHint hadv
  have hadv_noop :
      (args.a2 == MADV_NORMAL || args.a2 == MADV_RANDOM || args.a2 == MADV_SEQUENTIAL ||
       args.a2 == MADV_WILLNEED || args.a2 == MADV_HUGEPAGE || args.a2 == MADV_NOHUGEPAGE ||
       args.a2 == MADV_DONTDUMP || args.a2 == MADV_DODUMP || args.a2 == MADV_KEEPONFORK) = true := hadv
  have hres : AsmCore.execMadvise env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hunt, hse]
    simp only [hvalid, hadv_noop, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp,
      hne_dn, hne_fr, hne_wf,
      Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, f, fun _ h => h, rfl, rfl⟩

/-- `madvise` with `MADV_WIPEONFORK` (`18`) on an owned anonymous mapped region
    `RawMunmapRegionCore f args.a0 size refund ⊙ fragAnonRange args.a0 size`: returns `0` and
    preserves `f ⊙ fragAnonRange args.a0 size` and `physMemAvail`. -/
theorem linuxStep_madvise_wipeonfork (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_WIPEONFORK)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hsize64, _, hall_nf, hall_mp, _, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hreg hrel
  have hall_an : m.allAnon args.a0 size = true :=
    linuxMemRel_allAnon_of_fragAnonRange hsize64 hall_mp (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ f =
        f ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse : (MADV_WIPEONFORK.truncate 32).signExtend 64 = MADV_WIPEONFORK := by decide
  have hvalid :
      (BitVec.ult MADV_WIPEONFORK 5#64 ||
       (!BitVec.ult MADV_WIPEONFORK 8#64 && BitVec.ult MADV_WIPEONFORK 26#64) ||
       (!BitVec.ult MADV_WIPEONFORK 100#64 && BitVec.ult MADV_WIPEONFORK 104#64)) = true := by decide
  have hadv_ok :
      (MADV_WIPEONFORK != MADV_DONTNEED && MADV_WIPEONFORK != MADV_FREE &&
       MADV_WIPEONFORK != MADV_WIPEONFORK &&
       !(MADV_WIPEONFORK == MADV_NORMAL || MADV_WIPEONFORK == MADV_RANDOM ||
         MADV_WIPEONFORK == MADV_SEQUENTIAL || MADV_WIPEONFORK == MADV_WILLNEED ||
         MADV_WIPEONFORK == MADV_HUGEPAGE || MADV_WIPEONFORK == MADV_NOHUGEPAGE ||
         MADV_WIPEONFORK == MADV_DONTDUMP || MADV_WIPEONFORK == MADV_DODUMP ||
         MADV_WIPEONFORK == MADV_KEEPONFORK)) = false := by decide
  have hne_dn : (MADV_WIPEONFORK == MADV_DONTNEED) = false := by decide
  have hne_fr : (MADV_WIPEONFORK == MADV_FREE) = false := by decide
  have hwf_eq : (MADV_WIPEONFORK == MADV_WIPEONFORK) = true := by decide
  have hres : AsmCore.execMadvise env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hadv, hunt, hse]
    dsimp only [size] at hall_an
    simp only [hvalid, hadv_ok, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp, hall_an,
      hne_dn, hne_fr, hwf_eq,
      Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    f ⊙ LinuxMemFrag.fragAnonRange args.a0 size, fun _ h => h, rfl, rfl⟩

/-- `madvise` with `MADV_DONTNEED` (`4`) on an owned RW anonymous region
    `RawMunmapRegionCore f args.a0 size size ⊙ fragAnonRange args.a0 size`: synchronously
    zero-fills `[args.a0, args.a0 + size)` to
    `fragPtsTo args.a0 (.own 1) (List.replicate size 0#8)` (clearing any prior `lazyFree` state),
    preserves `fragAnonRange args.a0 size` and `physMemAvail`, and returns `0`. -/
theorem linuxStep_madvise_dontneed (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ {}) := by
    simpa only [LinuxMemFrag.op_empty] using hrel
  obtain ⟨hall_nf, hall_mp, hall_an, _⟩ := linuxMemRel_zeroNonFrozen_rw hreg hrel0
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse : (MADV_DONTNEED.truncate 32).signExtend 64 = MADV_DONTNEED := by decide
  have hvalid :
      (BitVec.ult MADV_DONTNEED 5#64 ||
       (!BitVec.ult MADV_DONTNEED 8#64 && BitVec.ult MADV_DONTNEED 26#64) ||
       (!BitVec.ult MADV_DONTNEED 100#64 && BitVec.ult MADV_DONTNEED 104#64)) = true := by decide
  have hadv_ok :
      (MADV_DONTNEED != MADV_DONTNEED && MADV_DONTNEED != MADV_FREE &&
       MADV_DONTNEED != MADV_WIPEONFORK &&
       !(MADV_DONTNEED == MADV_NORMAL || MADV_DONTNEED == MADV_RANDOM ||
         MADV_DONTNEED == MADV_SEQUENTIAL || MADV_DONTNEED == MADV_WILLNEED ||
         MADV_DONTNEED == MADV_HUGEPAGE || MADV_DONTNEED == MADV_NOHUGEPAGE ||
         MADV_DONTNEED == MADV_DONTDUMP || MADV_DONTNEED == MADV_DODUMP ||
         MADV_DONTNEED == MADV_KEEPONFORK)) = false := by decide
  have hdn_eq : (MADV_DONTNEED == MADV_DONTNEED) = true := by decide
  have hne_wf : (MADV_DONTNEED == MADV_WIPEONFORK) = false := by decide
  have hres : AsmCore.execMadvise env.abi args m os =
      SyscallResult.retVal (m.zeroNonFrozen args.a0 size) os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hadv, hunt, hse]
    dsimp only [size] at hall_nf hall_mp hall_an ⊢
    simp only [hvalid, hadv_ok, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp, hall_an,
      hdn_eq, hne_wf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  refine ⟨LinuxMem.zeroNonFrozen_keepsFrozen m args.a0 size, rfl, rfl, rfl,
    LinuxMem.zeroNonFrozen_userVaMapped hva args.a0 size, hsig,
    LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
      LinuxMemFrag.fragAnonRange args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame) := by
    rwa [show f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame =
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame by ac_rfl]
  have hupd := (linuxMemRel_zeroNonFrozen_rw hreg hfr').2.2.2
  rwa [show (LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
        LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame =
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
        LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame by ac_rfl]

/-- `madvise` with `MADV_FREE` (`8`) on an owned RW anonymous region
    `RawMunmapRegionCore f args.a0 size size ⊙ fragAnonRange args.a0 size`: marks
    `[args.a0, args.a0 + size)` as `fragLazyFree args.a0 size`, preserves
    `fragAnonRange args.a0 size` and `physMemAvail`, and returns `0`. -/
theorem linuxStep_madvise_free (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_FREE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragLazyFree args.a0 size ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ {}) := by
    simpa only [LinuxMemFrag.op_empty] using hrel
  obtain ⟨hall_nf, hall_mp, hall_an, _⟩ := linuxMemRel_madvFreeNonFrozen_rw hreg hrel0
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse : (MADV_FREE.truncate 32).signExtend 64 = MADV_FREE := by decide
  have hvalid :
      (BitVec.ult MADV_FREE 5#64 ||
       (!BitVec.ult MADV_FREE 8#64 && BitVec.ult MADV_FREE 26#64) ||
       (!BitVec.ult MADV_FREE 100#64 && BitVec.ult MADV_FREE 104#64)) = true := by decide
  have hadv_ok :
      (MADV_FREE != MADV_DONTNEED && MADV_FREE != MADV_FREE &&
       MADV_FREE != MADV_WIPEONFORK &&
       !(MADV_FREE == MADV_NORMAL || MADV_FREE == MADV_RANDOM ||
         MADV_FREE == MADV_SEQUENTIAL || MADV_FREE == MADV_WILLNEED ||
         MADV_FREE == MADV_HUGEPAGE || MADV_FREE == MADV_NOHUGEPAGE ||
         MADV_FREE == MADV_DONTDUMP || MADV_FREE == MADV_DODUMP ||
         MADV_FREE == MADV_KEEPONFORK)) = false := by decide
  have hne_dn : (MADV_FREE == MADV_DONTNEED) = false := by decide
  have hfr_eq : (MADV_FREE == MADV_FREE) = true := by decide
  have hne_wf : (MADV_FREE == MADV_WIPEONFORK) = false := by decide
  have hres : AsmCore.execMadvise env.abi args m os =
      SyscallResult.retVal (m.madvFreeNonFrozen args.a0 size) os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hadv, hunt, hse]
    dsimp only [size] at hall_nf hall_mp hall_an ⊢
    simp only [hvalid, hadv_ok, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp, hall_an,
      hne_dn, hfr_eq, hne_wf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  refine ⟨LinuxMem.madvFreeNonFrozen_keepsFrozen m args.a0 size, rfl, rfl, rfl,
    LinuxMem.madvFreeNonFrozen_userVaMapped hva args.a0 size, hsig,
    LinuxMemFrag.fragLazyFree args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame) := by
    rwa [show f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame =
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame by ac_rfl]
  have hupd := (linuxMemRel_madvFreeNonFrozen_rw hreg hfr').2.2.2
  rwa [show (LinuxMemFrag.fragLazyFree args.a0 size ⊙
        LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame =
      LinuxMemFrag.fragLazyFree args.a0 size ⊙
        LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame by ac_rfl]

end AtomSep
