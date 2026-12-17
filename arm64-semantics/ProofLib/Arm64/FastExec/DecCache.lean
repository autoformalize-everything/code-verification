/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Linux.Effects
public import ProofLib.Core.FastExec.Data

/-!
# Frozen Instruction Decode Cache & Constant-Time Effect Classifiers (`ProofLib.Arm64.FastExec.DecCache`)

- **Layer / Role**: AArch64 fast-execution foundation (`ProofLibFastExecArm64`, `Role::Proof`,
  importing only `Arm64.Trusted.Linux.Effects` and `ProofLib.Core.FastExec.Data` — zero `Iris` or
  separation-logic dependencies).
- **Purpose & Key Exports**:
  1. **2-level octal frozen instruction decode cache (`DecCache`)**:
     `Oct1 (Oct1 (List (Nat × Arm64.Instr)))` keyed by word address `pc.toNat >>> 2` with exact
     word-address keys inside each bucket list (zero hash collisions across 64-bit virtual
     addresses), strict WHNF spine forcing (`DecCache.force`, `DecCache.set`), soundness invariant
     `DecCache.Inv`, and preservation theorems (`DecCache.inv_empty`, `DecCache.inv_get?`,
     `DecCache.fetchMem_of_get?`, `DecCache.inv_set`, `DecCache.inv_of_keepsFrozen`,
     `DecCache.keepsFrozen_wrapSvcState`).
  2. **Zero-allocation constant-time `.varTime`-freedom checkers & concrete `ctTrace?` helpers**:
     decidable classifiers (`instIsSvc0`, `instIsVarTime`, `instIsNoVarTime`, `instIsDitSafe`),
     soundness theorems (`instEffects_noVarTime`, `stepEffects_noVarTime`,
     `ctTrace?_stepEffects_of_instIsNoVarTime`, `ctTrace?_stepEffects_of_exec`,
     `ctTrace?_stepEffects_of_instIsDitSafe`), and kernel-reducible concrete `ctTrace?`
     observation helpers (`fastCtTrace?`, `instCtEffects?`, `stepCtEffects?`, `stepCtEffectsOpt?`,
     `appendCtTrace?`, `recordStepCt?`) proved equal to `AsmCore.ctTrace? (Arm64.stepEffects ...)`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. 2-Level Octal Frozen Instruction Decode Cache (`DecCache`) -/

/-- 2-level sparse octal instruction decode cache (64 buckets indexed by bits `[5:0]` of the
    4-byte word address `pc.toNat >>> 2`, with exact word-address keys in each bucket list so
    there are zero hash collisions across the full 64-bit address space). -/
abbrev DecCache := Oct1 (Oct1 (List (Nat × Arm64.Instr)))

/-- Empty instruction decode cache. -/
@[expose] def DecCache.empty : DecCache := .none

/-- `O(1)` conservative empty check (`true` implies every `get?` returns `none`). -/
@[expose, inline] def DecCache.isEmpty : DecCache → Bool
  | .none => true
  | .branch _ _ _ _ _ _ _ _ => false

/-- Force the root node of `dc` to WHNF before invoking continuation `k`. -/
@[expose, inline] def DecCache.force {β : Type} (dc : DecCache) (k : DecCache → β) : β :=
  forceOct1 dc k

/-- Select the bucket association list for word address `w = pc.toNat >>> 2`. -/
@[expose, inline] def DecCache.bucket (dc : DecCache) (w : Nat) : List (Nat × Arm64.Instr) :=
  let t1 := Oct1.get .none dc ((w >>> 3) &&& 7)
  Oct1.get [] t1 (w &&& 7)

/-- Strictly update the bucket list for word address `w = pc.toNat >>> 2`, forcing the updated
    bucket spine and octal tree nodes to WHNF. -/
@[expose, inline] def DecCache.modifyBucket (dc : DecCache) (w : Nat)
    (f : List (Nat × Arm64.Instr) → List (Nat × Arm64.Instr)) : DecCache :=
  Oct1.modifyStrict .none dc ((w >>> 3) &&& 7) (fun t1 =>
    Oct1.modifyStrict [] t1 (w &&& 7) f forceListSpine) forceOct1

/-- Look up a cached decoded instruction at `pc` (`O(1)` fast path when `dc` is empty; returns
    `none` for unaligned addresses where `pc &&& 3#64 ≠ 0#64`). -/
@[expose] def DecCache.get? : DecCache → BitVec 64 → Option Arm64.Instr
  | .none, _ => none
  | dc@(.branch _ _ _ _ _ _ _ _), pc =>
    forceNat pc.toNat fun pcn =>
      cond ((pcn &&& 3) == 0)
        (forceNat (pcn >>> 2) fun w => assocGet? (dc.bucket w) w)
        none

/-- Insert `(pc, inst)` into `dc` when `pc` is 4-byte aligned, forcing modified spine nodes to
    WHNF (no-op if `pc` is unaligned). -/
@[expose] def DecCache.set (dc : DecCache) (pc : BitVec 64) (inst : Arm64.Instr) : DecCache :=
  forceNat pc.toNat fun pcn =>
    cond ((pcn &&& 3) == 0)
      (forceNat (pcn >>> 2) fun w =>
        dc.modifyBucket w fun bkt => assocSet bkt w inst)
      dc

private theorem dec_and7_lt_8 (n : Nat) : n &&& 7 < 8 := by
  have h : n &&& 7 = n % 8 := Nat.and_two_pow_sub_one_eq_mod n 3
  omega

private theorem dec_and3_eq_mod4 (n : Nat) : n &&& 3 = n % 4 :=
  Nat.and_two_pow_sub_one_eq_mod n 2

private theorem dec_bv64_and3_eq_zero_iff (pc : BitVec 64) :
    pc &&& 3#64 = 0#64 ↔ pc.toNat % 4 = 0 := by
  constructor
  · intro h
    have ht : (pc &&& 3#64).toNat = (0#64 : BitVec 64).toNat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ht
    rwa [dec_and3_eq_mod4] at ht
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [dec_and3_eq_mod4]
    exact h

private theorem dec_and3_beq_zero_iff (pc : BitVec 64) :
    ((pc.toNat &&& 3) == 0) = true ↔ pc &&& 3#64 = 0#64 := by
  rw [beq_iff_eq, dec_and3_eq_mod4, dec_bv64_and3_eq_zero_iff]

private theorem dec_assocGet?_set {α : Type} (xs : List (Nat × α)) (k q : Nat) (v : α) :
    assocGet? (assocSet xs k v) q = if q = k then some v else assocGet? xs q := by
  induction xs with
  | nil =>
    simp only [assocSet, assocGet?]
    by_cases h : q = k <;> simp [h]
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    simp only [assocSet]
    by_cases hk : k = k0
    · simp only [hk, beq_self_eq_true, Bool.cond_true, assocGet?]
      by_cases hq : q = k0 <;> simp [hq]
    · have hkb : (k == k0) = false := beq_false_of_ne hk
      simp only [hkb, Bool.cond_false, assocGet?]
      by_cases hq0 : q = k0
      · have hqk : k0 ≠ k := fun h => hk h.symm
        subst hq0; simp [hqk]
      · have hqb : (q == k0) = false := beq_false_of_ne hq0
        simp only [hqb, Bool.cond_false]; exact ih

private def DecCache.getAux (dc : DecCache) (pc : BitVec 64) : Option Arm64.Instr :=
  cond ((pc.toNat &&& 3) == 0)
    (assocGet? (dc.bucket (pc.toNat >>> 2)) (pc.toNat >>> 2))
    none

private theorem DecCache.get?_eq_getAux (dc : DecCache) (pc : BitVec 64) :
    dc.get? pc = dc.getAux pc := by
  cases dc with
  | none =>
    unfold DecCache.get? DecCache.getAux DecCache.bucket
    cases ((pc.toNat &&& 3) == 0) <;> rfl
  | branch _ _ _ _ _ _ _ _ => rfl

private theorem DecCache.getWord?_modifyBucket (dc : DecCache) (w w' : Nat)
    (f : List (Nat × Arm64.Instr) → List (Nat × Arm64.Instr))
    (hf : ∀ bkt q, q ≠ w → assocGet? (f bkt) q = assocGet? bkt q) :
    assocGet? ((dc.modifyBucket w f).bucket w') w' =
      if w' = w then assocGet? (f (dc.bucket w)) w else assocGet? (dc.bucket w') w' := by
  unfold DecCache.bucket DecCache.modifyBucket; dsimp only
  rw [Oct1.get_modifyStrict Oct1.none dc (dec_and7_lt_8 _) (dec_and7_lt_8 _) _ forceOct1 forceOct1_eq]
  by_cases h0 : ((w' >>> 3) &&& 7) = ((w >>> 3) &&& 7)
  · simp only [h0, ↓reduceIte]
    rw [Oct1.get_modifyStrict [] _ (dec_and7_lt_8 _) (dec_and7_lt_8 _) _ forceListSpine forceListSpine_eq]
    by_cases h1 : (w' &&& 7) = (w &&& 7)
    · simp only [h1, ↓reduceIte]
      by_cases hw : w' = w
      · subst hw; simp
      · simp [hw, hf _ _ hw]
    · have hne : w' ≠ w := fun h => h1 (by rw [h])
      simp [h1, hne]
  · have hne : w' ≠ w := fun h => h0 (by rw [h])
    simp [h0, hne]

@[simp] theorem DecCache.isEmpty_empty : DecCache.empty.isEmpty = true := rfl

@[simp] theorem DecCache.force_eq {β : Type} (dc : DecCache) (k : DecCache → β) :
    dc.force k = k dc :=
  forceOct1_eq dc k

@[simp] theorem DecCache.get?_empty (pc : BitVec 64) :
    DecCache.empty.get? pc = none := rfl

theorem DecCache.get?_of_isEmpty {dc : DecCache} (h : dc.isEmpty = true) (pc : BitVec 64) :
    dc.get? pc = none := by
  cases dc with
  | none => rfl
  | branch _ _ _ _ _ _ _ _ => cases h

theorem DecCache.aligned_of_get?_eq_some {dc : DecCache} {pc : BitVec 64} {inst : Arm64.Instr}
    (h : dc.get? pc = some inst) : pc &&& 3#64 = 0#64 := by
  rw [DecCache.get?_eq_getAux] at h
  unfold DecCache.getAux at h
  cases hcond : ((pc.toNat &&& 3) == 0) with
  | false => rw [hcond] at h; cases h
  | true => exact (dec_and3_beq_zero_iff pc).mp hcond

theorem DecCache.get?_of_unaligned (dc : DecCache) {pc : BitVec 64} (h : pc &&& 3#64 ≠ 0#64) :
    dc.get? pc = none := by
  rw [DecCache.get?_eq_getAux]
  unfold DecCache.getAux
  have hf : ((pc.toNat &&& 3) == 0) = false :=
    Bool.eq_false_iff.mpr fun ht => h ((dec_and3_beq_zero_iff pc).mp ht)
  simp [hf]

theorem DecCache.get?_set (dc : DecCache) (pc pc' : BitVec 64) (inst : Arm64.Instr) :
    (dc.set pc inst).get? pc' =
      if pc &&& 3#64 = 0#64 ∧ pc' = pc then some inst else dc.get? pc' := by
  rw [DecCache.get?_eq_getAux, DecCache.get?_eq_getAux]
  unfold DecCache.set DecCache.getAux; dsimp only [forceNat_eq]
  by_cases ha : pc &&& 3#64 = 0#64
  · have hab : ((pc.toNat &&& 3) == 0) = true := (dec_and3_beq_zero_iff pc).mpr ha
    simp only [hab, Bool.cond_true, ha, true_and]
    by_cases ha' : pc' &&& 3#64 = 0#64
    · have hab' : ((pc'.toNat &&& 3) == 0) = true := (dec_and3_beq_zero_iff pc').mpr ha'
      simp only [hab', Bool.cond_true]
      rw [DecCache.getWord?_modifyBucket dc (pc.toNat >>> 2) (pc'.toNat >>> 2) _
        (fun bkt q hq => by simp [dec_assocGet?_set, hq])]
      by_cases hw : (pc'.toNat >>> 2) = (pc.toNat >>> 2)
      · have heq : pc' = pc := by
          have hm : pc.toNat % 4 = 0 := (dec_bv64_and3_eq_zero_iff pc).mp ha
          have hm' : pc'.toNat % 4 = 0 := (dec_bv64_and3_eq_zero_iff pc').mp ha'
          simp only [Nat.shiftRight_eq_div_pow] at hw
          apply BitVec.eq_of_toNat_eq
          omega
        simp [heq, dec_assocGet?_set]
      · have hne : pc' ≠ pc := fun he => hw (by rw [he])
        simp [hw, hne]
    · have hab' : ((pc'.toNat &&& 3) == 0) = false :=
        Bool.eq_false_iff.mpr fun ht => ha' ((dec_and3_beq_zero_iff pc').mp ht)
      have hne : pc' ≠ pc := fun he => ha' (he ▸ ha)
      simp [hab', hne]
  · have hab : ((pc.toNat &&& 3) == 0) = false :=
      Bool.eq_false_iff.mpr fun ht => ha ((dec_and3_beq_zero_iff pc).mp ht)
    simp [hab, ha]

theorem DecCache.get?_set_aligned (dc : DecCache) {pc : BitVec 64} (halign : pc &&& 3#64 = 0#64)
    (pc' : BitVec 64) (inst : Arm64.Instr) :
    (dc.set pc inst).get? pc' = if pc' = pc then some inst else dc.get? pc' := by
  simp [DecCache.get?_set, halign]

theorem DecCache.get?_set_eq (dc : DecCache) {pc : BitVec 64} (halign : pc &&& 3#64 = 0#64)
    (inst : Arm64.Instr) : (dc.set pc inst).get? pc = some inst := by
  simp [DecCache.get?_set, halign]

theorem DecCache.get?_set_ne (dc : DecCache) {pc pc' : BitVec 64} (hne : pc' ≠ pc)
    (inst : Arm64.Instr) : (dc.set pc inst).get? pc' = dc.get? pc' := by
  simp [DecCache.get?_set, hne]

/-! ### `DecCache` Soundness Invariant & `KeepsFrozen` Preservation -/

/-- Soundness invariant for `DecCache`: every cached `(pc, inst)` entry is 4-byte aligned,
    executable (`m.canExec pc 4 = true`), frozen across all 4 bytes (`m.Frozen`, i.e. mapped and
    non-writable), and decodes via `Arm64.decode (m.read32 pc) = some inst`. -/
@[expose] def DecCache.Inv (dc : DecCache) (m : AsmCore.Memory) : Prop :=
  ∀ (pc : BitVec 64) (inst : Arm64.Instr),
    dc.get? pc = some inst →
    pc &&& 3#64 = 0#64 ∧
    m.canExec pc 4 = true ∧
    (∀ j < 4, m.Frozen (pc + BitVec.ofNat 64 j)) ∧
    Arm64.decode (m.read32 pc) = some inst

theorem DecCache.allPerm_four_iff {m : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {pc : BitVec 64} :
    m.allPerm p pc 4 = true ↔ ∀ j < 4, p (m.perm (pc + BitVec.ofNat 64 j)) = true := by
  simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, Bool.and_true]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ j hj
    match j, hj with
    | 0, _ => simpa using h0
    | 1, _ => simpa using h1
    | 2, _ => simpa [BitVec.add_assoc] using h2
    | 3, _ => simpa [BitVec.add_assoc] using h3
  · intro h
    refine ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega), ?_, ?_⟩
    · have h2 := h 2 (by omega)
      rwa [show pc + 1#64 + 1#64 = pc + BitVec.ofNat 64 2 from by rw [BitVec.add_assoc]; rfl]
    · have h3 := h 3 (by omega)
      rwa [show pc + 1#64 + 1#64 + 1#64 = pc + BitVec.ofNat 64 3 from by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]

theorem DecCache.inv_empty (m : AsmCore.Memory) : DecCache.Inv DecCache.empty m := by
  intro pc inst h
  cases h

theorem DecCache.inv_get? {dc : DecCache} {m : AsmCore.Memory} (hinv : dc.Inv m)
    {pc : BitVec 64} {inst : Arm64.Instr} (hget : dc.get? pc = some inst) :
    pc &&& 3#64 = 0#64 ∧
    m.canExec pc 4 = true ∧
    (∀ j < 4, m.Frozen (pc + BitVec.ofNat 64 j)) ∧
    Arm64.decode (m.read32 pc) = some inst :=
  hinv pc inst hget

theorem DecCache.inv_get?_not_write {dc : DecCache} {m : AsmCore.Memory} (hinv : dc.Inv m)
    {pc : BitVec 64} {inst : Arm64.Instr} (hget : dc.get? pc = some inst) :
    ∀ j < 4, (m.perm (pc + BitVec.ofNat 64 j)).w = false := by
  have hfr := (hinv pc inst hget).2.2.1
  intro j hj
  have hfj := hfr j hj
  unfold AsmCore.Mem.Frozen at hfj
  cases hp : m.perm (pc + BitVec.ofNat 64 j) with
  | none => rfl
  | some p =>
    rw [hp] at hfj
    simp only [Option.frozen, AsmCore.Perm.frozen, Bool.and_eq_true, Bool.not_eq_true'] at hfj
    exact hfj.2

theorem DecCache.fetchMem_of_get? {dc : DecCache} {m : AsmCore.Memory} (hinv : dc.Inv m)
    {pc : BitVec 64} {inst : Arm64.Instr} (hget : dc.get? pc = some inst)
    {OsExt : Type} (prog : Arm64.CpuProgram OsExt AsmCore.LinuxVmMeta) :
    prog.fetchMem m pc = some inst := by
  obtain ⟨halign, hex, _, hdec⟩ := hinv pc inst hget
  have hmod : pc.toNat % 4 = 0 := (dec_bv64_and3_eq_zero_iff pc).mp halign
  unfold Arm64.CpuProgram.fetchMem
  simp [hmod, hex, hdec]

theorem DecCache.inv_set {dc : DecCache} {m : AsmCore.Memory} (hinv : dc.Inv m)
    {pc : BitVec 64} {inst : Arm64.Instr}
    (halign : pc &&& 3#64 = 0#64)
    (hex : m.canExec pc 4 = true)
    (hfr : ∀ j < 4, m.Frozen (pc + BitVec.ofNat 64 j))
    (hdec : Arm64.decode (m.read32 pc) = some inst) :
    (dc.set pc inst).Inv m := by
  intro pc' inst' hget
  rw [DecCache.get?_set_aligned dc halign] at hget
  by_cases heq : pc' = pc
  · subst heq
    simp only [↓reduceIte, Option.some.injEq] at hget
    subst hget
    exact ⟨halign, hex, hfr, hdec⟩
  · simp only [heq, ↓reduceIte] at hget
    exact hinv pc' inst' hget

theorem DecCache.inv_set_of_allPerm {dc : DecCache} {m : AsmCore.Memory} (hinv : dc.Inv m)
    {pc : BitVec 64} {inst : Arm64.Instr}
    (halign : pc &&& 3#64 = 0#64)
    (hex : m.canExec pc 4 = true)
    (hfr : m.allPerm (·.frozen) pc 4 = true)
    (hdec : Arm64.decode (m.read32 pc) = some inst) :
    (dc.set pc inst).Inv m :=
  DecCache.inv_set hinv halign hex (DecCache.allPerm_four_iff.mp hfr) hdec

theorem DecCache.inv_set_of_not_write {dc : DecCache} {m : AsmCore.Memory} (hinv : dc.Inv m)
    {pc : BitVec 64} {inst : Arm64.Instr}
    (halign : pc &&& 3#64 = 0#64)
    (hex : m.canExec pc 4 = true)
    (hnw : ∀ j < 4, (m.perm (pc + BitVec.ofNat 64 j)).w = false)
    (hdec : Arm64.decode (m.read32 pc) = some inst) :
    (dc.set pc inst).Inv m := by
  refine DecCache.inv_set hinv halign hex ?_ hdec
  have hex4 := DecCache.allPerm_four_iff.mp hex
  intro j hj
  have hxj := hex4 j hj
  have hwj := hnw j hj
  unfold AsmCore.Mem.Frozen
  cases hp : m.perm (pc + BitVec.ofNat 64 j) with
  | none => rw [hp] at hxj; cases hxj
  | some p =>
    rw [hp] at hxj hwj
    simp [Option.frozen, AsmCore.Perm.frozen, hxj, hwj]

theorem DecCache.inv_set_of_fetchMem {dc : DecCache} {m : AsmCore.Memory} (hinv : dc.Inv m)
    {OsExt : Type} {prog : Arm64.CpuProgram OsExt AsmCore.LinuxVmMeta}
    {pc : BitVec 64} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem m pc = some inst)
    (hfr : m.allPerm (·.frozen) pc 4 = true) :
    (dc.set pc inst).Inv m := by
  unfold Arm64.CpuProgram.fetchMem at hfetch
  by_cases hmod : pc.toNat % 4 = 0
  · simp only [ne_eq, hmod, not_true_eq_false, ↓reduceIte] at hfetch
    cases hex : m.canExec pc 4 with
    | false => simp [hex] at hfetch
    | true =>
      simp only [hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfetch
      exact DecCache.inv_set_of_allPerm hinv ((dec_bv64_and3_eq_zero_iff pc).mpr hmod) hex hfr hfetch
  · simp [hmod] at hfetch

private theorem read32_eq_of_keepsFrozen {m1 m2 : AsmCore.Memory} {pc : BitVec 64}
    (hkf : m1.KeepsFrozen m2) (hf : ∀ j < 4, m1.Frozen (pc + BitVec.ofNat 64 j)) :
    m2.read32 pc = m1.read32 pc := by
  have hr : ∀ j < 4, m2.read8 (pc + BitVec.ofNat 64 j) = m1.read8 (pc + BitVec.ofNat 64 j) :=
    fun j hj => (hkf _ (hf j hj)).1
  have r0 : m2.read8 (pc + 0#64) = m1.read8 (pc + 0#64) := hr 0 (by omega)
  have r1 : m2.read8 (pc + 1#64) = m1.read8 (pc + 1#64) := hr 1 (by omega)
  have r2 : m2.read8 (pc + 2#64) = m1.read8 (pc + 2#64) := hr 2 (by omega)
  have r3 : m2.read8 (pc + 3#64) = m1.read8 (pc + 3#64) := hr 3 (by omega)
  unfold AsmCore.Mem.read32
  rw [r0, r1, r2, r3]

/-- Automatic decode-cache survival across every `KeepsFrozen` memory transition (memory writes,
    `SYS_mmap`, `SYS_munmap`, `SYS_brk`, `SYS_mprotect`, and masked substate bridges). -/
theorem DecCache.inv_of_keepsFrozen {dc : DecCache} {m1 m2 : AsmCore.Memory}
    (hkf : m1.KeepsFrozen m2) (hinv : dc.Inv m1) : dc.Inv m2 := by
  intro pc inst hget
  obtain ⟨halign, hex, hf, hdec⟩ := hinv pc inst hget
  have hfr2 : ∀ j < 4, m2.Frozen (pc + BitVec.ofNat 64 j) := by
    intro j hj
    unfold AsmCore.Mem.Frozen
    rw [(hkf _ (hf j hj)).2.1]
    exact hf j hj
  have hex2 : m2.canExec pc 4 = true := by
    unfold AsmCore.Mem.canExec at hex ⊢
    rw [DecCache.allPerm_four_iff] at hex ⊢
    intro j hj
    rw [(hkf _ (hf j hj)).2.1]
    exact hex j hj
  exact ⟨halign, hex2, hfr2, by rw [read32_eq_of_keepsFrozen hkf hf, hdec]⟩

theorem DecCache.keepsFrozen_of_cells {m1 m2 : AsmCore.Memory}
    (hcells : ∀ a, m1.Frozen a → m2.cells a = m1.cells a) : m1.KeepsFrozen m2 := by
  intro a hf
  have hc := hcells a hf
  simp [AsmCore.Mem.read8, AsmCore.Mem.perm, AsmCore.Mem.vmMeta, hc]

theorem DecCache.inv_of_keepsFrozen_cells {dc : DecCache} {m1 m2 : AsmCore.Memory}
    (hcells : ∀ a, m1.Frozen a → m2.cells a = m1.cells a) (hinv : dc.Inv m1) : dc.Inv m2 :=
  DecCache.inv_of_keepsFrozen (DecCache.keepsFrozen_of_cells hcells) hinv

theorem DecCache.keepsFrozen_wrapSvcState {OsExt : Type}
    (s sRaw : Arm64.CpuState OsExt AsmCore.LinuxVmMeta) :
    s.mem.KeepsFrozen (Arm64.wrapSvcState s sRaw).mem := by
  apply DecCache.keepsFrozen_of_cells
  intro a hf
  unfold Arm64.wrapSvcState
  simp [AsmCore.Mem.Frozen] at hf ⊢
  simp [hf]

/-! ## 2. Zero-Allocation Constant-Time `.varTime`-Freedom Checkers & Concrete `ctTrace?` Helpers -/

/-- True when a `SimdElemInstr` is a floating-point operation (emits `.varTime`). -/
@[expose, inline] def simdElemIsFp : Arm64.SimdElemInstr → Bool
  | .fp .. => true
  | .int .. | .dot .. => false

/-- True when `inst` is the Linux supervisor-call instruction `SVC #0`. -/
@[expose, inline] def instIsSvc0 : Arm64.Instr → Bool
  | .system false imm => imm == 0#16
  | _ => false

/-- True when `inst` writes `FPCR` (`MSR FPCR, Xt`), whose `.varTime` status depends on whether
    `Xt` is zero (non-zero writes trap). -/
@[expose, inline] def instIsMsrFpcr : Arm64.Instr → Bool
  | .sysReg false sysreg _ => sysreg == 0x5a20#15
  | _ => false

/-- True when `sysreg` is a modeled readable system register (`Arm64.sysRegReadVal?` returns
    `some _`), independent of the machine state. -/
@[expose, inline] def sysRegReadKnown (sysreg : BitVec 15) : Bool :=
  sysreg == 0x5e82#15 || sysreg == 0x5a10#15 || sysreg == 0x5a20#15 ||
  sysreg == 0x5a21#15 || sysreg == 0x5807#15 || sysreg == 0x5a15#15

private theorem sysRegReadVal?_isSome (s : Arm64.State) (sysreg : BitVec 15) :
    (Arm64.sysRegReadVal? s sysreg).isSome = sysRegReadKnown sysreg := by
  unfold Arm64.sysRegReadVal? sysRegReadKnown
  cases sysreg == 0x5e82#15 <;> cases sysreg == 0x5a10#15 <;> cases sysreg == 0x5a20#15 <;>
    cases sysreg == 0x5a21#15 <;> cases sysreg == 0x5807#15 <;> cases sysreg == 0x5a15#15 <;> rfl

/-- True when `inst` is a non-`SVC #0` instruction whose `Arm64.instEffectsBase`
    always emits `.varTime`. -/
@[expose] def instIsVarTime : Arm64.Instr → Bool
  | .udf .. => true
  | .system isHalt imm => isHalt || imm != 0#16
  | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar ..
  | .sve .. => true
  | .fmovGprVec sf ftype rmode opcode _ _ => !Arm64.fmovGprVecIsBitwise sf ftype rmode opcode
  | .sysReg isRead sysreg _ =>
    !(if isRead then sysRegReadKnown sysreg else Arm64.sysRegWriteKnown sysreg)
  | .simdInsDup q op imm5 imm4 _ _ => !Arm64.simdInsDupIsValid q op imm5 imm4
  | .simdPermute q size _ opcode _ _ => !Arm64.simdPermuteIsValid q size opcode
  | .simdExt q _ imm4 _ _ => !Arm64.simdExtIsValid q imm4
  | .simdImmShift q op immh _ opc _ _ => Arm64.simdImmShiftOpTiming q op immh opc == .varTime
  | .simdThreeSame q u size _ opc _ _ => Arm64.simdThreeSameOpTiming q u size opc == .varTime
  | .simdTwoRegMisc q u size opc _ _ => Arm64.simdTwoRegMiscOpTiming q u size opc == .varTime
  | .simdAcrossLanes q u size opc _ _ => Arm64.simdAcrossLanesOpTiming q u size opc == .varTime
  | .simdThreeDiff _ _ size _ opc _ _ => Arm64.simdThreeDiffOpTiming size opc == .varTime
  | .simdElem op => Arm64.simdElemOpTiming op == .varTime
  | .simdScalar op => Arm64.simdScalarOpTiming op == .varTime
  | _ => false

/-- True when `inst` is guaranteed to emit zero `.varTime` effects across every state transition
    (all non-`SVC #0`, non-`MSR FPCR`, non-`.varTime` instructions). Allows fast execution to certify
    `(AsmCore.ctTrace? (Arm64.stepEffects ...)).isSome = true` with zero `List Effect`
    allocation. -/
@[expose, inline] def instIsNoVarTime (inst : Arm64.Instr) : Bool :=
  !instIsSvc0 inst && !instIsVarTime inst && !instIsMsrFpcr inst

/-- True when `inst` is `.varTime`-free (non-`SVC #0`, non-floating-point) and covered by
    Armv8.4-A `FEAT_DIT` (`Arm64.isDitCovered inst = true`), so executing it with `PSTATE.DIT = 1`
    emits neither `.varTime` nor `.nonDit` effects. -/
@[expose, inline] def instIsDitSafe (inst : Arm64.Instr) : Bool :=
  instIsNoVarTime inst && Arm64.isDitCovered inst

theorem instIsSvc0_eq_true_iff (inst : Arm64.Instr) :
    instIsSvc0 inst = true ↔ inst = .system false 0#16 := by
  cases inst with
  | system isHalt imm =>
    cases isHalt with
    | true => simp [instIsSvc0]
    | false => simp [instIsSvc0]
  | _ => simp [instIsSvc0]

theorem ne_svc0_of_instIsNoVarTime {inst : Arm64.Instr} (h : instIsNoVarTime inst = true) :
    inst ≠ .system false 0#16 := by
  intro heq
  subst heq
  cases h

theorem instIsNoVarTime_of_instIsDitSafe {inst : Arm64.Instr} (h : instIsDitSafe inst = true) :
    instIsNoVarTime inst = true := by
  unfold instIsDitSafe at h
  exact (Bool.and_eq_true _ _ ▸ h).1

theorem isDitCovered_of_instIsDitSafe {inst : Arm64.Instr} (h : instIsDitSafe inst = true) :
    Arm64.isDitCovered inst = true := by
  unfold instIsDitSafe at h
  exact (Bool.and_eq_true _ _ ▸ h).2

private theorem ctTrace?_cons_eq (e : Arm64.Effect) (es : List Arm64.Effect) :
    AsmCore.ctTrace? (e :: es) =
      match AsmCore.ctEffect? e, AsmCore.ctTrace? es with
      | some e', some es' => some (e' :: es')
      | _, _ => none := by
  unfold AsmCore.ctTrace?
  simp only [List.mapM_cons]
  cases AsmCore.ctEffect? e <;> cases List.mapM AsmCore.ctEffect? es <;> rfl

private theorem ctTrace?_append_eq (t1 t2 : List Arm64.Effect) :
    AsmCore.ctTrace? (t1 ++ t2) =
      match AsmCore.ctTrace? t1, AsmCore.ctTrace? t2 with
      | some r1, some r2 => some (r1 ++ r2)
      | _, _ => none := by
  induction t1 with
  | nil =>
    change AsmCore.ctTrace? t2 = match some [], AsmCore.ctTrace? t2 with
      | some r1, some r2 => some (r1 ++ r2)
      | _, _ => none
    cases AsmCore.ctTrace? t2 <;> rfl
  | cons e es ih =>
    simp only [List.cons_append, ctTrace?_cons_eq, ih]
    cases AsmCore.ctEffect? e <;> cases AsmCore.ctTrace? es <;> cases AsmCore.ctTrace? t2 <;> rfl

private theorem ctTrace?_eq_some_of_ctEffect_id :
    ∀ l : List Arm64.Effect, (∀ e ∈ l, AsmCore.ctEffect? e = some e) →
      AsmCore.ctTrace? l = some l
  | [], _ => rfl
  | e :: es, h => by
    rw [ctTrace?_cons_eq, h e List.mem_cons_self,
      ctTrace?_eq_some_of_ctEffect_id es (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem ctEffect_id_nil :
    ∀ e ∈ ([] : List Arm64.Effect), AsmCore.ctEffect? e = some e := by
  simp

private theorem ctEffect_id_cons {x : Arm64.Effect} {xs : List Arm64.Effect}
    (hx : AsmCore.ctEffect? x = some x) (hxs : ∀ e ∈ xs, AsmCore.ctEffect? e = some e) :
    ∀ e ∈ x :: xs, AsmCore.ctEffect? e = some e := by
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · exact hx
  · exact hxs e h

private theorem ctEffect_id_append {a b : List Arm64.Effect}
    (ha : ∀ e ∈ a, AsmCore.ctEffect? e = some e) (hb : ∀ e ∈ b, AsmCore.ctEffect? e = some e) :
    ∀ e ∈ a ++ b, AsmCore.ctEffect? e = some e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

private theorem ctEffect_id_ite {c : Prop} [Decidable c] {a b : List Arm64.Effect}
    (ha : ∀ e ∈ a, AsmCore.ctEffect? e = some e) (hb : ∀ e ∈ b, AsmCore.ctEffect? e = some e) :
    ∀ e ∈ (if c then a else b), AsmCore.ctEffect? e = some e := by
  split
  · exact ha
  · exact hb

private theorem instEffectsBase_ctEffect_id (s s' : Arm64.State) {inst : Arm64.Instr}
    (hnvt : instIsNoVarTime inst = true) :
    ∀ e ∈ Arm64.instEffectsBase s s' inst, AsmCore.ctEffect? e = some e := by
  cases inst with
  | system isHalt imm =>
    cases isHalt <;> simp [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] at hnvt
  | fmovGprVec sf ftype rmode opcode _ _ =>
    have hbw : Arm64.fmovGprVecIsBitwise sf ftype rmode opcode = true := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hbw] at hm
  | sysReg isRead sysreg rt =>
    cases isRead with
    | true =>
      have hok : sysRegReadKnown sysreg = true := by
        simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
      intro e hm
      simp [Arm64.instEffectsBase, sysRegReadVal?_isSome, hok] at hm
    | false =>
      have ⟨hok, hne⟩ : Arm64.sysRegWriteKnown sysreg = true ∧ (sysreg == 0x5a20#15) = false := by
        simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr,
          Bool.and_eq_true, Bool.not_eq_true'] using hnvt
      intro e hm
      simp [Arm64.instEffectsBase, hok, hne] at hm
  | simdInsDup q op imm5 imm4 _ _ =>
    have hv : Arm64.simdInsDupIsValid q op imm5 imm4 = true := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hv] at hm
  | simdPermute q size _ opcode _ _ =>
    have hv : Arm64.simdPermuteIsValid q size opcode = true := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hv] at hm
  | simdExt q _ imm4 _ _ =>
    have hv : Arm64.simdExtIsValid q imm4 = true := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hv] at hm
  | simdImmShift q op immh _ opc _ _ =>
    have hfp : (Arm64.simdImmShiftOpTiming q op immh opc == .varTime) = false := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hfp] at hm
  | simdThreeSame q u size _ opc _ _ =>
    have hfp : (Arm64.simdThreeSameOpTiming q u size opc == .varTime) = false := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hfp] at hm
  | simdTwoRegMisc q u size opc _ _ =>
    have hfp : (Arm64.simdTwoRegMiscOpTiming q u size opc == .varTime) = false := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hfp] at hm
  | simdAcrossLanes q u size opc _ _ =>
    have hfp : (Arm64.simdAcrossLanesOpTiming q u size opc == .varTime) = false := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hfp] at hm
  | simdThreeDiff _ _ size _ opc _ _ =>
    have hfp : (Arm64.simdThreeDiffOpTiming size opc == .varTime) = false := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hfp] at hm
  | simdElem op =>
    have hfp : (Arm64.simdElemOpTiming op == .varTime) = false := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hfp] at hm
  | simdScalar op =>
    have hfp : (Arm64.simdScalarOpTiming op == .varTime) = false := by
      simpa [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] using hnvt
    intro e hm
    simp [Arm64.instEffectsBase, hfp] at hm
  | dataProc2 w op rd rn rm =>
    intro e hm
    cases op <;> simp [Arm64.instEffectsBase] at hm <;> (try subst hm; rfl)
  | _ =>
    first
    | (exfalso; simp [instIsNoVarTime, instIsSvc0, instIsVarTime, instIsMsrFpcr] at hnvt; done)
    | (dsimp only [Arm64.instEffectsBase]
       repeat (first
         | exact ctEffect_id_nil
         | apply ctEffect_id_ite
         | apply ctEffect_id_append
         | apply ctEffect_id_cons rfl))

theorem ctTrace?_instEffectsBase_eq_none_of_instIsVarTime (s s' : Arm64.State) {inst : Arm64.Instr}
    (hvt : instIsVarTime inst = true) :
    AsmCore.ctTrace? (Arm64.instEffectsBase s s' inst) = none := by
  cases inst with
  | system isHalt imm =>
    have hcond : (!isHalt && imm == 0#16) = false := by
      cases isHalt with
      | true => rfl
      | false =>
        simp only [instIsVarTime, Bool.false_or, bne_iff_ne] at hvt
        simp [hvt]
    simp [Arm64.instEffectsBase, hcond, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | fmovGprVec sf ftype rmode opcode _ _ =>
    have hbw : Arm64.fmovGprVecIsBitwise sf ftype rmode opcode = false := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hbw, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | sysReg isRead sysreg rt =>
    cases isRead with
    | true =>
      have hok : sysRegReadKnown sysreg = false := by
        simpa [instIsVarTime] using hvt
      simp [Arm64.instEffectsBase, sysRegReadVal?_isSome, hok, AsmCore.ctTrace?, AsmCore.ctEffect?]
    | false =>
      have hok : Arm64.sysRegWriteKnown sysreg = false := by
        simpa [instIsVarTime] using hvt
      simp [Arm64.instEffectsBase, hok, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdInsDup q op imm5 imm4 _ _ =>
    have hv : Arm64.simdInsDupIsValid q op imm5 imm4 = false := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hv, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdPermute q size _ opcode _ _ =>
    have hv : Arm64.simdPermuteIsValid q size opcode = false := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hv, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdExt q _ imm4 _ _ =>
    have hv : Arm64.simdExtIsValid q imm4 = false := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hv, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdImmShift q op immh _ opc _ _ =>
    have hfp : (Arm64.simdImmShiftOpTiming q op immh opc == .varTime) = true := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hfp, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdThreeSame q u size _ opc _ _ =>
    have hfp : (Arm64.simdThreeSameOpTiming q u size opc == .varTime) = true := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hfp, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdTwoRegMisc q u size opc _ _ =>
    have hfp : (Arm64.simdTwoRegMiscOpTiming q u size opc == .varTime) = true := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hfp, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdAcrossLanes q u size opc _ _ =>
    have hfp : (Arm64.simdAcrossLanesOpTiming q u size opc == .varTime) = true := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hfp, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdThreeDiff _ _ size _ opc _ _ =>
    have hfp : (Arm64.simdThreeDiffOpTiming size opc == .varTime) = true := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hfp, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdElem op =>
    have hfp : (Arm64.simdElemOpTiming op == .varTime) = true := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hfp, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | simdScalar op =>
    have hfp : (Arm64.simdScalarOpTiming op == .varTime) = true := by
      simpa [instIsVarTime] using hvt
    simp [Arm64.instEffectsBase, hfp, AsmCore.ctTrace?, AsmCore.ctEffect?]
  | sve op =>
    cases op <;> (dsimp only [Arm64.instEffectsBase]; repeat (first | rfl | split))
  | _ =>
    first | rfl | cases hvt

theorem instEffectsBase_noVarTime (s s' : Arm64.State) {inst : Arm64.Instr}
    (hnvt : instIsNoVarTime inst = true) :
    ∀ e ∈ Arm64.instEffectsBase s s' inst, e ≠ .varTime := by
  intro e he hvt
  have h := instEffectsBase_ctEffect_id s s' hnvt e he
  rw [hvt] at h
  cases h

theorem instEffects_noVarTime (s s' : Arm64.State) {inst : Arm64.Instr}
    (hnvt : instIsNoVarTime inst = true) :
    ∀ e ∈ Arm64.instEffects s s' inst, e ≠ .varTime := by
  have hb := instEffectsBase_noVarTime s s' hnvt
  unfold Arm64.instEffects
  split
  · exact hb
  · dsimp only
    split
    · exact hb
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact hb e h
      · simp only [List.mem_singleton] at h
        subst h
        intro hvt; cases hvt

theorem stepEffects_noVarTime {prog : Arm64.Program} {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst) (hnvt : instIsNoVarTime inst = true) :
    ∀ e ∈ Arm64.stepEffects prog s s', e ≠ .varTime := by
  unfold Arm64.stepEffects
  rw [hfetch]
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · intro hvt; cases hvt
  · exact instEffects_noVarTime s s' hnvt e h

theorem stepEffects_noVarTime_of_fetch_none {prog : Arm64.Program} {s s' : Arm64.State}
    (hfetch : prog.fetchMem s.mem s.pc = none) :
    ∀ e ∈ Arm64.stepEffects prog s s', e ≠ .varTime := by
  unfold Arm64.stepEffects
  rw [hfetch]
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  intro hvt; cases hvt

theorem ctTrace?_instEffects_eq_some_of_instIsNoVarTime (s s' : Arm64.State) {inst : Arm64.Instr}
    (hnvt : instIsNoVarTime inst = true) :
    AsmCore.ctTrace? (Arm64.instEffects s s' inst) = some (Arm64.instEffects s s' inst) := by
  apply ctTrace?_eq_some_of_ctEffect_id
  have hb := instEffectsBase_ctEffect_id s s' hnvt
  unfold Arm64.instEffects
  split
  · exact hb
  · dsimp only
    split
    · exact hb
    · exact ctEffect_id_append hb (ctEffect_id_cons rfl ctEffect_id_nil)

theorem ctTrace?_instEffects_of_instIsNoVarTime (s s' : Arm64.State) {inst : Arm64.Instr}
    (hnvt : instIsNoVarTime inst = true) :
    (AsmCore.ctTrace? (Arm64.instEffects s s' inst)).isSome = true := by
  rw [ctTrace?_instEffects_eq_some_of_instIsNoVarTime s s' hnvt]
  rfl

theorem ctTrace?_stepEffects_eq_some_of_instIsNoVarTime {prog : Arm64.Program}
    {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst) (hnvt : instIsNoVarTime inst = true) :
    AsmCore.ctTrace? (Arm64.stepEffects prog s s') = some (Arm64.stepEffects prog s s') := by
  unfold Arm64.stepEffects
  rw [hfetch, ctTrace?_cons_eq, ctTrace?_instEffects_eq_some_of_instIsNoVarTime s s' hnvt]
  rfl

theorem ctTrace?_stepEffects_of_instIsNoVarTime {prog : Arm64.Program}
    {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst) (hnvt : instIsNoVarTime inst = true) :
    (AsmCore.ctTrace? (Arm64.stepEffects prog s s')).isSome = true := by
  rw [ctTrace?_stepEffects_eq_some_of_instIsNoVarTime hfetch hnvt]
  rfl

theorem ctTrace?_stepEffects_of_exec {prog : Arm64.Program} {s : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst) (hnvt : instIsNoVarTime inst = true) :
    (AsmCore.ctTrace? (Arm64.stepEffects prog s (Arm64.execInstPure inst s))).isSome = true :=
  ctTrace?_stepEffects_of_instIsNoVarTime hfetch hnvt

theorem instEffects_eq_base_of_instIsDitSafe {s s' : Arm64.State} {inst : Arm64.Instr}
    (hdit : s.dit = true) (hsafe : instIsDitSafe inst = true) :
    Arm64.instEffects s s' inst = Arm64.instEffectsBase s s' inst := by
  unfold Arm64.instEffects
  rw [hdit, isDitCovered_of_instIsDitSafe hsafe]
  rfl

theorem ctTrace?_stepEffects_of_instIsDitSafe {prog : Arm64.Program}
    {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hdit : s.dit = true) (hsafe : instIsDitSafe inst = true) :
    AsmCore.ctTrace? (Arm64.stepEffects prog s s') =
      some (.pc s.pc :: Arm64.instEffectsBase s s' inst) := by
  rw [ctTrace?_stepEffects_eq_some_of_instIsNoVarTime hfetch (instIsNoVarTime_of_instIsDitSafe hsafe)]
  unfold Arm64.stepEffects
  rw [hfetch]
  dsimp only
  rw [instEffects_eq_base_of_instIsDitSafe hdit hsafe]

theorem ctTrace?_instEffects_eq_none_of_instIsVarTime (s s' : Arm64.State) {inst : Arm64.Instr}
    (hvt : instIsVarTime inst = true) :
    AsmCore.ctTrace? (Arm64.instEffects s s' inst) = none := by
  have hb := ctTrace?_instEffectsBase_eq_none_of_instIsVarTime s s' hvt
  unfold Arm64.instEffects
  split
  · exact hb
  · dsimp only
    split
    · exact hb
    · rw [ctTrace?_append_eq, hb]

/-! ### Concrete `ctTrace?` Observation Checkers & Accumulators (`trackCt`) -/

/-- Prepend an effect onto an optional projected CT trace. -/
@[expose, inline] def consOptEffect (e : Arm64.Effect) :
    Option (List Arm64.Effect) → Option (List Arm64.Effect)
  | none => none
  | some rest => some (e :: rest)

/-- Direct structural-recursive equivalent of `AsmCore.ctTrace?` without `List.mapM` typeclass
    dispatch, suitable for kernel reduction when `trackCt = true`. -/
@[expose] def fastCtTrace? : List Arm64.Effect → Option (List Arm64.Effect)
  | [] => some []
  | e :: es =>
    Option.casesOn (motive := fun _ => Option (List Arm64.Effect))
      (AsmCore.ctEffect? e) none fun e' =>
        consOptEffect e' (fastCtTrace? es)

/-- Compute the exact `AsmCore.ctTrace? (Arm64.instEffects s s' inst)` observation for one
    instruction transition `(s, s')`:
    - returns `none` immediately for `.varTime` floating-point instructions;
    - projects `Arm64.linuxSvcEffects s s'` via `fastCtTrace?` for `SVC #0`;
    - returns `some (Arm64.instEffects s s' inst)` directly for all `.varTime`-free non-`SVC #0`
      instructions without traversing `ctEffect?`. -/
@[expose] def instCtEffects? (s s' : Arm64.State) (inst : Arm64.Instr) :
    Option (List Arm64.Effect) :=
  cond (instIsVarTime inst) none
    (cond (instIsSvc0 inst)
      (fastCtTrace? (Arm64.linuxSvcEffects s s'))
      (cond (instIsNoVarTime inst)
        (some (Arm64.instEffects s s' inst))
        (fastCtTrace? (Arm64.instEffects s s' inst))))

/-- Compute the exact `AsmCore.ctTrace? (Arm64.stepEffects prog s s')` observation for a fetched
    instruction `inst` at `s.pc`. -/
@[expose] def stepCtEffects? (s s' : Arm64.State) (inst : Arm64.Instr) :
    Option (List Arm64.Effect) :=
  consOptEffect (.pc s.pc) (instCtEffects? s s' inst)

/-- Compute the exact `AsmCore.ctTrace? (Arm64.stepEffects prog s s')` observation given
    `inst? = prog.fetchMem s.mem s.pc`. -/
@[expose] def stepCtEffectsOpt? (s s' : Arm64.State) :
    Option Arm64.Instr → Option (List Arm64.Effect)
  | none => some [.pc s.pc]
  | some inst => stepCtEffects? s s' inst

/-- Append two optional constant-time effect traces, propagating `none` (`.varTime`) strictly. -/
@[expose] def appendCtTrace? :
    Option (List Arm64.Effect) → Option (List Arm64.Effect) → Option (List Arm64.Effect)
  | some acc, some step => some (acc ++ step)
  | _, _ => none

/-- Update an optional CT-trace accumulator for one step executing `inst`:
    - when `trackCt = true`, appends the concrete `stepCtEffects? s s' inst` observation;
    - when `trackCt = false`, allocates zero `List Effect` cells for `.varTime`-free non-`SVC #0`
      instructions while still failing closed to `none` on `.varTime` instructions or syscalls. -/
@[expose] def recordStepCt? (trackCt : Bool) (acc? : Option (List Arm64.Effect))
    (s s' : Arm64.State) (inst : Arm64.Instr) : Option (List Arm64.Effect) :=
  cond trackCt
    (appendCtTrace? acc? (stepCtEffects? s s' inst))
    (cond (instIsNoVarTime inst) acc?
      (cond (instIsSvc0 inst)
        (Option.casesOn (motive := fun _ => Option (List Arm64.Effect))
          (fastCtTrace? (Arm64.linuxSvcEffects s s')) none fun _ => acc?)
        (cond (instIsVarTime inst) none
          (Option.casesOn (motive := fun _ => Option (List Arm64.Effect))
            (fastCtTrace? (Arm64.instEffects s s' inst)) none fun _ => acc?))))

theorem fastCtTrace?_eq (tr : List Arm64.Effect) :
    fastCtTrace? tr = AsmCore.ctTrace? tr := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    unfold fastCtTrace?
    rw [ctTrace?_cons_eq, ih]
    cases AsmCore.ctEffect? e with
    | none => rfl
    | some e' =>
      cases AsmCore.ctTrace? es <;> rfl

theorem instCtEffects?_eq (s s' : Arm64.State) (inst : Arm64.Instr) :
    instCtEffects? s s' inst = AsmCore.ctTrace? (Arm64.instEffects s s' inst) := by
  unfold instCtEffects?
  cases hvt : instIsVarTime inst with
  | true =>
    simp only [Bool.cond_true]
    exact (ctTrace?_instEffects_eq_none_of_instIsVarTime s s' hvt).symm
  | false =>
    simp only [Bool.cond_false]
    cases hsvc : instIsSvc0 inst with
    | true =>
      have heq : inst = .system false 0#16 := (instIsSvc0_eq_true_iff inst).mp hsvc
      subst heq
      simp only [Bool.cond_true, fastCtTrace?_eq]
      have hinst : Arm64.instEffects s s' (.system false 0#16) = Arm64.linuxSvcEffects s s' := by
        unfold Arm64.instEffects
        cases s.dit <;> rfl
      rw [hinst]
    | false =>
      simp only [Bool.cond_false]
      cases hnvt : instIsNoVarTime inst with
      | true =>
        simp only [Bool.cond_true]
        exact (ctTrace?_instEffects_eq_some_of_instIsNoVarTime s s' hnvt).symm
      | false =>
        simp only [Bool.cond_false, fastCtTrace?_eq]

theorem stepCtEffects?_eq {prog : Arm64.Program} {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst) :
    stepCtEffects? s s' inst = AsmCore.ctTrace? (Arm64.stepEffects prog s s') := by
  unfold stepCtEffects? Arm64.stepEffects
  rw [hfetch, instCtEffects?_eq, ctTrace?_cons_eq]
  cases AsmCore.ctTrace? (Arm64.instEffects s s' inst) <;> rfl

theorem stepCtEffectsOpt?_eq (prog : Arm64.Program) (s s' : Arm64.State) :
    stepCtEffectsOpt? s s' (prog.fetchMem s.mem s.pc) =
      AsmCore.ctTrace? (Arm64.stepEffects prog s s') := by
  cases hfetch : prog.fetchMem s.mem s.pc with
  | none =>
    unfold stepCtEffectsOpt? Arm64.stepEffects
    rw [hfetch]
    rfl
  | some inst =>
    exact stepCtEffects?_eq hfetch

theorem appendCtTrace?_eq (tr1 tr2 : List Arm64.Effect) :
    appendCtTrace? (AsmCore.ctTrace? tr1) (AsmCore.ctTrace? tr2) =
      AsmCore.ctTrace? (tr1 ++ tr2) := by
  rw [ctTrace?_append_eq]
  cases AsmCore.ctTrace? tr1 <;> cases AsmCore.ctTrace? tr2 <;> rfl

theorem recordStepCt?_true {prog : Arm64.Program} {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst) (tr : List Arm64.Effect) :
    recordStepCt? true (AsmCore.ctTrace? tr) s s' inst =
      AsmCore.ctTrace? (tr ++ Arm64.stepEffects prog s s') := by
  unfold recordStepCt?
  simp only [Bool.cond_true, stepCtEffects?_eq hfetch, appendCtTrace?_eq]

theorem recordStepCt?_false_isSome {prog : Arm64.Program} {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst) {acc? : Option (List Arm64.Effect)}
    (hres : (recordStepCt? false acc? s s' inst).isSome = true) :
    acc?.isSome = true ∧ (AsmCore.ctTrace? (Arm64.stepEffects prog s s')).isSome = true := by
  unfold recordStepCt? at hres
  simp only [Bool.cond_false] at hres
  cases hnvt : instIsNoVarTime inst with
  | true =>
    rw [hnvt] at hres
    simp only [Bool.cond_true] at hres
    exact ⟨hres, ctTrace?_stepEffects_of_instIsNoVarTime hfetch hnvt⟩
  | false =>
    rw [hnvt] at hres
    simp only [Bool.cond_false] at hres
    cases hsvc : instIsSvc0 inst with
    | false =>
      rw [hsvc] at hres
      simp only [Bool.cond_false] at hres
      cases hvt : instIsVarTime inst with
      | true =>
        rw [hvt] at hres
        simp only [Bool.cond_true] at hres
        cases hres
      | false =>
        rw [hvt] at hres
        simp only [Bool.cond_false, fastCtTrace?_eq] at hres
        cases hct : AsmCore.ctTrace? (Arm64.instEffects s s' inst) with
        | none =>
          rw [hct] at hres
          cases hres
        | some cts =>
          rw [hct] at hres
          refine ⟨hres, ?_⟩
          unfold Arm64.stepEffects
          rw [hfetch, ctTrace?_cons_eq, hct]
          rfl
    | true =>
      rw [hsvc] at hres
      simp only [Bool.cond_true] at hres
      have heq : inst = .system false 0#16 := (instIsSvc0_eq_true_iff inst).mp hsvc
      subst heq
      rw [fastCtTrace?_eq] at hres
      cases hct : AsmCore.ctTrace? (Arm64.linuxSvcEffects s s') with
      | none =>
        rw [hct] at hres
        cases hres
      | some cts =>
        rw [hct] at hres
        refine ⟨hres, ?_⟩
        unfold Arm64.stepEffects
        rw [hfetch, ctTrace?_cons_eq]
        have hinst : Arm64.instEffects s s' (.system false 0#16) = Arm64.linuxSvcEffects s s' := by
          unfold Arm64.instEffects
          cases s.dit <;> rfl
        rw [hinst, hct]
        rfl

theorem recordStepCt?_false_isSome_append {prog : Arm64.Program} {s s' : Arm64.State}
    {inst : Arm64.Instr} (hfetch : prog.fetchMem s.mem s.pc = some inst)
    {tr : List Arm64.Effect} {acc? : Option (List Arm64.Effect)}
    (hacc : acc?.isSome = true → (AsmCore.ctTrace? tr).isSome = true)
    (hres : (recordStepCt? false acc? s s' inst).isSome = true) :
    (AsmCore.ctTrace? (tr ++ Arm64.stepEffects prog s s')).isSome = true := by
  obtain ⟨ha, hs⟩ := recordStepCt?_false_isSome hfetch hres
  have ht := hacc ha
  rw [ctTrace?_append_eq]
  cases h1 : AsmCore.ctTrace? tr with
  | none => rw [h1] at ht; cases ht
  | some _ =>
    cases h2 : AsmCore.ctTrace? (Arm64.stepEffects prog s s') with
    | none => rw [h2] at hs; cases hs
    | some _ => rfl

end ProofLib.Arm64.FastExec

end
