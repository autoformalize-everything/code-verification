/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Linux.Effects

/-!
# Mechanized `Effects ↔ Eval` Consistency Proofs (`ProofLib.Testing.Effects.FootprintSoundness`)

Links the hand-written `Arm64.Trusted.Linux.Effects` trace extractor directly to
`Arm64.execInstPure` across **all** `Arm64.Instr` constructors so future edits to `Eval.lean`
cannot silently diverge from `Effects.lean`:
1. **Write-footprint completeness** (`execInstPure_write_footprint`,
   `execInstPure_write_in_instEffects`): every memory cell modified by `execInstPure inst s` lies
   inside some `.memWrite ea n` emitted by `instEffectsBase` (and `instEffects`).
2. **Read-footprint completeness** (`execInstPure_read_footprint`): if two memories share
   permissions and `metaReadable` and agree on every byte inside the `.memRead ea n` events of
   `instEffectsBase`, then `execInstPure` yields identical non-memory state (all registers, SIMD
   registers, `sp`, `pc`, `pstate`, `fpsr`, `dit`, `status`, `tpidrEl0`, `exclFails`, and `os`).
3. **System-register alignment** (`sysRegReadVal?_sound`, `sysRegWriteKnown_sound`): every
   non-faulting `MRS` / `MSR` in `execInstPure` matches `sysRegReadVal?` / `sysRegWriteKnown`
   with the exact source value (independent of destination `rt`, including `XZR`).
4. **Conditional-branch alignment** (`bCond_branch_sound`, `cbz_branch_sound`,
   `tbz_branch_sound`): the emitted `Effect.branch taken` bit matches `execInstPure`'s branch
   decision.
5. **Vector-FP fail-closed alignment** (`simdThreeSame_fp_is_varTime`,
   `simdTwoRegMisc_fp_is_varTime`): every named vector-FP encoding in `AsmCore.Pure.SimdOps` is
   classified as `OpTiming.varTime`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.FootprintSoundness

open Arm64

/-! ## 1. Byte-Span & Footprint Predicates -/

/-- Address `a` lies in the wrapping `n`-byte span `[ea, ea + n)`. -/
def InSpan (ea : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ i : Nat, i < n ∧ a = ea + BitVec.ofNat 64 i

/-- Address `a` is covered by some `.memWrite ea n` event in `effs`. -/
def InWriteFootprint (effs : List Effect) (a : BitVec 64) : Prop :=
  ∃ ea n, Effect.memWrite ea n ∈ effs ∧ InSpan ea n a

/-- Address `a` is covered by some `.memRead ea n` event in `effs`. -/
def InReadFootprint (effs : List Effect) (a : BitVec 64) : Prop :=
  ∃ ea n, Effect.memRead ea n ∈ effs ∧ InSpan ea n a

/-- Two memories have identical per-byte permissions and `metaReadable` flags. -/
def SameMemPerms (m₁ m₂ : Memory) : Prop :=
  (∀ a, m₁.perm a = m₂.perm a) ∧ (∀ a, m₁.metaReadable a = m₂.metaReadable a)

private theorem inSpan_mono {ea a : BitVec 64} {m n : Nat} (hle : m ≤ n)
    (h : InSpan ea m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, by omega, rfl⟩

private theorem inSpan_shift {ea a : BitVec 64} {off m n : Nat} (hle : off + m ≤ n)
    (h : InSpan (ea + BitVec.ofNat 64 off) m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  refine ⟨off + i, by omega, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem inSpan_shift2 {ea a : BitVec 64} {k n : Nat} (hle : 3 * k ≤ n)
    (h : InSpan (ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k) k a) : InSpan ea n a := by
  have heq : ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (k + k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [heq] at h
  exact inSpan_shift (by omega) h

private theorem inSpan_shift3 {ea a : BitVec 64} {k n : Nat} (hle : 4 * k ≤ n)
    (h : InSpan (ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k + BitVec.ofNat 64 k) k a) :
    InSpan ea n a := by
  have heq : ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k + BitVec.ofNat 64 k =
      ea + BitVec.ofNat 64 (k + k + k) := by
    rw [BitVec.add_assoc ea, ← BitVec.ofNat_add, BitVec.add_assoc ea, ← BitVec.ofNat_add]
  rw [heq] at h
  exact inSpan_shift (by omega) h

private theorem ne_of_not_inSpan {ea a : BitVec 64} {n i : Nat} (hi : i < n)
    (h : ¬ InSpan ea n a) : a ≠ ea + BitVec.ofNat 64 i :=
  fun heq => h ⟨i, hi, heq⟩

private theorem ne_base_of_not_inSpan {ea a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ¬ InSpan ea n a) : a ≠ ea := by
  intro heq; apply h; exact ⟨0, hn, by simpa using heq⟩

/-! ## 2. Primitive Write-Footprint Lemmas -/

private theorem write8_cells_ne (m : Memory) (ea a : BitVec 64) (v : BitVec 8)
    (hne : a ≠ ea) : (m.write8 ea v).cells a = m.cells a := by
  simp [Mem.write8, hne]

private theorem write16_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 16)
    (h : ¬ InSpan ea 2 a) : (m.write16 ea v).cells a = m.cells a := by
  simp only [Mem.write16]
  rw [write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write32_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 32)
    (h : ¬ InSpan ea 4 a) : (m.write32 ea v).cells a = m.cells a := by
  simp only [Mem.write32]
  rw [write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 3) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 2) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write64_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 64)
    (h : ¬ InSpan ea 8 a) : (m.write64 ea v).cells a = m.cells a := by
  simp only [Mem.write64]
  rw [write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 7) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 6) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 5) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 4) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 3) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 2) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write128_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 128)
    (h : ¬ InSpan ea 16 a) : (m.write128 ea v).cells a = m.cells a := by
  simp only [Mem.write128]
  rw [write64_cells_outside _ _ _ _ (fun hs => h (inSpan_shift (off := 8) (by omega) hs)),
      write64_cells_outside _ _ _ _ (fun hs => h (inSpan_mono (by omega) hs))]

private theorem writeSized_cells_outside (m : Memory) (sz : MemWidth) (ea a : BitVec 64)
    (v : BitVec 64) (h : ¬ InSpan ea sz.bytes a) :
    (m.writeSized sz ea v).cells a = m.cells a := by
  cases sz with
  | B8 => exact write8_cells_ne _ _ _ _ (ne_base_of_not_inSpan (by decide) h)
  | H16 => exact write16_cells_outside _ _ _ _ h
  | W32 => exact write32_cells_outside _ _ _ _ h
  | X64 => exact write64_cells_outside _ _ _ _ h

private theorem writeSimdSized_cells_outside (m : Memory) (sz : SimdMemSize) (ea a : BitVec 64)
    (v : BitVec 128) (h : ¬ InSpan ea sz.bytes a) :
    (m.writeSimdSized sz ea v).cells a = m.cells a := by
  cases sz with
  | B8 => exact write8_cells_ne _ _ _ _ (ne_base_of_not_inSpan (by decide) h)
  | H16 => exact write16_cells_outside _ _ _ _ h
  | S32 => exact write32_cells_outside _ _ _ _ h
  | D64 => exact write64_cells_outside _ _ _ _ h
  | Q128 => exact write128_cells_outside _ _ _ _ h

private theorem simdStoreRegs_cells_outside (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128)
    (k : Nat) (vt : BitVec 5) (ea a : BitVec 64) (m : Memory)
    (h : ¬ InSpan ea (k * sz.bytes) a) :
    (simdStoreRegs sz rd k vt ea m).cells a = m.cells a := by
  induction k generalizing vt ea m with
  | zero => rfl
  | succ k ih =>
    simp only [simdStoreRegs]
    have hmul : sz.bytes + k * sz.bytes ≤ (k + 1) * sz.bytes := by
      rw [Nat.succ_mul, Nat.add_comm]; exact Nat.le_refl _
    rw [ih _ _ _ (fun hs => h (inSpan_shift hmul hs))]
    exact writeSimdSized_cells_outside _ _ _ _ _ (fun hs => h (inSpan_mono (by omega) hs))

private theorem simdLoadRegs_mem (sz : SimdMemSize) (m : Memory)
    (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State) :
    (simdLoadRegs sz m k vt ea s).mem = s.mem := by
  induction k generalizing vt ea s with
  | zero => rfl
  | succ k ih =>
    simp only [simdLoadRegs]
    rw [ih]; rfl

private theorem applySimdResult_mem (s : State) (rd : VReg) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).mem = s.mem := by
  cases r <;> rfl

private theorem applySimdSatResult_mem (s : State) (rd : VReg) (r : Except String (BitVec 128))
    (fl : Option (BitVec 32)) :
    (applySimdSatResult s rd r fl).mem = s.mem := by
  cases r <;> cases fl <;> rfl

private theorem writeReg_mem (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  cases w <;> rfl

private theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := rfl

private theorem mem_eq_ite {c : Prop} [Decidable c] {t e : State} {m : Memory}
    (ht : t.mem = m) (he : e.mem = m) : (if c then t else e).mem = m := by
  split <;> assumption

private theorem mem_eq_advancePC {t : State} {m : Memory} (h : t.mem = m) :
    t.advancePC.mem = m := h

private theorem mem_eq_setPC {t : State} {p : BitVec 64} {m : Memory} (h : t.mem = m) :
    (t.setPC p).mem = m := h

private theorem mem_eq_setPState {t : State} {ps : PState} {m : Memory} (h : t.mem = m) :
    (t.setPState ps).mem = m := h

private theorem mem_eq_setStatus {t : State} {st : ExecStatus} {m : Memory} (h : t.mem = m) :
    (t.setStatus st).mem = m := h

private theorem mem_eq_setDit {t : State} {d : Bool} {m : Memory} (h : t.mem = m) :
    (t.setDit d).mem = m := h

private theorem mem_eq_setFpsr {t : State} {f : BitVec 32} {m : Memory} (h : t.mem = m) :
    (t.setFpsr f).mem = m := h

private theorem mem_eq_orFpsr {t : State} {f : BitVec 32} {m : Memory} (h : t.mem = m) :
    (t.orFpsr f).mem = m := h

private theorem mem_eq_writeReg {t : State} {w : RegWidth} {r : Reg} {v : BitVec 64} {m : Memory}
    (h : t.mem = m) : (t.writeReg w r v).mem = m := by
  rw [writeReg_mem, h]

private theorem mem_eq_writeReg64 {t : State} {r : Reg} {v : BitVec 64} {m : Memory}
    (h : t.mem = m) : (t.writeReg64 r v).mem = m := h

private theorem mem_eq_writeReg32 {t : State} {r : Reg} {v : BitVec 32} {m : Memory}
    (h : t.mem = m) : (t.writeReg32 r v).mem = m := h

private theorem mem_eq_writeVReg128 {t : State} {r : VReg} {v : BitVec 128} {m : Memory}
    (h : t.mem = m) : (t.writeVReg128 r v).mem = m := h

private theorem mem_eq_writeVReg64 {t : State} {r : VReg} {v : BitVec 64} {m : Memory}
    (h : t.mem = m) : (t.writeVReg64 r v).mem = m := h

private theorem mem_eq_writeVReg32 {t : State} {r : VReg} {v : BitVec 32} {m : Memory}
    (h : t.mem = m) : (t.writeVReg32 r v).mem = m := h

private theorem mem_eq_applySimdResult {t : State} {rd : VReg} {r : Except String (BitVec 128)}
    {m : Memory} (h : t.mem = m) : (applySimdResult t rd r).mem = m := by
  rw [applySimdResult_mem, h]

private theorem mem_eq_applySimdSatResult {t : State} {rd : VReg} {r : Except String (BitVec 128)}
    {fl : Option (BitVec 32)} {m : Memory} (h : t.mem = m) :
    (applySimdSatResult t rd r fl).mem = m := by
  rw [applySimdSatResult_mem, h]

private theorem not_inSpan_of_mem {effs : List Effect} {ea a : BitVec 64} {n : Nat}
    (hnot : ¬ InWriteFootprint effs a) (hmem : Effect.memWrite ea n ∈ effs) :
    ¬ InSpan ea n a :=
  fun hs => hnot ⟨ea, n, hmem, hs⟩

/-! ## 3. System-Register, Conditional-Branch, & Vector-FP Alignment -/

private theorem pstateBits_shift28 (ps : PState) :
    pstateBits ps <<< 28 =
      ((if ps.n then 1#64 <<< 31 else 0#64) |||
       (if ps.z then 1#64 <<< 30 else 0#64) |||
       (if ps.c then 1#64 <<< 29 else 0#64) |||
       (if ps.v then 1#64 <<< 28 else 0#64)) := by
  rcases ps with ⟨n, z, c, v⟩
  cases n <;> cases z <;> cases c <;> cases v <;> decide

/-- Every non-faulting `MRS` (`sysReg true sysreg rt`) in `execInstPure` is modeled by
    `sysRegReadVal?` with the exact value written to `rt` (even when `rt = .xzr`). -/
theorem sysRegReadVal?_sound (s : State) (sysreg : BitVec 15) (rt : Reg)
    (hrun : (execInstPure (.sysReg true sysreg rt) s).status = .Running) :
    ∃ v, sysRegReadVal? s sysreg = some v ∧
      execInstPure (.sysReg true sysreg rt) s = (s.writeReg64 rt v).advancePC := by
  simp only [execInstPure, ↓reduceIte] at hrun ⊢
  by_cases h1 : sysreg = 0x5e82#15
  · subst h1; exact ⟨s.tpidrEl0, rfl, by simp⟩
  by_cases h2 : sysreg = 0x5a10#15
  · subst h2
    refine ⟨pstateBits s.pstate <<< 28, rfl, ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte, pstateBits_shift28]
    rfl
  by_cases h3 : sysreg = 0x5a20#15
  · subst h3; exact ⟨0#64, rfl, by simp⟩
  by_cases h4 : sysreg = 0x5a21#15
  · subst h4; exact ⟨s.fpsr.zeroExtend 64, rfl, by simp⟩
  by_cases h5 : sysreg = 0x5807#15
  · subst h5; exact ⟨4#64, rfl, by simp⟩
  by_cases h6 : sysreg = 0x5a15#15
  · subst h6; exact ⟨if s.dit then 1#64 <<< 24 else 0#64, rfl, by simp⟩
  · simp [h1, h2, h3, h4, h5, h6] at hrun

/-- Every non-faulting `MSR` (`sysReg false sysreg rt`) in `execInstPure` satisfies
    `sysRegWriteKnown sysreg = true`. -/
theorem sysRegWriteKnown_sound (s : State) (sysreg : BitVec 15) (rt : Reg)
    (hrun : (execInstPure (.sysReg false sysreg rt) s).status = .Running) :
    sysRegWriteKnown sysreg = true := by
  simp only [execInstPure, Bool.false_eq_true, ↓reduceIte] at hrun
  by_cases h1 : sysreg = 0x5e82#15; · subst h1; rfl
  by_cases h2 : sysreg = 0x5a10#15; · subst h2; rfl
  by_cases h3 : sysreg = 0x5a20#15; · subst h3; rfl
  by_cases h4 : sysreg = 0x5a21#15; · subst h4; rfl
  by_cases h5 : sysreg = 0x5807#15; · subst h5; simp at hrun
  by_cases h6 : sysreg = 0x5a15#15; · subst h6; rfl
  simp [h1, h2, h3, h4, h5, h6] at hrun

/-- `B.<cond>` emits the exact `Effect.branch taken` bit driving `execInstPure`. -/
theorem bCond_branch_sound (s s' : State) (cond : CondCode) (offset : BitVec 64) :
    ∃ taken, instEffectsBase s s' (.bCond cond offset) = [.branch taken] ∧
      (execInstPure (.bCond cond offset) s).pc = if taken then s.pc + offset else s.pc + 4#64 := by
  refine ⟨ConditionHolds cond s.pstate, rfl, ?_⟩
  simp only [execInstPure]
  cases ConditionHolds cond s.pstate <;> rfl

/-- `CBZ`/`CBNZ` emits the exact `Effect.branch taken` bit driving `execInstPure`. -/
theorem cbz_branch_sound (s s' : State) (w : RegWidth) (isNonZero : Bool) (rt : Reg)
    (offset : BitVec 64) :
    ∃ taken, instEffectsBase s s' (.cbz w isNonZero rt offset) = [.branch taken] ∧
      (execInstPure (.cbz w isNonZero rt offset) s).pc =
        if taken then s.pc + offset else s.pc + 4#64 := by
  refine ⟨if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64, rfl, ?_⟩
  simp only [execInstPure]
  cases (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) <;> rfl

/-- `TBZ`/`TBNZ` emits the exact `Effect.branch taken` bit driving `execInstPure`. -/
theorem tbz_branch_sound (s s' : State) (w : RegWidth) (isNonZero : Bool) (rt : Reg)
    (bitPos : Nat) (offset : BitVec 64) :
    ∃ taken, instEffectsBase s s' (.tbz w isNonZero rt bitPos offset) = [.branch taken] ∧
      (execInstPure (.tbz w isNonZero rt bitPos offset) s).pc =
        if taken then s.pc + offset else s.pc + 4#64 := by
  refine ⟨(s.readReg64 rt).getLsbD bitPos == isNonZero, rfl, ?_⟩
  simp only [execInstPure]
  cases ((s.readReg64 rt).getLsbD bitPos == isNonZero) <;> rfl

/-- Every vector-FP `simdThreeSame` encoding (`opcode[4:3] = 11`, including `FADD`, `FMUL`, `FDIV`,
    `FMLA`, `FRECPS`, `FRSQRTS`) fails closed to `OpTiming.varTime`. -/
theorem simdThreeSame_fp_is_varTime :
    ∀ (q u : Bool) (size : BitVec 2) (opc : BitVec 5),
      (AsmCore.simdThreeSameFpMnemonic u size opc).isSome = true →
      simdThreeSameOpTiming q u size opc = .varTime := by
  decide

/-- Every vector-FP `simdTwoRegMisc` encoding (including `FCM*`, `FCVT*`, `FRINT*`, `SCVTF`,
    `UCVTF`, `FRECPE`, `FRSQRTE`, `FSQRT`) fails closed to `OpTiming.varTime`. -/
theorem simdTwoRegMisc_fp_is_varTime :
    ∀ (q u : Bool) (size : BitVec 2) (opc : BitVec 5),
      (AsmCore.simdTwoRegMiscFpMnemonic u size opc).isSome = true →
      simdTwoRegMiscOpTiming q u size opc = .varTime := by
  decide

/-- Every `simdThreeSame` encoding with `opc ≥ 24` (`11xxx`) fails closed to `.varTime`. -/
theorem simdThreeSame_hi_is_varTime :
    ∀ (q u : Bool) (size : BitVec 2) (opc : BitVec 5),
      opc.toNat ≥ 24 → simdThreeSameOpTiming q u size opc = .varTime := by
  decide

/-! ## 4. Full-ISA Write-Footprint Completeness -/

private theorem execStp_write_outside (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode)
    (s s' : State) (a : BitVec 64)
    (hnot : ¬ InWriteFootprint (instEffectsBase s s' (.stp w rt1 rt2 addr)) a) :
    (execStp w rt1 rt2 addr s).mem.cells a = s.mem.cells a := by
  simp only [instEffectsBase, pairMemWidth, Bool.false_eq_true, ↓reduceIte] at hnot
  dsimp only [execStp]
  cases hsp : checkAddrSPAligned s addr <;> simp only [hsp, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at hnot ⊢
  · rfl
  · cases w <;> simp only [MemWidth.bytes] at hnot ⊢ <;>
    ( cases hcw : (s.mem.canWrite (evalAddrMode s addr).1 _ &&
          s.mem.canWrite ((evalAddrMode s addr).1 + _) _)
      · rfl
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
        have h1 := not_inSpan_of_mem hnot (List.Mem.head _)
        have h2 := not_inSpan_of_mem hnot (List.Mem.tail _ (List.Mem.head _))
        cases (evalAddrMode s addr).2 with
        | none =>
          simp only [CpuState.advancePC, CpuState.setMem]
          rw [writeSized_cells_outside _ _ _ _ _ h2, writeSized_cells_outside _ _ _ _ _ h1]
        | some p =>
          simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem]
          rw [writeSized_cells_outside _ _ _ _ _ h2, writeSized_cells_outside _ _ _ _ _ h1] )

private theorem st1SinglePost_write_outside (q : Bool) (rm : BitVec 5) (opcode : BitVec 3)
    (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) (s s' : State) (a : BitVec 64)
    (hnot : ¬ InWriteFootprint (instEffectsBase s s' (.st1SinglePost q rm opcode sBit size rn vt)) a) :
    (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s).mem.cells a = s.mem.cells a := by
  dsimp only [instEffectsBase, validSimdLdSt1Single, simdSingleWidth] at hnot
  dsimp only [execInstPure]
  cases hv : (opcode == 0b000#3 || (opcode == 0b010#3 && size.extractLsb' 0 1 == 0#1) ||
      (opcode == 0b100#3 && (size == 0b00#2 || (size == 0b01#2 && !sBit))))
  · rfl
  · cases hsp : checkRegSPAligned s rn
    · rfl
    · simp only [hv, hsp, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
      cases ho0 : opcode.extractLsb' 1 2 == 0#2
      · cases ho1 : opcode.extractLsb' 1 2 == 1#2
        · cases hs0 : size.extractLsb' 0 1 == 0#1
          · simp only [ho0, ho1, hs0, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes] at hnot ⊢
            cases hcw : s.mem.canWrite (s.readReg64 rn) 8
            · rfl
            · simp only [hcw, ↓reduceIte] at hnot
              exact write64_cells_outside _ _ _ _ (not_inSpan_of_mem hnot (List.Mem.head _))
          · simp only [ho0, ho1, hs0, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes] at hnot ⊢
            cases hcw : s.mem.canWrite (s.readReg64 rn) 4
            · rfl
            · simp only [hcw, ↓reduceIte] at hnot
              exact write32_cells_outside _ _ _ _ (not_inSpan_of_mem hnot (List.Mem.head _))
        · simp only [ho0, ho1, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes] at hnot ⊢
          cases hcw : s.mem.canWrite (s.readReg64 rn) 2
          · rfl
          · simp only [hcw, ↓reduceIte] at hnot
            exact write16_cells_outside _ _ _ _ (not_inSpan_of_mem hnot (List.Mem.head _))
      · simp only [ho0, ↓reduceIte, MemWidth.bytes] at hnot ⊢
        cases hcw : s.mem.canWrite (s.readReg64 rn) 1
        · rfl
        · simp only [hcw, ↓reduceIte] at hnot
          exact write8_cells_ne _ _ _ _ (ne_base_of_not_inSpan (by decide)
            (not_inSpan_of_mem hnot (List.Mem.head _)))

private theorem simdLdStSingle_write_outside (isLoad q postIdx : Bool) (selem : Nat)
    (rm : BitVec 5) (scale : BitVec 2) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg)
    (s s' : State) (a : BitVec 64)
    (hnot : ¬ InWriteFootprint (instEffectsBase s s'
      (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)) a) :
    (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s).mem.cells a =
      s.mem.cells a := by
  dsimp only [instEffectsBase] at hnot
  dsimp only [execInstPure]
  cases hv : validSimdLdStSingle scale sBit size
  · rfl
  · cases hsel : (selem == 2 || selem == 3 || selem == 4)
    · rfl
    · cases hsp : checkRegSPAligned s rn
      · rfl
      · cases isLoad
        · cases hcw : s.mem.canWrite (s.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes)
          · rfl
          · simp only [hv, hsel, hsp, hcw, Bool.not_true, Bool.or_false, Bool.false_eq_true,
              ↓reduceIte] at hnot
            simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
              CpuState.advancePC, CpuState.writeReg64, CpuState.setMem]
            have hs := not_inSpan_of_mem hnot (List.Mem.head _)
            have hsel' : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hsel
              rcases hsel with (h | h) | h <;> simp [h]
            rcases hsel' with rfl | rfl | rfl
            · cases postIdx <;>
                (simp only [show ¬((2 : Nat) ≥ 4) by omega, show ¬((2 : Nat) ≥ 3) by omega,
                   Bool.false_eq_true, ↓reduceIte]
                 rw [writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_shift (by omega) x)),
                     writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_mono (by omega) x))])
            · cases postIdx <;>
                (simp only [show ¬((3 : Nat) ≥ 4) by omega, show (3 : Nat) ≥ 3 by omega,
                   Bool.false_eq_true, ↓reduceIte]
                 rw [writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_shift2 (by omega) x)),
                     writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_shift (by omega) x)),
                     writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_mono (by omega) x))])
            · cases postIdx <;>
                (simp only [show (4 : Nat) ≥ 4 by omega, show (4 : Nat) ≥ 3 by omega,
                   Bool.false_eq_true, ↓reduceIte]
                 rw [writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_shift3 (by omega) x)),
                     writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_shift2 (by omega) x)),
                     writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_shift (by omega) x)),
                     writeSized_cells_outside _ _ _ _ _ (fun x => hs (inSpan_mono (by omega) x))])
        · simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · cases postIdx <;>
              (simp only [Bool.false_eq_true, ↓reduceIte, CpuState.advancePC, CpuState.writeReg64];
               split <;> split <;> rfl)

private theorem writeMemElem_cells_outside (m : Memory) (msz : SveElemSize) (ea a : BitVec 64)
    (v : BitVec 64) (h : ¬ InSpan ea msz.bytes a) :
    (Sve.writeMemElem m msz ea v).cells a = m.cells a := by
  cases msz with
  | B8 => exact write8_cells_ne _ _ _ _ (ne_base_of_not_inSpan (by decide) h)
  | H16 => exact write16_cells_outside _ _ _ _ h
  | S32 => exact write32_cells_outside _ _ _ _ h
  | D64 => exact write64_cells_outside _ _ _ _ h

private theorem writeMemZ_go_cells_outside (zVal : BitVec 2048) (base a : BitVec 64) :
    ∀ rem i (m : Memory), ¬ InSpan base (i + rem) a →
      (Sve.writeMemZ.go zVal rem i (base + BitVec.ofNat 64 i) m).cells a = m.cells a
  | 0, _, _, _ => rfl
  | k + 1, i, m, h => by
    unfold Sve.writeMemZ.go; dsimp only
    have hstep : base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hstep]
    rw [writeMemZ_go_cells_outside zVal base a k (i + 1) _ (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)]
    exact write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := i) (by omega) h)

private theorem writeMemZ_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 2048)
    (n : Nat) (h : ¬ InSpan ea n a) :
    (Sve.writeMemZ m ea v n).cells a = m.cells a := by
  unfold Sve.writeMemZ
  have h0 : ea = ea + BitVec.ofNat 64 0 := by simp
  rw [h0]
  exact writeMemZ_go_cells_outside v ea a n 0 m (by simpa using h)

private theorem writeMemP_go_cells_outside (pVal : BitVec 256) (base a : BitVec 64) :
    ∀ rem i (m : Memory), ¬ InSpan base (i + rem) a →
      (Sve.writeMemP.go pVal rem i (base + BitVec.ofNat 64 i) m).cells a = m.cells a
  | 0, _, _, _ => rfl
  | k + 1, i, m, h => by
    unfold Sve.writeMemP.go; dsimp only
    have hstep : base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hstep]
    rw [writeMemP_go_cells_outside pVal base a k (i + 1) _ (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)]
    exact write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := i) (by omega) h)

private theorem writeMemP_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 256)
    (n : Nat) (h : ¬ InSpan ea n a) :
    (Sve.writeMemP m ea v n).cells a = m.cells a := by
  unfold Sve.writeMemP
  have h0 : ea = ea + BitVec.ofNat 64 0 := by simp
  rw [h0]
  exact writeMemP_go_cells_outside v ea a n 0 m (by simpa using h)

private theorem execSt1_go_cells_outside (es msz : SveElemSize) (pgVal : BitVec 256)
    (srcVal : BitVec 2048) (base a : BitVec 64) :
    ∀ rem e (m m' : Memory),
      ¬ InSpan base ((e + rem) * msz.bytes) a →
      Sve.execSt1.go es msz pgVal srcVal (BitVec.ofNat 64 msz.bytes)
        rem e (base + BitVec.ofNat 64 (e * msz.bytes)) m = some m' →
      m'.cells a = m.cells a
  | 0, _, m, m', _, hgo => by
    unfold Sve.execSt1.go at hgo; cases hgo; rfl
  | k + 1, e, m, m', h, hgo => by
    unfold Sve.execSt1.go at hgo; dsimp only at hgo
    have hstep : base + BitVec.ofNat 64 (e * msz.bytes) + BitVec.ofNat 64 msz.bytes =
        base + BitVec.ofNat 64 ((e + 1) * msz.bytes) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul]
    have hnext : ¬ InSpan base ((e + 1 + k) * msz.bytes) a := by
      have : e + 1 + k = e + (k + 1) := by omega
      rwa [this]
    split at hgo
    · split at hgo
      · cases hgo
      · rw [hstep] at hgo
        have ih := execSt1_go_cells_outside es msz pgVal srcVal base a k (e + 1) _ m' hnext hgo
        rw [ih]
        apply writeMemElem_cells_outside
        intro hs
        apply h
        exact inSpan_shift (off := e * msz.bytes) (by
          have : e * msz.bytes + msz.bytes = (e + 1) * msz.bytes := by rw [Nat.add_mul, Nat.one_mul]
          have : (e + 1) * msz.bytes ≤ (e + (k + 1)) * msz.bytes :=
            Nat.mul_le_mul_right _ (by omega)
          omega) hs
    · rw [hstep] at hgo
      exact execSt1_go_cells_outside es msz pgVal srcVal base a k (e + 1) m m' hnext hgo

private theorem execStN_goReg_cells_outside (nreg : Nat) (es : SveElemSize) (zt : BitVec 5)
    (s : State) (pgVal : BitVec 256) (base a : BitVec 64) (e : Nat) :
    ∀ remR r (m m' : Memory) (nextAddr : BitVec 64),
      ¬ InSpan base ((e * nreg + (r + remR)) * es.bytes) a →
      Sve.execStN.goReg es zt s pgVal (BitVec.ofNat 64 es.bytes)
        remR r e (base + BitVec.ofNat 64 ((e * nreg + r) * es.bytes)) m = some (m', nextAddr) →
      nextAddr = base + BitVec.ofNat 64 ((e * nreg + (r + remR)) * es.bytes) ∧
      m'.cells a = m.cells a
  | 0, r, m, m', nextAddr, _, hgo => by
    unfold Sve.execStN.goReg at hgo; cases hgo; exact ⟨rfl, rfl⟩
  | k + 1, r, m, m', nextAddr, h, hgo => by
    unfold Sve.execStN.goReg at hgo; dsimp only at hgo
    have hstep : base + BitVec.ofNat 64 ((e * nreg + r) * es.bytes) + BitVec.ofNat 64 es.bytes =
        base + BitVec.ofNat 64 ((e * nreg + (r + 1)) * es.bytes) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hnext : ¬ InSpan base ((e * nreg + (r + 1 + k)) * es.bytes) a := by
      have : r + 1 + k = r + (k + 1) := by omega
      rwa [this]
    split at hgo
    · split at hgo
      · cases hgo
      · rw [hstep] at hgo
        have ⟨haddr, hcells⟩ :=
          execStN_goReg_cells_outside nreg es zt s pgVal base a e k (r + 1) _ m' nextAddr hnext hgo
        refine ⟨?_, ?_⟩
        · have : r + 1 + k = r + (k + 1) := by omega
          rwa [← this]
        · rw [hcells]
          apply writeMemElem_cells_outside
          intro hs; apply h
          exact inSpan_shift (off := (e * nreg + r) * es.bytes) (by
            have h1 : (e * nreg + r) * es.bytes + es.bytes = (e * nreg + r + 1) * es.bytes := by
              simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            have h2 : (e * nreg + r + 1) * es.bytes ≤ (e * nreg + (r + (k + 1))) * es.bytes :=
              Nat.mul_le_mul_right _ (by omega)
            omega) hs
    · rw [hstep] at hgo
      have ⟨haddr, hcells⟩ :=
        execStN_goReg_cells_outside nreg es zt s pgVal base a e k (r + 1) m m' nextAddr hnext hgo
      refine ⟨?_, hcells⟩
      have : r + 1 + k = r + (k + 1) := by omega
      rwa [← this]

private theorem execStN_goLane_cells_outside (nreg : Nat) (es : SveElemSize) (zt : BitVec 5)
    (s : State) (pgVal : BitVec 256) (base a : BitVec 64) :
    ∀ remE e (m m' : Memory),
      ¬ InSpan base (((e + remE) * nreg) * es.bytes) a →
      Sve.execStN.goLane nreg es zt s pgVal (BitVec.ofNat 64 es.bytes)
        remE e (base + BitVec.ofNat 64 ((e * nreg) * es.bytes)) m = some m' →
      m'.cells a = m.cells a
  | 0, _, m, m', _, hgo => by
    unfold Sve.execStN.goLane at hgo; cases hgo; rfl
  | k + 1, e, m, m', h, hgo => by
    unfold Sve.execStN.goLane at hgo
    have hcur : base + BitVec.ofNat 64 ((e * nreg) * es.bytes) =
        base + BitVec.ofNat 64 ((e * nreg + 0) * es.bytes) := by simp
    cases hreg : Sve.execStN.goReg es zt s pgVal (BitVec.ofNat 64 es.bytes)
        nreg 0 e (base + BitVec.ofNat 64 ((e * nreg) * es.bytes)) m with
    | none => simp [hreg] at hgo
    | some p =>
      rcases p with ⟨m₁, nextAddr⟩
      simp only [hreg] at hgo
      rw [hcur] at hreg
      have hsub : ¬ InSpan base ((e * nreg + (0 + nreg)) * es.bytes) a := by
        intro hs; apply h
        have hle : (e * nreg + (0 + nreg)) * es.bytes ≤ ((e + (k + 1)) * nreg) * es.bytes := by
          apply Nat.mul_le_mul_right
          have : e * nreg + (0 + nreg) = (e + 1) * nreg := by
            rw [Nat.zero_add, Nat.add_mul, Nat.one_mul]
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega)
        exact inSpan_mono hle hs
      have ⟨haddr, hcells₁⟩ :=
        execStN_goReg_cells_outside nreg es zt s pgVal base a e nreg 0 m m₁ nextAddr hsub hreg
      have haddr' : nextAddr = base + BitVec.ofNat 64 (((e + 1) * nreg) * es.bytes) := by
        rw [haddr]; congr 3; rw [Nat.zero_add, Nat.add_mul, Nat.one_mul]
      rw [haddr'] at hgo
      have hnext : ¬ InSpan base (((e + 1 + k) * nreg) * es.bytes) a := by
        have : e + 1 + k = e + (k + 1) := by omega
        rwa [this]
      rw [execStN_goLane_cells_outside nreg es zt s pgVal base a k (e + 1) m₁ m' hnext hgo, hcells₁]

private theorem goScatterSV_cells_outside (msz : SveElemSize) (offSigned offIs64 : Bool)
    (es : SveElemSize) (pgVal : BitVec 256) (base : BitVec 64) (zmVal ztVal : BitVec 2048)
    (scale : Nat) (a : BitVec 64) :
    ∀ rem e (m m' : Memory),
      (∀ e', e ≤ e' → e' < e + rem → Sve.activePredElem pgVal e' es.bytes = true →
        let rawOff := Sve.getZLane64 zmVal e' es.bits
        let extOff := if offIs64 then rawOff
          else if offSigned then (rawOff.truncate 32).signExtend 64
          else (rawOff.truncate 32).zeroExtend 64
        ¬ InSpan (base + (extOff <<< scale)) msz.bytes a) →
      Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale
        rem e m = .ok m' →
      m'.cells a = m.cells a
  | 0, _, m, m', _, hgo => by
    unfold Sve.execMemOrCtrl?.goScatterSV at hgo; cases hgo; rfl
  | k + 1, e, m, m', hall, hgo => by
    unfold Sve.execMemOrCtrl?.goScatterSV at hgo; dsimp only at hgo
    have hrest : ∀ e', e + 1 ≤ e' → e' < e + 1 + k → Sve.activePredElem pgVal e' es.bytes = true →
        let rawOff := Sve.getZLane64 zmVal e' es.bits
        let extOff := if offIs64 then rawOff
          else if offSigned then (rawOff.truncate 32).signExtend 64
          else (rawOff.truncate 32).zeroExtend 64
        ¬ InSpan (base + (extOff <<< scale)) msz.bytes a :=
      fun e' h1 h2 ha => hall e' (by omega) (by omega) ha
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte] at hgo
      generalize haddr : (base + (if offIs64 = true then Sve.getZLane64 zmVal e es.bits
        else if offSigned = true then (Sve.getZLane64 zmVal e es.bits).truncate 32 |>.signExtend 64
        else (Sve.getZLane64 zmVal e es.bits).truncate 32 |>.zeroExtend 64) <<< scale) = addr at hgo
      cases hcw : m.canWrite addr msz.bytes
      · simp only [hcw, Bool.not_false, ↓reduceIte] at hgo; cases hgo
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
        rw [goScatterSV_cells_outside msz offSigned offIs64 es pgVal base zmVal ztVal scale a
              k (e + 1) _ m' hrest hgo]
        apply writeMemElem_cells_outside
        rw [← haddr]
        exact hall e (by omega) (by omega) hact
    · simp only [hact] at hgo
      exact goScatterSV_cells_outside msz offSigned offIs64 es pgVal base zmVal ztVal scale a
        k (e + 1) m m' hrest hgo

private theorem goScatterVI_cells_outside (is64 : Bool) (msz es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff a : BitVec 64) :
    ∀ rem e (m m' : Memory),
      (∀ e', e ≤ e' → e' < e + rem → Sve.activePredElem pgVal e' es.bytes = true →
        let laneBase : BitVec 64 :=
          if is64 then Sve.getZLane64 znVal e' 64
          else (Sve.getZLane64 znVal e' 32).truncate 32 |>.zeroExtend 64
        ¬ InSpan (laneBase + immOff) msz.bytes a) →
      Sve.execMemOrCtrl?.goScatterVI is64 msz es pgVal znVal ztVal immOff rem e m = .ok m' →
      m'.cells a = m.cells a
  | 0, _, m, m', _, hgo => by
    unfold Sve.execMemOrCtrl?.goScatterVI at hgo; cases hgo; rfl
  | k + 1, e, m, m', hall, hgo => by
    unfold Sve.execMemOrCtrl?.goScatterVI at hgo; dsimp only at hgo
    have hrest : ∀ e', e + 1 ≤ e' → e' < e + 1 + k → Sve.activePredElem pgVal e' es.bytes = true →
        let laneBase : BitVec 64 :=
          if is64 then Sve.getZLane64 znVal e' 64
          else (Sve.getZLane64 znVal e' 32).truncate 32 |>.zeroExtend 64
        ¬ InSpan (laneBase + immOff) msz.bytes a :=
      fun e' h1 h2 ha => hall e' (by omega) (by omega) ha
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte] at hgo
      generalize haddr : ((if is64 = true then Sve.getZLane64 znVal e 64
        else (Sve.getZLane64 znVal e 32).truncate 32 |>.zeroExtend 64) + immOff) = addr at hgo
      cases hcw : m.canWrite addr msz.bytes
      · simp only [hcw, Bool.not_false, ↓reduceIte] at hgo; cases hgo
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
        rw [goScatterVI_cells_outside is64 msz es pgVal znVal ztVal immOff a
              k (e + 1) _ m' hrest hgo]
        apply writeMemElem_cells_outside
        rw [← haddr]
        exact hall e (by omega) (by omega) hact
    · simp only [hact] at hgo
      exact goScatterVI_cells_outside is64 msz es pgVal znVal ztVal immOff a
        k (e + 1) m m' hrest hgo

private theorem sve_execLdN_goRegs_mem (zt : BitVec 5) (loadOne : Nat → Option (BitVec 2048)) :
    ∀ rem r (cur s' : State), Sve.execLdN.goRegs zt loadOne rem r cur = some s' →
      s'.mem = cur.mem
  | 0, _, cur, s', h => by unfold Sve.execLdN.goRegs at h; cases h; rfl
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOne r with
    | none => simp [hl] at h
    | some z =>
      simp only [hl] at h
      have ih := sve_execLdN_goRegs_mem zt loadOne k (r + 1) _ s' h
      simpa [CpuState.writeZReg] using ih

private theorem sve_execArith?_mem (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') : s'.mem = s.mem := by
  cases op <;> simp only [Sve.execArith?] at h <;>
    (try cases h) <;>
    (try rfl) <;>
    (repeat (first | split at h | cases h | rfl))

private theorem sve_execFp?_mem (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') : s'.mem = s.mem := by
  cases op <;> simp only [Sve.execFp?] at h <;>
    (try cases h) <;>
    (try rfl) <;>
    (repeat (first | split at h | cases h | rfl))

private theorem sve_write_footprint (op : SveInstr) (s s' : State) (a : BitVec 64)
    (hnot : ¬ InWriteFootprint (instEffectsBase s s' (.sve op)) a) :
    (execSveInst op s).mem.cells a = s.mem.cells a := by
  unfold execSveInst
  cases hmc : Sve.execMemOrCtrl? op s with
  | none =>
    cases ha : Sve.execArith? op s with
    | some st => exact congrArg (fun m => m.cells a) (sve_execArith?_mem op s st ha)
    | none =>
      cases hf : Sve.execFp? op s with
      | some st => exact congrArg (fun m => m.cells a) (sve_execFp?_mem op s st hf)
      | none => rfl
  | some st =>
    dsimp only
    cases op with
    | strZ zt rn imm9 =>
      dsimp only [instEffectsBase] at hnot
      have hs := not_inSpan_of_mem hnot (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · split at hmc
        · cases hmc; rfl
        · cases hmc; exact writeMemZ_cells_outside _ _ _ _ _ hs
    | strP pt rn imm9 =>
      dsimp only [instEffectsBase] at hnot
      have hs := not_inSpan_of_mem hnot (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · split at hmc
        · cases hmc; rfl
        · cases hmc; exact writeMemP_cells_outside _ _ _ _ _ hs
    | st1Imm _ es msz pg rn zt imm4 =>
      dsimp only [instEffectsBase] at hnot
      have hs := not_inSpan_of_mem hnot (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · unfold Sve.execSt1 at hmc; dsimp only at hmc
        have h0 : s.readReg64 (Reg.fromSPBits rn) +
            imm4.signExtend 64 * BitVec.ofNat 64 (es.lanes s.sve.vlBytes * msz.bytes) =
            s.readReg64 (Reg.fromSPBits rn) +
            imm4.signExtend 64 * BitVec.ofNat 64 (es.lanes s.sve.vlBytes * msz.bytes) +
            BitVec.ofNat 64 (0 * msz.bytes) := by simp
        split at hmc
        · cases hmc; rfl
        · next m' hgo =>
          cases hmc
          rw [h0] at hgo
          exact execSt1_go_cells_outside es msz _ _ _ a _ 0 s.mem m' (by simpa using hs) hgo
    | st1Reg _ es msz pg rn rm zt =>
      dsimp only [instEffectsBase] at hnot
      have hs := not_inSpan_of_mem hnot (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · unfold Sve.execSt1 at hmc; dsimp only at hmc
        have h0 : s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< msz.shift) =
            s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< msz.shift) +
            BitVec.ofNat 64 (0 * msz.bytes) := by simp
        split at hmc
        · cases hmc; rfl
        · next m' hgo =>
          cases hmc
          rw [h0] at hgo
          exact execSt1_go_cells_outside es msz _ _ _ a _ 0 s.mem m' (by simpa using hs) hgo
    | stNImm nreg es pg rn zt imm4 =>
      dsimp only [instEffectsBase] at hnot
      have hs := not_inSpan_of_mem hnot (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · unfold Sve.execStN at hmc; dsimp only at hmc
        have h0 : s.readReg64 (Reg.fromSPBits rn) +
            imm4.signExtend 64 * BitVec.ofNat 64 (nreg * s.sve.vlBytes) =
            s.readReg64 (Reg.fromSPBits rn) +
            imm4.signExtend 64 * BitVec.ofNat 64 (nreg * s.sve.vlBytes) +
            BitVec.ofNat 64 ((0 * nreg) * es.bytes) := by simp
        split at hmc
        · cases hmc; rfl
        · next m' hgo =>
          cases hmc
          rw [h0] at hgo
          have hbound : ¬ InSpan (s.readReg64 (Reg.fromSPBits rn) +
              imm4.signExtend 64 * BitVec.ofNat 64 (nreg * s.sve.vlBytes))
              (((0 + es.lanes s.sve.vlBytes) * nreg) * es.bytes) a := by
            intro hin; apply hs
            have hdiv : es.lanes s.sve.vlBytes * es.bytes ≤ s.sve.vlBytes :=
              Nat.div_mul_le_self s.sve.vlBytes es.bytes
            have hle : ((0 + es.lanes s.sve.vlBytes) * nreg) * es.bytes ≤ nreg * s.sve.vlBytes := by
              calc ((0 + es.lanes s.sve.vlBytes) * nreg) * es.bytes
                  = nreg * (es.lanes s.sve.vlBytes * es.bytes) := by
                      rw [Nat.zero_add, Nat.mul_comm (es.lanes _), Nat.mul_assoc]
                _ ≤ nreg * s.sve.vlBytes := Nat.mul_le_mul_left nreg hdiv
            exact inSpan_mono hle hin
          exact execStN_goLane_cells_outside nreg es zt s _ _ a _ 0 s.mem m' hbound hgo
    | stNReg nreg es pg rn rm zt =>
      dsimp only [instEffectsBase] at hnot
      have hs := not_inSpan_of_mem hnot (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · unfold Sve.execStN at hmc; dsimp only at hmc
        have h0 : s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< es.shift) =
            s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< es.shift) +
            BitVec.ofNat 64 ((0 * nreg) * es.bytes) := by simp
        split at hmc
        · cases hmc; rfl
        · next m' hgo =>
          cases hmc
          rw [h0] at hgo
          have hbound : ¬ InSpan (s.readReg64 (Reg.fromSPBits rn) +
              (s.readReg64 (Reg.fromZRBits rm) <<< es.shift))
              (((0 + es.lanes s.sve.vlBytes) * nreg) * es.bytes) a := by
            intro hin; apply hs
            have hdiv : es.lanes s.sve.vlBytes * es.bytes ≤ s.sve.vlBytes :=
              Nat.div_mul_le_self s.sve.vlBytes es.bytes
            have hle : ((0 + es.lanes s.sve.vlBytes) * nreg) * es.bytes ≤ nreg * s.sve.vlBytes := by
              calc ((0 + es.lanes s.sve.vlBytes) * nreg) * es.bytes
                  = nreg * (es.lanes s.sve.vlBytes * es.bytes) := by
                      rw [Nat.zero_add, Nat.mul_comm (es.lanes _), Nat.mul_assoc]
                _ ≤ nreg * s.sve.vlBytes := Nat.mul_le_mul_left nreg hdiv
            exact inSpan_mono hle hin
          exact execStN_goLane_cells_outside nreg es zt s _ _ a _ 0 s.mem m' hbound hgo
    | st1ScatterScalarVec is64 msz scaled offSigned offIs64 pg rn zm zt =>
      dsimp only [instEffectsBase] at hnot
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · split at hmc
        · cases hmc; rfl
        · next m' hgo =>
          cases hmc
          apply goScatterSV_cells_outside msz offSigned offIs64 _ _ _ _ _ _ a _ 0 s.mem m' _ hgo
          intro e' _ hlt hact
          apply not_inSpan_of_mem hnot
          refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨e', List.mem_range.mpr (by omega), ?_⟩)
          simp [hact]
    | st1ScatterVecImm is64 msz pg zn zt imm5 =>
      dsimp only [instEffectsBase] at hnot
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · next m' hgo =>
        cases hmc
        apply goScatterVI_cells_outside is64 msz _ _ _ _ _ a _ 0 s.mem m' _ hgo
        intro e' _ hlt hact
        apply not_inSpan_of_mem hnot
        refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨e', List.mem_range.mpr (by omega), ?_⟩)
        simp [hact]
    | ldNImm nreg es pg rn zt imm4 =>
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · unfold Sve.execLdN at hmc; dsimp only at hmc
        split at hmc
        · cases hmc; rfl
        · next st' hgo =>
          cases hmc
          exact congrArg (fun m => m.cells a) (sve_execLdN_goRegs_mem zt _ nreg 0 s st' hgo)
    | ldNReg nreg es pg rn rm zt =>
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · unfold Sve.execLdN at hmc; dsimp only at hmc
        split at hmc
        · cases hmc; rfl
        · next st' hgo =>
          cases hmc
          exact congrArg (fun m => m.cells a) (sve_execLdN_goRegs_mem zt _ nreg 0 s st' hgo)
    | ld1Imm kind _ _ _ _ _ _ _ | ld1Reg kind _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at hmc
      cases kind with
      | firstFault | nonFault => cases hmc; rfl
      | normal | nonTemporal =>
        dsimp only at hmc
        split at hmc
        · cases hmc; rfl
        · cases hmc; unfold Sve.execLd1 Sve.execLd1Normal; dsimp only; split <;> rfl
    | ld1rqImm _ _ _ _ _ | ld1rqReg _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at hmc
      split at hmc
      · cases hmc; rfl
      · cases hmc; unfold Sve.execLd1rq; dsimp only; split <;> rfl
    | ld1GatherScalarVec _ _ _ _ _ _ _ _ _ _ _ | ld1GatherVecImm _ _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at hmc
      repeat (first | (cases hmc <;> first | rfl | (split <;> rfl)) | split at hmc)
    | _ =>
      dsimp only [Sve.execMemOrCtrl?] at hmc
      repeat (first | (cases hmc <;> first | rfl | (split <;> rfl)) | split at hmc)

/-- **Full-ISA write-footprint completeness**: for every `inst : Instr` and state `s`, any memory
    address `a` outside `InWriteFootprint (instEffectsBase s s' inst)` is left completely unchanged
    by `execInstPure inst s`. -/
theorem execInstPure_write_footprint (inst : Instr) (s s' : State) (a : BitVec 64)
    (hnot : ¬ InWriteFootprint (instEffectsBase s s' inst) a) :
    (execInstPure inst s).mem.cells a = s.mem.cells a := by
  cases inst with
  | str sz rt addr =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure, execStr]
    cases hsp : checkAddrSPAligned s addr <;>
      simp only [hsp, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
    · rfl
    · cases hcw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes <;>
        simp only [hcw, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
      · rfl
      · have hs := not_inSpan_of_mem hnot (List.Mem.head _)
        cases (evalAddrMode s addr).2 <;>
          exact writeSized_cells_outside _ _ _ _ _ hs
  | stp w rt1 rt2 addr =>
    exact execStp_write_outside w rt1 rt2 addr s s' a hnot
  | stnp sz rn rt1 rt2 offset =>
    cases sz <;>
      exact execStp_write_outside _ rt1 rt2 (.Offset rn offset) s s' a hnot
  | dcZva rt =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hcw : s.mem.canWrite (s.readReg64 rt &&& ~~~63#64) 64
    · rfl
    · simp only [hcw, ↓reduceIte] at hnot
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.advancePC, CpuState.setMem]
      exact simdStoreRegs_cells_outside .Q128 (fun _ => 0#128) 4 0#5
        (s.readReg64 rt &&& ~~~63#64) a s.mem (not_inSpan_of_mem hnot (List.Mem.head _))
  | ldarStlr sz isLoad rn rt =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases hal : sz.isAligned (s.readReg64 rn)
      · rfl
      · cases isLoad
        · cases hcw : s.mem.canWrite (s.readReg64 rn) sz.bytes
          · rfl
          · simp only [hsp, hal, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot
            exact writeSized_cells_outside _ _ _ _ _ (not_inSpan_of_mem hnot (List.Mem.head _))
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · simp only [CpuState.advancePC, writeReg_mem]
  | stxr sz rel rs rn rt =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases hal : sz.isAligned (s.readReg64 rn)
      · rfl
      · cases hcw : s.mem.canWrite (s.readReg64 rn) sz.bytes
        · rfl
        · cases hfail : s.exclWillFail
          · simp only [hsp, hal, hcw, hfail, Bool.not_true, Bool.true_and, Bool.false_eq_true,
              ↓reduceIte] at hnot
            exact writeSized_cells_outside _ _ _ _ _ (not_inSpan_of_mem hnot (List.Mem.head _))
          · rfl
  | stxp sz rel rs rn rt rt2 =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases hal : (s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64
      · have hne : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true := by
          simp [bne, hal]
        simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.setStatus]
      · have hne : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = false := by
          simp [bne, hal]
        simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hcw : s.mem.canWrite (s.readReg64 rn) (2 * sz.bytes)
        · rfl
        · cases hfail : s.exclWillFail
          · simp only [hsp, hal, hcw, hfail, Bool.not_true, Bool.true_and, Bool.false_eq_true,
              ↓reduceIte] at hnot
            have h1 := not_inSpan_of_mem hnot (List.Mem.head _)
            have h2 := not_inSpan_of_mem hnot (List.Mem.tail _ (List.Mem.head _))
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.advancePC,
              writeReg_mem, CpuState.setMem]
            rw [writeSized_cells_outside _ _ _ _ _ h2, writeSized_cells_outside _ _ _ _ _ h1]
          · rfl
  | cas sz acq rel rs rn rt =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases hal : sz.isAligned (s.readReg64 rn)
      · rfl
      · cases hcrw : (s.mem.canRead (s.readReg64 rn) sz.bytes && s.mem.canWrite (s.readReg64 rn) sz.bytes)
        · rfl
        · simp only [hsp, hal, hcrw, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
          cases sz <;> (
            dsimp only [MemWidth.bytes] at hnot ⊢
            split at hnot <;> rename_i heq
            · simp only [heq, ↓reduceIte, CpuState.advancePC, writeReg_mem, CpuState.setMem]
              exact writeSized_cells_outside _ _ _ _ _
                (not_inSpan_of_mem hnot (List.Mem.tail _ (List.Mem.head _)))
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, CpuState.advancePC, writeReg_mem])
  | casp sz acq rel rs rs2 rn rt rt2 =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases hal : (s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64
      · have hne : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true := by
          simp [bne, hal]
        simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.setStatus]
      · have hne : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = false := by
          simp [bne, hal]
        simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hcrw : (s.mem.canRead (s.readReg64 rn) (2 * sz.bytes) &&
            s.mem.canWrite (s.readReg64 rn) (2 * sz.bytes))
        · rfl
        · simp only [hsp, hal, hcrw, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
          cases sz <;> (
            dsimp only [MemWidth.bytes] at hnot ⊢
            split at hnot <;> rename_i heq
            · simp only [heq, ↓reduceIte, CpuState.advancePC, writeReg_mem, CpuState.setMem]
              have h1 := not_inSpan_of_mem hnot (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              have h2 := not_inSpan_of_mem hnot
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
              rw [writeSized_cells_outside _ _ _ _ _ h2, writeSized_cells_outside _ _ _ _ _ h1]
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, CpuState.advancePC, writeReg_mem])
  | atomicRmw op sz acq rel rs rn rt =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases hal : sz.isAligned (s.readReg64 rn)
      · rfl
      · cases hcrw : (s.mem.canRead (s.readReg64 rn) sz.bytes && s.mem.canWrite (s.readReg64 rn) sz.bytes)
        · rfl
        · simp only [hsp, hal, hcrw, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            CpuState.advancePC, writeReg_mem, CpuState.setMem] at hnot ⊢
          exact writeSized_cells_outside _ _ _ _ _
            (not_inSpan_of_mem hnot (List.Mem.tail _ (List.Mem.head _)))
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases hal : sz.isAligned (s.readReg64 rn + offset)
      · rfl
      · cases hopc : opc == 0#2
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply congrArg (fun (m : Memory) => m.cells a)
          repeat (first | rfl | with_reducible refine mem_eq_ite ?_ ?_ | with_reducible refine mem_eq_advancePC ?_ | with_reducible refine mem_eq_writeReg ?_ | split)
        · cases hcw : s.mem.canWrite (s.readReg64 rn + offset) sz.bytes
          · rfl
          · simp only [hsp, hal, hopc, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot
            exact writeSized_cells_outside _ _ _ _ _ (not_inSpan_of_mem hnot (List.Mem.head _))
  | strSimd sz vt addr =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkAddrSPAligned s addr
    · rfl
    · cases hcw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes
      · rfl
      · simp only [hsp, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot
        have hs := not_inSpan_of_mem hnot (List.Mem.head _)
        cases (evalAddrMode s addr).2 <;>
          exact writeSimdSized_cells_outside _ _ _ _ _ hs
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkAddrSPAligned s addr
    · rfl
    · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
      cases sz <;> (
        dsimp only [SimdMemSize.bytes] at hnot ⊢
        change ¬InWriteFootprint (if _ then _ else _) a at hnot
        split at hnot <;> rename_i hcw
        · have h1 := not_inSpan_of_mem hnot (List.Mem.head _)
          have h2 := not_inSpan_of_mem hnot (List.Mem.tail _ (List.Mem.head _))
          cases (evalAddrMode s addr).2 <;>
            (simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.advancePC,
               CpuState.writeReg64, CpuState.setMem]
             rw [writeSimdSized_cells_outside _ _ _ _ _ h2, writeSimdSized_cells_outside _ _ _ _ _ h1])
        · simp only [hcw, Bool.not_false, ↓reduceIte, CpuState.setStatus])
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases hcw : (s.mem.canWrite (s.readReg64 rn + offset) sz.bytes &&
          s.mem.canWrite (s.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes)
      · rfl
      · simp only [hsp, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot
        have h1 := not_inSpan_of_mem hnot (List.Mem.head _)
        have h2 := not_inSpan_of_mem hnot (List.Mem.tail _ (List.Mem.head _))
        change ((s.mem.writeSimdSized sz _ _).writeSimdSized sz _ _).cells a = s.mem.cells a
        rw [writeSimdSized_cells_outside _ _ _ _ _ h2, writeSimdSized_cells_outside _ _ _ _ _ h1]
  | st1SinglePost q rm opcode sBit size rn vt =>
    exact st1SinglePost_write_outside q rm opcode sBit size rn vt s s' a hnot
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hv : validSimdLdSt1Single opcode sBit size
    · rfl
    · cases hsp : checkRegSPAligned s rn
      · rfl
      · cases isLoad
        · cases hcw : s.mem.canWrite (s.readReg64 rn) (simdSingleWidth opcode size).bytes
          · simp only [simdSingleWidth] at hcw
            simp only [hcw, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              CpuState.setStatus]
          · simp only [hv, hsp, hcw, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hnot
            simp only [simdSingleWidth] at hcw
            simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hs := not_inSpan_of_mem hnot (List.Mem.head _)
            cases postIdx <;> exact writeSized_cells_outside _ _ _ _ _ hs
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply congrArg (fun (m : Memory) => m.cells a)
          repeat (first | rfl | with_reducible refine mem_eq_ite ?_ ?_ | split)
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    exact simdLdStSingle_write_outside isLoad q postIdx selem rm scale sBit size rn vt s s' a hnot
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hsp : checkRegSPAligned s rn
    · rfl
    · cases isLoad
      · cases hcw : s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
        · rfl
        · simp only [hsp, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot
          have hs := not_inSpan_of_mem hnot (List.Mem.head _)
          cases postIdx <;> exact simdStoreRegs_cells_outside _ _ _ _ _ _ _ hs
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · cases postIdx <;>
            simp only [↓reduceIte, Bool.false_eq_true, CpuState.advancePC, CpuState.writeReg64,
              simdLoadRegs_mem]
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [instEffectsBase] at hnot
    dsimp only [execInstPure]
    cases hbad : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4))
    · cases hsp : checkRegSPAligned s rn
      · rfl
      · cases isLoad
        · cases hcw : s.mem.canWrite (s.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)
          · rfl
          · simp only [hbad, hsp, hcw, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hnot
            have hs := not_inSpan_of_mem hnot (List.Mem.head _)
            cases postIdx <;> exact simdStoreRegs_cells_outside _ _ _ _ _ _ _ hs
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · cases postIdx <;>
              (simp only [Bool.false_eq_true, ↓reduceIte, CpuState.advancePC, CpuState.writeReg64];
               split <;> split <;> rfl)
    · rfl
  | sve op => exact sve_write_footprint op s s' a hnot
  | _ =>
    -- Every remaining `Instr` constructor never calls `setMem`.
    apply congrArg (fun (m : Memory) => m.cells a)
    dsimp only [execInstPure, execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execAddSubExt, execAddSubCarry, execCondCompare,
      execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLdr, execLdrLit, execLdp]
    repeat (first
      | rfl
      | with_reducible refine mem_eq_ite ?_ ?_
      | with_reducible refine mem_eq_advancePC ?_
      | with_reducible refine mem_eq_setPC ?_
      | with_reducible refine mem_eq_setPState ?_
      | with_reducible refine mem_eq_setStatus ?_
      | with_reducible refine mem_eq_setDit ?_
      | with_reducible refine mem_eq_setFpsr ?_
      | with_reducible refine mem_eq_orFpsr ?_
      | with_reducible refine mem_eq_writeReg ?_
      | with_reducible refine mem_eq_writeReg64 ?_
      | with_reducible refine mem_eq_writeReg32 ?_
      | with_reducible refine mem_eq_writeVReg128 ?_
      | with_reducible refine mem_eq_writeVReg64 ?_
      | with_reducible refine mem_eq_writeVReg32 ?_
      | with_reducible refine mem_eq_applySimdResult ?_
      | with_reducible refine mem_eq_applySimdSatResult ?_
      | split)

/-- Contrapositive lifted to `instEffects`: every memory cell changed by `execInstPure inst s` is
    covered by some `.memWrite ea n` in `instEffects s (execInstPure inst s) inst`. -/
theorem execInstPure_write_in_instEffects (inst : Instr) (s : State) (a : BitVec 64)
    (hmod : (execInstPure inst s).mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffects s (execInstPure inst s) inst) a := by
  have hbase : InWriteFootprint (instEffectsBase s (execInstPure inst s) inst) a := by
    by_cases h : InWriteFootprint (instEffectsBase s (execInstPure inst s) inst) a
    · exact h
    · exact absurd (execInstPure_write_footprint inst s (execInstPure inst s) a h) hmod
  rcases hbase with ⟨ea, n, hmem, hspan⟩
  refine ⟨ea, n, ?_, hspan⟩
  simp only [instEffects]
  split
  · exact hmem
  · split
    · exact hmem
    · exact List.mem_append_left _ hmem

/-! ## 5. Full-ISA Read-Footprint Completeness -/

/-- Two states agree on every field other than `mem`. -/
def SameNonMem (t₁ t₂ : State) : Prop :=
  t₁.setMem Mem.empty = t₂.setMem Mem.empty

/-- Two memories return the same byte at every address in `[ea, ea + n)`. -/
private def AgreeOn (m₁ m₂ : Memory) (ea : BitVec 64) (n : Nat) : Prop :=
  ∀ a, InSpan ea n a → m₁.read8 a = m₂.read8 a

private theorem agreeOn_of_mem {effs : List Effect} {m₁ m₂ : Memory} {ea : BitVec 64} {n : Nat}
    (hag : ∀ a, InReadFootprint effs a → m₁.read8 a = m₂.read8 a)
    (hmem : Effect.memRead ea n ∈ effs) : AgreeOn m₁ m₂ ea n :=
  fun a hs => hag a ⟨ea, n, hmem, hs⟩

private theorem agreeOn_mono {m₁ m₂ : Memory} {ea : BitVec 64} {k n : Nat} (hle : k ≤ n)
    (h : AgreeOn m₁ m₂ ea n) : AgreeOn m₁ m₂ ea k :=
  fun a hs => h a (inSpan_mono hle hs)

private theorem agreeOn_shift {m₁ m₂ : Memory} {ea : BitVec 64} {off k n : Nat} (hle : off + k ≤ n)
    (h : AgreeOn m₁ m₂ ea n) : AgreeOn m₁ m₂ (ea + BitVec.ofNat 64 off) k :=
  fun a hs => h a (inSpan_shift hle hs)

private theorem agreeOn_shift2 {m₁ m₂ : Memory} {ea : BitVec 64} {k n : Nat} (hle : 3 * k ≤ n)
    (h : AgreeOn m₁ m₂ ea n) :
    AgreeOn m₁ m₂ (ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k) k :=
  fun a hs => h a (inSpan_shift2 hle hs)

private theorem agreeOn_shift3 {m₁ m₂ : Memory} {ea : BitVec 64} {k n : Nat} (hle : 4 * k ≤ n)
    (h : AgreeOn m₁ m₂ ea n) :
    AgreeOn m₁ m₂ (ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k + BitVec.ofNat 64 k) k :=
  fun a hs => h a (inSpan_shift3 hle hs)

private theorem agreeOn_shift_r2 {m₁ m₂ : Memory} {ea : BitVec 64} {k n : Nat} (hle : 3 * k ≤ n)
    (h : AgreeOn m₁ m₂ ea n) :
    AgreeOn m₁ m₂ (ea + (BitVec.ofNat 64 k + BitVec.ofNat 64 k)) k := by
  rw [← BitVec.add_assoc]; exact agreeOn_shift2 hle h

private theorem agreeOn_shift_r3 {m₁ m₂ : Memory} {ea : BitVec 64} {k n : Nat} (hle : 4 * k ≤ n)
    (h : AgreeOn m₁ m₂ ea n) :
    AgreeOn m₁ m₂ (ea + (BitVec.ofNat 64 k + BitVec.ofNat 64 k + BitVec.ofNat 64 k)) k := by
  rw [← BitVec.add_assoc ea, ← BitVec.add_assoc ea]; exact agreeOn_shift3 hle h

private theorem allPerm_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (p : Option Perm → Bool) (ea : BitVec 64) (n : Nat) :
    m₂.allPerm p ea n = m₁.allPerm p ea n := by
  induction n generalizing ea with
  | zero => rfl
  | succ n ih => simp only [Mem.allPerm, hp.1 ea, ih]

private theorem allMetaReadable_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (n : Nat) :
    m₂.allMetaReadable ea n = m₁.allMetaReadable ea n := by
  induction n generalizing ea with
  | zero => rfl
  | succ n ih => simp only [Mem.allMetaReadable, hp.2 ea, ih]

private theorem canRead_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (n : Nat) :
    m₂.canRead ea n = m₁.canRead ea n := by
  simp only [Mem.canRead, allPerm_eq_of_samePerms hp, allMetaReadable_eq_of_samePerms hp]

private theorem canWrite_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (n : Nat) :
    m₂.canWrite ea n = m₁.canWrite ea n := by
  simp only [Mem.canWrite, allPerm_eq_of_samePerms hp]

private theorem read8_at {m₁ m₂ : Memory} {ea : BitVec 64} {n : Nat} (h : AgreeOn m₁ m₂ ea n)
    (i : Nat) (hi : i < n) : m₂.read8 (ea + BitVec.ofNat 64 i) = m₁.read8 (ea + BitVec.ofNat 64 i) :=
  (h _ ⟨i, hi, rfl⟩).symm

private theorem read8_base {m₁ m₂ : Memory} {ea : BitVec 64} (h : AgreeOn m₁ m₂ ea 1) :
    m₂.read8 ea = m₁.read8 ea :=
  (h ea ⟨0, by omega, by simp⟩).symm

private theorem read16_eq {m₁ m₂ : Memory} {ea : BitVec 64} (h : AgreeOn m₁ m₂ ea 2) :
    m₂.read16 ea = m₁.read16 ea := by
  simp only [Mem.read16, read8_at h 0 (by omega), read8_at h 1 (by omega)]

private theorem read32_eq {m₁ m₂ : Memory} {ea : BitVec 64} (h : AgreeOn m₁ m₂ ea 4) :
    m₂.read32 ea = m₁.read32 ea := by
  simp only [Mem.read32, read8_at h 0 (by omega), read8_at h 1 (by omega),
    read8_at h 2 (by omega), read8_at h 3 (by omega)]

private theorem read64_eq {m₁ m₂ : Memory} {ea : BitVec 64} (h : AgreeOn m₁ m₂ ea 8) :
    m₂.read64 ea = m₁.read64 ea := by
  simp only [Mem.read64, read8_at h 0 (by omega), read8_at h 1 (by omega),
    read8_at h 2 (by omega), read8_at h 3 (by omega), read8_at h 4 (by omega),
    read8_at h 5 (by omega), read8_at h 6 (by omega), read8_at h 7 (by omega)]

private theorem read128_eq {m₁ m₂ : Memory} {ea : BitVec 64} (h : AgreeOn m₁ m₂ ea 16) :
    m₂.read128 ea = m₁.read128 ea := by
  simp only [Mem.read128, read64_eq (agreeOn_mono (by omega) h),
    read64_eq (agreeOn_shift (off := 8) (by omega) h)]

private theorem readSized_eq {m₁ m₂ : Memory} (sz : MemWidth) (signed : Bool) {ea : BitVec 64}
    (h : AgreeOn m₁ m₂ ea sz.bytes) :
    m₂.readSized sz signed ea = m₁.readSized sz signed ea := by
  cases sz <;> simp only [Mem.readSized]
  · rw [read8_base h]
  · rw [read16_eq h]
  · rw [read32_eq h]
  · rw [read64_eq h]

private theorem readSimdSized_eq {m₁ m₂ : Memory} (sz : SimdMemSize) {ea : BitVec 64}
    (h : AgreeOn m₁ m₂ ea sz.bytes) :
    m₂.readSimdSized sz ea = m₁.readSimdSized sz ea := by
  cases sz <;> simp only [Mem.readSimdSized]
  · rw [read8_base h]
  · rw [read16_eq h]
  · rw [read32_eq h]
  · rw [read64_eq h]
  · rw [read128_eq h]

private theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
private theorem setMem_pc (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
private theorem setMem_pstate (s : State) (m : Memory) : (s.setMem m).pstate = s.pstate := rfl
private theorem setMem_tpidrEl0 (s : State) (m : Memory) : (s.setMem m).tpidrEl0 = s.tpidrEl0 := rfl
private theorem setMem_fpsr (s : State) (m : Memory) : (s.setMem m).fpsr = s.fpsr := rfl
private theorem setMem_dit (s : State) (m : Memory) : (s.setMem m).dit = s.dit := rfl
private theorem readReg64_setMem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl
private theorem readReg32_setMem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg32 r = s.readReg32 r := rfl
private theorem readReg_setMem (s : State) (m : Memory) (w : RegWidth) (r : Reg) :
    (s.setMem m).readReg w r = s.readReg w r := by cases w <;> rfl
private theorem readVReg128_setMem (s : State) (m : Memory) (v : VReg) :
    (s.setMem m).readVReg128 v = s.readVReg128 v := rfl
private theorem readVReg64_setMem (s : State) (m : Memory) (v : VReg) :
    (s.setMem m).readVReg64 v = s.readVReg64 v := rfl
private theorem readVReg32_setMem (s : State) (m : Memory) (v : VReg) :
    (s.setMem m).readVReg32 v = s.readVReg32 v := rfl
private theorem checkRegSPAligned_setMem (s : State) (m : Memory) (r : Reg) :
    checkRegSPAligned (s.setMem m) r = checkRegSPAligned s r := by cases r <;> rfl
private theorem checkAddrSPAligned_setMem (s : State) (m : Memory) (addr : AddrMode) :
    checkAddrSPAligned (s.setMem m) addr = checkAddrSPAligned s addr := by cases addr <;> rfl
private theorem evalAddrMode_setMem (s : State) (m : Memory) (addr : AddrMode) :
    evalAddrMode (s.setMem m) addr = evalAddrMode s addr := by cases addr <;> rfl
private theorem exclWillFail_setMem (s : State) (m : Memory) :
    (s.setMem m).exclWillFail = s.exclWillFail := rfl

private theorem snm_ite {c₁ c₂ : Prop} {d₁ : Decidable c₁} {d₂ : Decidable c₂}
    {t₁ e₁ t₂ e₂ : State} (hc : c₁ = c₂) (ht : SameNonMem t₁ t₂) (he : SameNonMem e₁ e₂) :
    SameNonMem (@ite State c₁ d₁ t₁ e₁) (@ite State c₂ d₂ t₂ e₂) := by
  subst hc
  cases d₁ with
  | isTrue h =>
    cases d₂ with
    | isTrue _ => exact ht
    | isFalse hn => exact absurd h hn
  | isFalse h =>
    cases d₂ with
    | isTrue hp => exact absurd hp h
    | isFalse _ => exact he

private theorem snm_ite_pos {c : Prop} {d₁ d₂ : Decidable c} {t₁ e₁ t₂ e₂ : State}
    (hc : c) (ht : SameNonMem t₁ t₂) :
    SameNonMem (@ite State c d₁ t₁ e₁) (@ite State c d₂ t₂ e₂) := by
  cases d₁ with
  | isTrue _ =>
    cases d₂ with
    | isTrue _ => exact ht
    | isFalse hn => exact absurd hc hn
  | isFalse hn => exact absurd hc hn

private theorem snm_ite_neg {c : Prop} {d₁ d₂ : Decidable c} {t₁ e₁ t₂ e₂ : State}
    (hc : ¬ c) (he : SameNonMem e₁ e₂) :
    SameNonMem (@ite State c d₁ t₁ e₁) (@ite State c d₂ t₂ e₂) := by
  cases d₁ with
  | isTrue hp => exact absurd hp hc
  | isFalse _ =>
    cases d₂ with
    | isTrue hp => exact absurd hp hc
    | isFalse _ => exact he

private theorem snm_setMem_l {t₁ t₂ : State} {m : Memory} (h : SameNonMem t₁ t₂) :
    SameNonMem (t₁.setMem m) t₂ := h

private theorem snm_setMem_r {t₁ t₂ : State} {m : Memory} (h : SameNonMem t₁ t₂) :
    SameNonMem t₁ (t₂.setMem m) := h

private theorem snm_refl {t : State} : SameNonMem t t := rfl

private theorem eq_guard {α : Sort _} {a b : α} (h : a = b) : a = b := h

private theorem snm_stepExclOracle {t₁ t₂ : State} (h : SameNonMem t₁ t₂) :
    SameNonMem t₁.stepExclOracle t₂.stepExclOracle :=
  congrArg CpuState.stepExclOracle h

private theorem snm_writeReg32 {t₁ t₂ : State} {r : Reg} {v₁ v₂ : BitVec 32}
    (h : SameNonMem t₁ t₂) (hv : v₁ = v₂) :
    SameNonMem (t₁.writeReg32 r v₁) (t₂.writeReg32 r v₂) := by
  subst hv; exact congrArg (fun (t : State) => t.writeReg32 r v₁) h

private theorem snm_writeVReg64 {t₁ t₂ : State} {r : VReg} {v₁ v₂ : BitVec 64}
    (h : SameNonMem t₁ t₂) (hv : v₁ = v₂) :
    SameNonMem (t₁.writeVReg64 r v₁) (t₂.writeVReg64 r v₂) := by
  subst hv; exact congrArg (fun (t : State) => t.writeVReg64 r v₁) h

private theorem snm_writeVReg32 {t₁ t₂ : State} {r : VReg} {v₁ v₂ : BitVec 32}
    (h : SameNonMem t₁ t₂) (hv : v₁ = v₂) :
    SameNonMem (t₁.writeVReg32 r v₁) (t₂.writeVReg32 r v₂) := by
  subst hv; exact congrArg (fun (t : State) => t.writeVReg32 r v₁) h

private theorem snm_setDit {t₁ t₂ : State} {d₁ d₂ : Bool}
    (h : SameNonMem t₁ t₂) (hd : d₁ = d₂) : SameNonMem (t₁.setDit d₁) (t₂.setDit d₂) := by
  subst hd; exact congrArg (fun (t : State) => t.setDit d₁) h

private theorem snm_setFpsr {t₁ t₂ : State} {f₁ f₂ : BitVec 32}
    (h : SameNonMem t₁ t₂) (hf : f₁ = f₂) : SameNonMem (t₁.setFpsr f₁) (t₂.setFpsr f₂) := by
  subst hf; exact congrArg (fun (t : State) => t.setFpsr f₁) h

private theorem snm_orFpsr {t₁ t₂ : State} {f₁ f₂ : BitVec 32}
    (h : SameNonMem t₁ t₂) (hf : f₁ = f₂) : SameNonMem (t₁.orFpsr f₁) (t₂.orFpsr f₂) := by
  subst hf; exact congrArg (fun (t : State) => t.orFpsr f₁) h

private theorem snm_advancePC {t₁ t₂ : State} (h : SameNonMem t₁ t₂) :
    SameNonMem t₁.advancePC t₂.advancePC :=
  congrArg CpuState.advancePC h

private theorem snm_setPC {t₁ t₂ : State} {p₁ p₂ : BitVec 64}
    (h : SameNonMem t₁ t₂) (hp : p₁ = p₂) : SameNonMem (t₁.setPC p₁) (t₂.setPC p₂) := by
  subst hp; exact congrArg (fun (t : State) => t.setPC p₁) h

private theorem snm_setPState {t₁ t₂ : State} {p₁ p₂ : PState}
    (h : SameNonMem t₁ t₂) (hp : p₁ = p₂) : SameNonMem (t₁.setPState p₁) (t₂.setPState p₂) := by
  subst hp; exact congrArg (fun (t : State) => t.setPState p₁) h

private theorem snm_setStatus {t₁ t₂ : State} {st₁ st₂ : ExecStatus}
    (h : SameNonMem t₁ t₂) (hst : st₁ = st₂) : SameNonMem (t₁.setStatus st₁) (t₂.setStatus st₂) := by
  subst hst; exact congrArg (fun (t : State) => t.setStatus st₁) h

private theorem snm_writeReg64 {t₁ t₂ : State} {r : Reg} {v₁ v₂ : BitVec 64}
    (h : SameNonMem t₁ t₂) (hv : v₁ = v₂) :
    SameNonMem (t₁.writeReg64 r v₁) (t₂.writeReg64 r v₂) := by
  subst hv; exact congrArg (fun (t : State) => t.writeReg64 r v₁) h

private theorem snm_writeReg {t₁ t₂ : State} {w : RegWidth} {r : Reg} {v₁ v₂ : BitVec 64}
    (h : SameNonMem t₁ t₂) (hv : v₁ = v₂) :
    SameNonMem (t₁.writeReg w r v₁) (t₂.writeReg w r v₂) := by
  subst hv; cases w
  · exact congrArg (fun (t : State) => t.writeReg32 r (v₁.truncate 32)) h
  · exact congrArg (fun (t : State) => t.writeReg64 r v₁) h

private theorem snm_writeVReg128 {t₁ t₂ : State} {r : VReg} {v₁ v₂ : BitVec 128}
    (h : SameNonMem t₁ t₂) (hv : v₁ = v₂) :
    SameNonMem (t₁.writeVReg128 r v₁) (t₂.writeVReg128 r v₂) := by
  subst hv; exact congrArg (fun (t : State) => t.writeVReg128 r v₁) h

private theorem snm_applySimdResult {t₁ t₂ : State} {rd : VReg}
    {r₁ r₂ : Except String (BitVec 128)} (h : SameNonMem t₁ t₂) (hr : r₁ = r₂) :
    SameNonMem (applySimdResult t₁ rd r₁) (applySimdResult t₂ rd r₂) := by
  subst hr
  rcases t₁; rcases t₂
  dsimp only [SameNonMem, CpuState.setMem] at h
  cases h
  cases r₁ <;> rfl

private theorem snm_applySimdSatResult {t₁ t₂ : State} {rd : VReg}
    {r₁ r₂ : Except String (BitVec 128)} {fl₁ fl₂ : Option (BitVec 32)}
    (h : SameNonMem t₁ t₂) (hr : r₁ = r₂) (hfl : fl₁ = fl₂) :
    SameNonMem (applySimdSatResult t₁ rd r₁ fl₁) (applySimdSatResult t₂ rd r₂ fl₂) := by
  subst hr hfl
  rcases t₁; rcases t₂
  dsimp only [SameNonMem, CpuState.setMem] at h
  cases h
  cases r₁ <;> cases fl₁ <;> rfl

private theorem simdLoadRegs_snm (sz : SimdMemSize) {m₁ m₂ : Memory}
    (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {t₁ t₂ : State}
    (ht : SameNonMem t₁ t₂) (hag : AgreeOn m₁ m₂ ea (k * sz.bytes)) :
    SameNonMem (simdLoadRegs sz m₁ k vt ea t₁) (simdLoadRegs sz m₂ k vt ea t₂) := by
  induction k generalizing vt ea t₁ t₂ with
  | zero => exact ht
  | succ k ih =>
    simp only [simdLoadRegs]
    have hmul : sz.bytes + k * sz.bytes ≤ (k + 1) * sz.bytes := by
      rw [Nat.succ_mul, Nat.add_comm]; exact Nat.le_refl _
    exact ih _ _
      (snm_writeVReg128 ht (readSimdSized_eq sz (agreeOn_mono (by omega) hag)).symm)
      (agreeOn_shift hmul hag)

private theorem execLdp_snm (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (s s' : State) (m₂ : Memory) (hperm : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (instEffectsBase s s' (.ldp w signed rt1 rt2 addr)) a →
      s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execLdp w signed rt1 rt2 addr s)
      (execLdp w signed rt1 rt2 addr (s.setMem m₂)) := by
  dsimp only [instEffectsBase, pairMemWidth] at hag
  dsimp only [execLdp]
  simp only [checkAddrSPAligned_setMem, evalAddrMode_setMem, setMem_mem,
    canRead_eq_of_samePerms hperm]
  cases hsp : checkAddrSPAligned s addr
  · rfl
  · cases signed <;> cases w <;> (
      simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes] at hag ⊢
      split at hag <;> rename_i hcr
      · have h1 := agreeOn_of_mem hag (List.Mem.head _)
        have h2 := agreeOn_of_mem hag (List.Mem.tail _ (List.Mem.head _))
        simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [readSized_eq (m₁ := s.mem) (m₂ := m₂) _ _ h1,
            readSized_eq (m₁ := s.mem) (m₂ := m₂) _ _ h2]
        cases (evalAddrMode s addr).2 <;> rfl
      · simp only [hcr, Bool.not_false, ↓reduceIte]; rfl)

private theorem simdLdStSingle_snm (isLoad q postIdx : Bool) (selem : Nat)
    (rm : BitVec 5) (scale : BitVec 2) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg)
    (s s' : State) (m₂ : Memory) (hperm : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (instEffectsBase s s'
        (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)) a →
      s.mem.read8 a = m₂.read8 a) :
    SameNonMem
      (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s)
      (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) (s.setMem m₂)) := by
  dsimp only [instEffectsBase] at hag
  dsimp only [execInstPure]
  simp only [checkRegSPAligned_setMem, readReg64_setMem, readVReg128_setMem, setMem_mem,
    canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
  cases hv : validSimdLdStSingle scale sBit size; · rfl
  cases hsel : (selem == 2 || selem == 3 || selem == 4); · rfl
  cases hsp : checkRegSPAligned s rn; · rfl
  cases isLoad
  · cases s.mem.canWrite (s.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes)
    · rfl
    · cases postIdx <;> rfl
  · cases hcr : s.mem.canRead (s.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes)
    · rfl
    · simp only [hv, hsel, hsp, hcr, Bool.not_true, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte] at hag
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      have hsel' : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hsel
        rcases hsel with (h | h) | h <;> simp [h]
      simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rcases hsel' with rfl | rfl | rfl
      · simp only [show ¬((2 : Nat) ≥ 3) by omega, show ¬((2 : Nat) ≥ 4) by omega, ↓reduceIte]
        rw [readSized_eq _ false (agreeOn_mono (by omega) ha),
            readSized_eq _ false (agreeOn_shift (by omega) ha)]
        cases postIdx <;> rfl
      · simp only [show (3 : Nat) ≥ 3 by omega, show ¬((3 : Nat) ≥ 4) by omega, ↓reduceIte]
        rw [readSized_eq _ false (agreeOn_mono (by omega) ha),
            readSized_eq _ false (agreeOn_shift (by omega) ha),
            readSized_eq _ false (agreeOn_shift2 (by omega) ha)]
        cases postIdx <;> rfl
      · simp only [show (4 : Nat) ≥ 3 by omega, show (4 : Nat) ≥ 4 by omega, ↓reduceIte]
        rw [readSized_eq _ false (agreeOn_mono (by omega) ha),
            readSized_eq _ false (agreeOn_shift (by omega) ha),
            readSized_eq _ false (agreeOn_shift2 (by omega) ha),
            readSized_eq _ false (agreeOn_shift3 (by omega) ha)]
        cases postIdx <;> rfl

private theorem simdLdStMulti_snm (isLoad q : Bool) (size : BitVec 2) (selem : Nat)
    (rn : Reg) (postIdx : Bool) (rm : BitVec 5) (vt : VReg)
    (s s' : State) (m₂ : Memory) (hperm : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (instEffectsBase s s'
        (.simdLdStMulti isLoad q size selem rn postIdx rm vt)) a →
      s.mem.read8 a = m₂.read8 a) :
    SameNonMem
      (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s)
      (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) (s.setMem m₂)) := by
  dsimp only [instEffectsBase] at hag
  dsimp only [execInstPure]
  simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
    canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
  cases hbad : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4))
  · cases hsp : checkRegSPAligned s rn; · rfl
    cases isLoad
    · cases s.mem.canWrite (s.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)
      · rfl
      · cases postIdx <;> rfl
    · cases hcr : s.mem.canRead (s.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)
      · rfl
      · simp only [hbad, hsp, hcr, Bool.not_true, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte] at hag
        have ha := agreeOn_of_mem hag (List.Mem.head _)
        have hsel' : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
          simp at hbad; omega
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases hsel' with rfl | rfl | rfl
        · simp only [show ¬((2 : Nat) ≥ 3) by omega, show ¬((2 : Nat) ≥ 4) by omega, ↓reduceIte]
          rw [readSimdSized_eq _ (agreeOn_mono (by omega) ha),
              readSimdSized_eq _ (agreeOn_shift (by omega) ha)]
          cases postIdx <;> rfl
        · simp only [show (3 : Nat) ≥ 3 by omega, show ¬((3 : Nat) ≥ 4) by omega, ↓reduceIte]
          rw [readSimdSized_eq _ (agreeOn_mono (by omega) ha),
              readSimdSized_eq _ (agreeOn_shift (by omega) ha),
              readSimdSized_eq _ (agreeOn_shift2 (by omega) ha)]
          cases postIdx <;> rfl
        · simp only [show (4 : Nat) ≥ 3 by omega, show (4 : Nat) ≥ 4 by omega, ↓reduceIte]
          rw [readSimdSized_eq _ (agreeOn_mono (by omega) ha),
              readSimdSized_eq _ (agreeOn_shift (by omega) ha),
              readSimdSized_eq _ (agreeOn_shift2 (by omega) ha),
              readSimdSized_eq _ (agreeOn_shift3 (by omega) ha)]
          cases postIdx <;> rfl
  · rfl

private def isMemInstr : Instr → Bool
  | .ldr .. | .ldrLit .. | .ldp .. | .ldnp .. | .str .. | .stp .. | .stnp .. | .dcZva ..
  | .ldarStlr .. | .ldxr .. | .ldapr .. | .stxr .. | .ldxp .. | .stxp ..
  | .cas .. | .casp .. | .atomicRmw .. | .ldapurStlur ..
  | .ldrSimd .. | .ldrSimdLit .. | .ldpSimd .. | .ldnpSimd ..
  | .strSimd .. | .stpSimd .. | .stnpSimd .. | .st1SinglePost ..
  | .simdLdSt1Single .. | .simdLdStSingle .. | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r ..
  | .sve .. => true
  | _ => false

private def isGprPureInstr : Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect ..
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .sysReg .. => true
  | _ => false

local macro "snm_pure_tac" : tactic => `(tactic|
  (dsimp only [execInstPure, execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execAddSubExt, execAddSubCarry, execCondCompare,
      execCondSelect, execDataProc1, execDataProc2, execDataProc3]
   try simp only [readReg_setMem, readReg64_setMem, readReg32_setMem,
     readVReg128_setMem, readVReg64_setMem, readVReg32_setMem,
     setMem_pc, setMem_pstate, setMem_tpidrEl0, setMem_fpsr, setMem_dit]
   repeat (first
     | with_reducible exact snm_refl
     | with_reducible rfl
     | with_reducible refine snm_ite ?_ ?_ ?_
     | with_reducible refine snm_advancePC ?_
     | with_reducible refine snm_setPC ?_ ?_
     | with_reducible refine snm_setPState ?_ ?_
     | with_reducible refine snm_setStatus ?_ ?_
     | with_reducible refine snm_setDit ?_ ?_
     | with_reducible refine snm_setFpsr ?_ ?_
     | with_reducible refine snm_orFpsr ?_ ?_
     | with_reducible refine snm_writeReg ?_ ?_
     | with_reducible refine snm_writeReg64 ?_ ?_
     | with_reducible refine snm_writeReg32 ?_ ?_
     | with_reducible refine snm_writeVReg128 ?_ ?_
     | with_reducible refine snm_writeVReg64 ?_ ?_
     | with_reducible refine snm_writeVReg32 ?_ ?_
     | with_reducible refine snm_setMem_r ?_
     | with_reducible refine snm_applySimdResult ?_ ?_
     | with_reducible refine snm_applySimdSatResult ?_ ?_ ?_
     | ((with_reducible refine eq_guard ?_); rfl)
     | split
     | rfl)))

private theorem fmovGprVec_snm (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (rn rd : BitVec 5) (s : State) (m₂ : Memory) :
    SameNonMem (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s)
      (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) (s.setMem m₂)) := by
  snm_pure_tac

private theorem execInstPure_gprPure_snm (inst : Instr) (s : State) (m₂ : Memory)
    (hgpr : isGprPureInstr inst = true) :
    SameNonMem (execInstPure inst s) (execInstPure inst (s.setMem m₂)) := by
  cases inst with
  | bCond cond offset =>
    dsimp only [execInstPure]
    exact snm_ite rfl (snm_setPC (snm_setMem_r snm_refl) rfl) (snm_advancePC (snm_setMem_r snm_refl))
  | _ =>
    first
    | (dsimp only [isGprPureInstr] at hgpr; exact Bool.noConfusion hgpr)
    | snm_pure_tac

private theorem execInstPure_otherPure_snm (inst : Instr) (s : State) (m₂ : Memory)
    (hpure : isMemInstr inst = false) (hngpr : isGprPureInstr inst = false) :
    SameNonMem (execInstPure inst s) (execInstPure inst (s.setMem m₂)) := by
  cases inst with
  | fmovGprVec sf ftype rmode opcode rn rd =>
    exact fmovGprVec_snm sf ftype rmode opcode rn rd s m₂
  | _ =>
    first
    | (dsimp only [isMemInstr] at hpure; exact Bool.noConfusion hpure)
    | (dsimp only [isGprPureInstr] at hngpr; exact Bool.noConfusion hngpr)
    | (dsimp only [execInstPure]
       repeat (first
         | with_reducible exact snm_refl
         | with_reducible rfl
         | with_reducible refine snm_ite ?_ ?_ ?_
         | with_reducible refine snm_advancePC ?_
         | with_reducible refine snm_setPC ?_ ?_
         | with_reducible refine snm_setPState ?_ ?_
         | with_reducible refine snm_setStatus ?_ ?_
         | with_reducible refine snm_setDit ?_ ?_
         | with_reducible refine snm_setFpsr ?_ ?_
         | with_reducible refine snm_orFpsr ?_ ?_
         | with_reducible refine snm_writeReg ?_ ?_
         | with_reducible refine snm_writeReg64 ?_ ?_
         | with_reducible refine snm_writeReg32 ?_ ?_
         | with_reducible refine snm_writeVReg128 ?_ ?_
         | with_reducible refine snm_writeVReg64 ?_ ?_
         | with_reducible refine snm_writeVReg32 ?_ ?_
         | with_reducible refine snm_setMem_r ?_
         | with_reducible refine snm_applySimdResult ?_ ?_
         | with_reducible refine snm_applySimdSatResult ?_ ?_ ?_
         | ((with_reducible refine eq_guard ?_); rfl)
         | split
         | rfl))

private theorem execInstPure_pure_snm (inst : Instr) (s : State) (m₂ : Memory)
    (hpure : isMemInstr inst = false) :
    SameNonMem (execInstPure inst s) (execInstPure inst (s.setMem m₂)) := by
  cases hg : isGprPureInstr inst with
  | true => exact execInstPure_gprPure_snm inst s m₂ hg
  | false => exact execInstPure_otherPure_snm inst s m₂ hpure hg

local macro "snm_close" : tactic => `(tactic|
  (repeat (first
    | with_reducible exact snm_refl
    | with_reducible rfl
    | ((with_reducible refine snm_ite_pos ?_ ?_); exact rfl)
    | ((with_reducible refine snm_ite_neg ?_ ?_); exact Bool.noConfusion)
    | with_reducible refine snm_advancePC ?_
    | with_reducible refine snm_setStatus ?_ ?_
    | with_reducible refine snm_stepExclOracle ?_
    | with_reducible refine snm_writeReg ?_ ?_
    | with_reducible refine snm_writeReg64 ?_ ?_
    | with_reducible refine snm_writeVReg128 ?_ ?_
    | with_reducible refine snm_setMem_l ?_
    | with_reducible refine snm_setMem_r ?_
    | with_reducible refine snm_ite ?_ ?_ ?_
    | rfl)))

private theorem execInstPure_store_snm (inst : Instr) (s : State) (m₂ : Memory)
    (hperm : SameMemPerms s.mem m₂)
    (hst : (match inst with
      | .str .. | .stp .. | .stnp .. | .dcZva .. | .stxr .. | .stxp ..
      | .strSimd .. | .stpSimd .. | .stnpSimd .. | .st1SinglePost .. => true
      | _ => false) = true) :
    SameNonMem (execInstPure inst s) (execInstPure inst (s.setMem m₂)) := by
  cases inst with
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, readVReg128_setMem, setMem_mem,
      canWrite_eq_of_samePerms hperm, apply_ite Prod.snd]
    refine snm_ite rfl rfl (snm_ite rfl (snm_setStatus (snm_setMem_r snm_refl) rfl)
      (snm_ite rfl (snm_setStatus (snm_setMem_r snm_refl) rfl)
        (snm_advancePC (snm_writeReg64
          (snm_setMem_l (snm_setMem_r (snm_setMem_r snm_refl))) rfl))))
  | str _ _ _ | stp _ _ _ _ | stnp _ _ _ _ _ | dcZva _ | stxr _ _ _ _ _ | stxp _ _ _ _ _ _
  | strSimd _ _ _ | stpSimd _ _ _ _ | stnpSimd _ _ _ _ _ =>
    dsimp only [execInstPure, execStr, execStp]
    simp only [checkAddrSPAligned_setMem, checkRegSPAligned_setMem, evalAddrMode_setMem,
      readReg64_setMem, readVReg128_setMem, exclWillFail_setMem, setMem_mem,
      canWrite_eq_of_samePerms hperm]
    repeat (first
      | with_reducible exact snm_refl
      | with_reducible rfl
      | with_reducible refine snm_ite ?_ ?_ ?_
      | with_reducible refine snm_advancePC ?_
      | with_reducible refine snm_setStatus ?_ ?_
      | with_reducible refine snm_stepExclOracle ?_
      | with_reducible refine snm_writeReg ?_ ?_
      | with_reducible refine snm_writeReg64 ?_ ?_
      | with_reducible refine snm_setMem_l ?_
      | with_reducible refine snm_setMem_r ?_
      | split)
  | _ => exact Bool.noConfusion hst

/-- **Full-ISA read-footprint completeness**: if `m₂` has the same per-byte permissions and
    `metaReadable` flags as `s.mem`, and agrees with `s.mem` on every byte inside
    `InReadFootprint (instEffectsBase s s' inst)`, then `execInstPure inst s` and
    `execInstPure inst (s.setMem m₂)` produce identical non-memory state (all GPRs, SIMD registers,
    `sp`, `pc`, `pstate`, `tpidrEl0`, `fpsr`, `dit`, `exclFails`, `status`, and `os`). -/
private theorem readMemElem_eq {m₁ m₂ : Memory} (msz : SveElemSize) (signed : Bool) {ea : BitVec 64}
    (h : AgreeOn m₁ m₂ ea msz.bytes) :
    Sve.readMemElem m₂ msz signed ea = Sve.readMemElem m₁ msz signed ea := by
  cases msz <;> simp only [Sve.readMemElem]
  · rw [read8_base h]
  · rw [read16_eq h]
  · rw [read32_eq h]
  · rw [read64_eq h]

private theorem readMemZ_eq {m₁ m₂ : Memory} {ea : BitVec 64} {n : Nat} (h : AgreeOn m₁ m₂ ea n) :
    Sve.readMemZ m₂ ea n = Sve.readMemZ m₁ ea n := by
  unfold Sve.readMemZ
  have hgo : ∀ rem i acc, i + rem ≤ n →
      Sve.readMemZ.go m₂ rem i (ea + BitVec.ofNat 64 i) acc =
      Sve.readMemZ.go m₁ rem i (ea + BitVec.ofNat 64 i) acc := by
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro i acc hle
      unfold Sve.readMemZ.go
      have hstep : ea + BitVec.ofNat 64 i + 1#64 = ea + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hstep, read8_at h i (by omega)]
      exact ih (i + 1) _ (by omega)
  have h0 : ea = ea + BitVec.ofNat 64 0 := by simp
  rw [h0]
  exact hgo n 0 0#2048 (by omega)

private theorem readMemP_eq {m₁ m₂ : Memory} {ea : BitVec 64} {n : Nat} (h : AgreeOn m₁ m₂ ea n) :
    Sve.readMemP m₂ ea n = Sve.readMemP m₁ ea n := by
  unfold Sve.readMemP
  have hgo : ∀ rem i acc, i + rem ≤ n →
      Sve.readMemP.go m₂ rem i (ea + BitVec.ofNat 64 i) acc =
      Sve.readMemP.go m₁ rem i (ea + BitVec.ofNat 64 i) acc := by
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro i acc hle
      unfold Sve.readMemP.go
      have hstep : ea + BitVec.ofNat 64 i + 1#64 = ea + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hstep, read8_at h i (by omega)]
      exact ih (i + 1) _ (by omega)
  have h0 : ea = ea + BitVec.ofNat 64 0 := by simp
  rw [h0]
  exact hgo n 0 0#256 (by omega)

private theorem execLd1Normal_go_eq (es msz : SveElemSize) (signed : Bool) (s : State) (m₂ : Memory)
    (pgVal : BitVec 256) (base : BitVec 64) (totalBytes : Nat)
    (hperm : SameMemPerms s.mem m₂) (hag : AgreeOn s.mem m₂ base totalBytes) :
    ∀ rem e off acc, off + rem * msz.bytes ≤ totalBytes →
      Sve.execLd1Normal.go es msz signed (s.setMem m₂) pgVal (BitVec.ofNat 64 msz.bytes) rem e
        (base + BitVec.ofNat 64 off) acc =
      Sve.execLd1Normal.go es msz signed s pgVal (BitVec.ofNat 64 msz.bytes) rem e
        (base + BitVec.ofNat 64 off) acc
  | 0, _, _, _, _ => rfl
  | k + 1, e, off, acc, hle => by
    unfold Sve.execLd1Normal.go; dsimp only
    have hstep : base + BitVec.ofNat 64 off + BitVec.ofNat 64 msz.bytes =
        base + BitVec.ofNat 64 (off + msz.bytes) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmul : (k + 1) * msz.bytes = k * msz.bytes + msz.bytes := Nat.succ_mul k msz.bytes
    rw [hstep, setMem_mem, canRead_eq_of_samePerms hperm]
    by_cases h1 : Sve.activePredElem pgVal e es.bytes = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead (base + BitVec.ofNat 64 off) msz.bytes) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2]
        rw [readMemElem_eq msz signed (agreeOn_shift (by omega) hag)]
        exact execLd1Normal_go_eq es msz signed s m₂ pgVal base totalBytes hperm hag
          k (e + 1) (off + msz.bytes) _ (by omega)
    · simp only [h1]
      exact execLd1Normal_go_eq es msz signed s m₂ pgVal base totalBytes hperm hag
        k (e + 1) (off + msz.bytes) acc (by omega)

private theorem execLd1rq_goQuad_eq (es : SveElemSize) (s : State) (m₂ : Memory)
    (pgVal : BitVec 256) (base : BitVec 64)
    (hperm : SameMemPerms s.mem m₂) (hag : AgreeOn s.mem m₂ base 16) :
    ∀ rem e off acc, off + rem * es.bytes ≤ 16 →
      Sve.execLd1rq.goQuad es (s.setMem m₂) pgVal (BitVec.ofNat 64 es.bytes) rem e
        (base + BitVec.ofNat 64 off) acc =
      Sve.execLd1rq.goQuad es s pgVal (BitVec.ofNat 64 es.bytes) rem e
        (base + BitVec.ofNat 64 off) acc
  | 0, _, _, _, _ => rfl
  | k + 1, e, off, acc, hle => by
    unfold Sve.execLd1rq.goQuad; dsimp only
    have hstep : base + BitVec.ofNat 64 off + BitVec.ofNat 64 es.bytes =
        base + BitVec.ofNat 64 (off + es.bytes) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmul : (k + 1) * es.bytes = k * es.bytes + es.bytes := Nat.succ_mul k es.bytes
    rw [hstep, setMem_mem, canRead_eq_of_samePerms hperm]
    by_cases h1 : Sve.activePredElem pgVal e es.bytes = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead (base + BitVec.ofNat 64 off) es.bytes) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2]
        rw [readMemElem_eq es false (agreeOn_shift (by omega) hag)]
        exact execLd1rq_goQuad_eq es s m₂ pgVal base hperm hag k (e + 1) (off + es.bytes) _ (by omega)
    · simp only [h1]
      exact execLd1rq_goQuad_eq es s m₂ pgVal base hperm hag k (e + 1) (off + es.bytes) acc (by omega)

private theorem execLdN_goLane_eq (nreg : Nat) (es : SveElemSize) (base : BitVec 64) (s : State) (m₂ : Memory)
    (pgVal : BitVec 256) (r lanes : Nat) (hr : r < nreg)
    (hperm : SameMemPerms s.mem m₂) (hag : AgreeOn s.mem m₂ base (nreg * s.sve.vlBytes))
    (hbound : lanes * es.bytes ≤ s.sve.vlBytes) :
    ∀ rem e acc, e + rem ≤ lanes →
      Sve.execLdN.goLane nreg es base (s.setMem m₂) pgVal r rem e acc =
      Sve.execLdN.goLane nreg es base s pgVal r rem e acc
  | 0, _, _, _ => rfl
  | k + 1, e, acc, hle => by
    unfold Sve.execLdN.goLane; dsimp only
    rw [setMem_mem, canRead_eq_of_samePerms hperm]
    have hoff : (e * nreg + r) * es.bytes + es.bytes ≤ nreg * s.sve.vlBytes := by
      have h1 : e * nreg + r + 1 ≤ (e + 1) * nreg := by
        rw [Nat.succ_mul]; omega
      have h2 : (e + 1) * nreg ≤ lanes * nreg := Nat.mul_le_mul_right nreg (by omega)
      have h3 : (e * nreg + r) * es.bytes + es.bytes = (e * nreg + r + 1) * es.bytes := by
        rw [Nat.succ_mul]
      rw [h3]
      calc (e * nreg + r + 1) * es.bytes
          ≤ (lanes * nreg) * es.bytes := Nat.mul_le_mul_right es.bytes (Nat.le_trans h1 h2)
        _ = nreg * (lanes * es.bytes) := by rw [Nat.mul_comm lanes nreg, Nat.mul_assoc]
        _ ≤ nreg * s.sve.vlBytes := Nat.mul_le_mul_left nreg hbound
    by_cases h1 : Sve.activePredElem pgVal e es.bytes = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead (base + BitVec.ofNat 64 ((e * nreg + r) * es.bytes)) es.bytes) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2]
        rw [readMemElem_eq es false (agreeOn_shift hoff hag)]
        exact execLdN_goLane_eq nreg es base s m₂ pgVal r lanes hr hperm hag hbound k (e + 1) _ (by omega)
    · simp only [h1]
      exact execLdN_goLane_eq nreg es base s m₂ pgVal r lanes hr hperm hag hbound k (e + 1) acc (by omega)

private theorem execLdN_goRegs_snm (zt : BitVec 5) (f₁ f₂ : Nat → Option (BitVec 2048)) :
    ∀ rem r (st₁ st₂ : State),
      SameNonMem st₁ st₂ →
      (∀ k, r ≤ k → k < r + rem → f₁ k = f₂ k) →
      match Sve.execLdN.goRegs zt f₁ rem r st₁, Sve.execLdN.goRegs zt f₂ rem r st₂ with
      | none, none => True
      | some a, some b => SameNonMem a b
      | _, _ => False
  | 0, _, _, _, hsnm, _ => hsnm
  | k + 1, r, st₁, st₂, hsnm, hf => by
    unfold Sve.execLdN.goRegs
    have hfr : f₁ r = f₂ r := hf r (Nat.le_refl _) (by omega)
    rw [hfr]
    cases f₂ r with
    | none => trivial
    | some v =>
      refine execLdN_goRegs_snm zt f₁ f₂ k (r + 1) _ _ ?_ (fun j h1 h2 => hf j (by omega) (by omega))
      unfold SameNonMem at hsnm ⊢
      simpa [CpuState.writeZReg, CpuState.setMem] using congrArg (fun st => st.writeZReg (zt + BitVec.ofNat 5 r) v) hsnm

private theorem goGatherSV_eq (msz : SveElemSize) (signed offSigned offIs64 : Bool)
    (es : SveElemSize) (s : State) (m₂ : Memory) (pgVal : BitVec 256) (base : BitVec 64)
    (zmVal : BitVec 2048) (scale lanes : Nat)
    (hperm : SameMemPerms s.mem m₂)
    (hag : ∀ e, e < lanes → Sve.activePredElem pgVal e es.bytes = true →
      AgreeOn s.mem m₂ (base + ((if offIs64 then Sve.getZLane64 zmVal e es.bits
        else if offSigned then (Sve.getZLane64 zmVal e es.bits).truncate 32 |>.signExtend 64
        else (Sve.getZLane64 zmVal e es.bits).truncate 32 |>.zeroExtend 64) <<< scale)) msz.bytes) :
    ∀ rem e acc, e + rem ≤ lanes →
      Sve.execMemOrCtrl?.goGatherSV (s.setMem m₂) msz signed offSigned offIs64
        es pgVal base zmVal scale rem e acc =
      Sve.execMemOrCtrl?.goGatherSV s msz signed offSigned offIs64
        es pgVal base zmVal scale rem e acc
  | 0, _, _, _ => rfl
  | k + 1, e, acc, hle => by
    unfold Sve.execMemOrCtrl?.goGatherSV; dsimp only
    rw [setMem_mem, canRead_eq_of_samePerms hperm]
    by_cases ha : Sve.activePredElem pgVal e es.bytes = true
    · simp only [ha, ↓reduceIte]
      by_cases hr : (!s.mem.canRead (base + ((if offIs64 then Sve.getZLane64 zmVal e es.bits
          else if offSigned then (Sve.getZLane64 zmVal e es.bits).truncate 32 |>.signExtend 64
          else (Sve.getZLane64 zmVal e es.bits).truncate 32 |>.zeroExtend 64) <<< scale)) msz.bytes) = true
      · simp only [hr, ↓reduceIte]
      · simp only [hr]
        rw [readMemElem_eq msz signed (hag e (by omega) ha)]
        exact goGatherSV_eq msz signed offSigned offIs64 es s m₂ pgVal base zmVal scale lanes hperm hag
          k (e + 1) _ (by omega)
    · simp only [ha]
      exact goGatherSV_eq msz signed offSigned offIs64 es s m₂ pgVal base zmVal scale lanes hperm hag
        k (e + 1) _ (by omega)

private theorem goGatherVI_eq (is64 : Bool) (msz es : SveElemSize) (signed : Bool)
    (s : State) (m₂ : Memory) (pgVal : BitVec 256) (znVal : BitVec 2048) (immOff : BitVec 64)
    (lanes : Nat) (hperm : SameMemPerms s.mem m₂)
    (hag : ∀ e, e < lanes → Sve.activePredElem pgVal e es.bytes = true →
      AgreeOn s.mem m₂ ((if is64 then Sve.getZLane64 znVal e 64
        else (Sve.getZLane64 znVal e 32).truncate 32 |>.zeroExtend 64) + immOff) msz.bytes) :
    ∀ rem e acc, e + rem ≤ lanes →
      Sve.execMemOrCtrl?.goGatherVI (s.setMem m₂) is64 msz signed
        es pgVal znVal immOff rem e acc =
      Sve.execMemOrCtrl?.goGatherVI s is64 msz signed
        es pgVal znVal immOff rem e acc
  | 0, _, _, _ => rfl
  | k + 1, e, acc, hle => by
    unfold Sve.execMemOrCtrl?.goGatherVI; dsimp only
    rw [setMem_mem, canRead_eq_of_samePerms hperm]
    by_cases ha : Sve.activePredElem pgVal e es.bytes = true
    · simp only [ha, ↓reduceIte]
      by_cases hr : (!s.mem.canRead ((if is64 then Sve.getZLane64 znVal e 64
          else (Sve.getZLane64 znVal e 32).truncate 32 |>.zeroExtend 64) + immOff) msz.bytes) = true
      · simp only [hr, ↓reduceIte]
      · simp only [hr]
        rw [readMemElem_eq msz signed (hag e (by omega) ha)]
        exact goGatherVI_eq is64 msz es signed s m₂ pgVal znVal immOff lanes hperm hag
          k (e + 1) _ (by omega)
    · simp only [ha]
      exact goGatherVI_eq is64 msz es signed s m₂ pgVal znVal immOff lanes hperm hag
        k (e + 1) _ (by omega)

private theorem samePerms_writeMemElem {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (msz : SveElemSize) (addr v : BitVec 64) :
    SameMemPerms (Sve.writeMemElem m₁ msz addr v) (Sve.writeMemElem m₂ msz addr v) := by
  have hw8 : ∀ (x y : Memory) (p : BitVec 64) (b : BitVec 8),
      SameMemPerms x y → SameMemPerms (x.write8 p b) (y.write8 p b) := by
    intro x y p b hxy
    refine ⟨fun a => ?_, fun a => ?_⟩
    · by_cases ha : a = p
      · subst ha
        have hp' := hxy.1 a
        simp only [Mem.perm] at hp'
        simp only [Mem.write8, Mem.perm, ↓reduceIte]
        cases hx : x.cells a with
        | none =>
          cases hy : y.cells a with
          | none => rfl
          | some c =>
            rw [hx, hy] at hp'
            rcases c with ⟨opt, byte⟩
            cases opt with
            | none => rfl
            | some pv => rcases pv with ⟨pm, vm⟩; cases hp'
        | some c =>
          rcases c with ⟨opt₁, byte₁⟩
          cases opt₁ with
          | none =>
            cases hy : y.cells a with
            | none => rfl
            | some d =>
              rw [hx, hy] at hp'
              rcases d with ⟨opt₂, byte₂⟩
              cases opt₂ with
              | none => rfl
              | some pv => rcases pv with ⟨pm, vm⟩; cases hp'
          | some pv₁ =>
            rcases pv₁ with ⟨pm₁, vm₁⟩
            cases hy : y.cells a with
            | none => rw [hx, hy] at hp'; cases hp'
            | some d =>
              rw [hx, hy] at hp'
              rcases d with ⟨opt₂, byte₂⟩
              cases opt₂ with
              | none => cases hp'
              | some pv₂ => rcases pv₂ with ⟨pm₂, vm₂⟩; exact hp'
      · simp only [Mem.write8, Mem.perm, ha, ↓reduceIte]
        exact hxy.1 a
    · by_cases ha : a = p
      · subst ha
        have htrue : ∀ (z : Memory), (z.write8 a b).metaReadable a = true := by
          intro z
          simp only [Mem.write8, Mem.metaReadable, ↓reduceIte]
          cases z.cells a with
          | none => rfl
          | some c =>
            rcases c with ⟨opt, byte⟩
            cases opt with
            | none => rfl
            | some pv => rcases pv with ⟨pm, vm⟩; rfl
        exact (htrue x).trans (htrue y).symm
      · simp only [Mem.write8, Mem.metaReadable, ha, ↓reduceIte]
        exact hxy.2 a
  cases msz with
  | B8 => exact hw8 _ _ _ _ hp
  | H16 => exact hw8 _ _ _ _ (hw8 _ _ _ _ hp)
  | S32 => exact hw8 _ _ _ _ (hw8 _ _ _ _ (hw8 _ _ _ _ (hw8 _ _ _ _ hp)))
  | D64 => exact hw8 _ _ _ _ (hw8 _ _ _ _ (hw8 _ _ _ _ (hw8 _ _ _ _
      (hw8 _ _ _ _ (hw8 _ _ _ _ (hw8 _ _ _ _ (hw8 _ _ _ _ hp)))))))

private theorem execSt1_go_isSome_eq (es msz : SveElemSize) (pgVal : BitVec 256)
    (srcVal : BitVec 2048) (step : BitVec 64) :
    ∀ rem e curAddr (m₁ m₂ : Memory), SameMemPerms m₁ m₂ →
      (Sve.execSt1.go es msz pgVal srcVal step rem e curAddr m₂).isSome =
      (Sve.execSt1.go es msz pgVal srcVal step rem e curAddr m₁).isSome
  | 0, _, _, _, _, _ => rfl
  | k + 1, e, curAddr, m₁, m₂, hp => by
    unfold Sve.execSt1.go; dsimp only
    rw [canWrite_eq_of_samePerms hp]
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte]
      by_cases hcw : (!m₁.canWrite curAddr msz.bytes) = true
      · simp only [hcw, ↓reduceIte]
      · simp only [hcw]
        exact execSt1_go_isSome_eq es msz pgVal srcVal step k (e + 1) _ _ _
          (samePerms_writeMemElem hp msz curAddr _)
    · simp only [hact]
      exact execSt1_go_isSome_eq es msz pgVal srcVal step k (e + 1) _ m₁ m₂ hp

private theorem execStN_goReg_same (es : SveElemSize) (zt : BitVec 5) (s : State) (m₂ : Memory)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ remR r e curAddr (cm₁ cm₂ : Memory), SameMemPerms cm₁ cm₂ →
      match Sve.execStN.goReg es zt s pgVal step remR r e curAddr cm₁,
            Sve.execStN.goReg es zt (s.setMem m₂) pgVal step remR r e curAddr cm₂ with
      | none, none => True
      | some (a₁, addr₁), some (a₂, addr₂) => SameMemPerms a₁ a₂ ∧ addr₁ = addr₂
      | _, _ => False
  | 0, _, _, _, _, _, hp => ⟨hp, rfl⟩
  | k + 1, r, e, curAddr, cm₁, cm₂, hp => by
    unfold Sve.execStN.goReg; dsimp only
    rw [canWrite_eq_of_samePerms hp]
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte]
      by_cases hcw : (!cm₁.canWrite curAddr es.bytes) = true
      · simp only [hcw, ↓reduceIte]
      · simp only [hcw]
        exact execStN_goReg_same es zt s m₂ pgVal step k (r + 1) e _ _ _
          (samePerms_writeMemElem hp es curAddr _)
    · simp only [hact]
      exact execStN_goReg_same es zt s m₂ pgVal step k (r + 1) e _ cm₁ cm₂ hp

private theorem execStN_goLane_isSome_eq (nreg : Nat) (es : SveElemSize) (zt : BitVec 5)
    (s : State) (m₂ : Memory) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ remE e curAddr (cm₁ cm₂ : Memory), SameMemPerms cm₁ cm₂ →
      (Sve.execStN.goLane nreg es zt (s.setMem m₂) pgVal step remE e curAddr cm₂).isSome =
      (Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr cm₁).isSome
  | 0, _, _, _, _, _ => rfl
  | k + 1, e, curAddr, cm₁, cm₂, hp => by
    unfold Sve.execStN.goLane
    have hreg := execStN_goReg_same es zt s m₂ pgVal step nreg 0 e curAddr cm₁ cm₂ hp
    cases h1 : Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr cm₁ with
    | none =>
      cases h2 : Sve.execStN.goReg es zt (s.setMem m₂) pgVal step nreg 0 e curAddr cm₂ with
      | none => rfl
      | some _ => simp only [h1, h2] at hreg
    | some p₁ =>
      rcases p₁ with ⟨a₁, addr₁⟩
      cases h2 : Sve.execStN.goReg es zt (s.setMem m₂) pgVal step nreg 0 e curAddr cm₂ with
      | none => simp only [h1, h2] at hreg
      | some p₂ =>
        rcases p₂ with ⟨a₂, addr₂⟩
        simp only [h1, h2] at hreg
        rcases hreg with ⟨hp', rfl⟩
        exact execStN_goLane_isSome_eq nreg es zt s m₂ pgVal step k (e + 1) _ _ _ hp'

private theorem goScatterSV_same (msz : SveElemSize) (offSigned offIs64 : Bool) (es : SveElemSize)
    (pgVal : BitVec 256) (base : BitVec 64) (zmVal ztVal : BitVec 2048) (scale : Nat) :
    ∀ rem e (cm₁ cm₂ : Memory), SameMemPerms cm₁ cm₂ →
      match Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e cm₁,
            Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e cm₂ with
      | .error e₁, .error e₂ => e₁ = e₂
      | .ok _, .ok _ => True
      | _, _ => False
  | 0, _, _, _, _ => trivial
  | k + 1, e, cm₁, cm₂, hp => by
    unfold Sve.execMemOrCtrl?.goScatterSV; dsimp only
    rw [canWrite_eq_of_samePerms hp]
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte]
      cases hcw : cm₁.canWrite _ msz.bytes
      · simp only [Bool.not_false, ↓reduceIte]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact goScatterSV_same msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) _ _
          (samePerms_writeMemElem hp msz _ _)
    · simp only [hact]
      exact goScatterSV_same msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) cm₁ cm₂ hp

private theorem goScatterVI_same (is64 : Bool) (msz es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ rem e (cm₁ cm₂ : Memory), SameMemPerms cm₁ cm₂ →
      match Sve.execMemOrCtrl?.goScatterVI is64 msz es pgVal znVal ztVal immOff rem e cm₁,
            Sve.execMemOrCtrl?.goScatterVI is64 msz es pgVal znVal ztVal immOff rem e cm₂ with
      | .error e₁, .error e₂ => e₁ = e₂
      | .ok _, .ok _ => True
      | _, _ => False
  | 0, _, _, _, _ => trivial
  | k + 1, e, cm₁, cm₂, hp => by
    unfold Sve.execMemOrCtrl?.goScatterVI; dsimp only
    rw [canWrite_eq_of_samePerms hp]
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte]
      cases hcw : cm₁.canWrite _ msz.bytes
      · simp only [Bool.not_false, ↓reduceIte]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact goScatterVI_same is64 msz es pgVal znVal ztVal immOff k (e + 1) _ _
          (samePerms_writeMemElem hp msz _ _)
    · simp only [hact]
      exact goScatterVI_same is64 msz es pgVal znVal ztVal immOff k (e + 1) cm₁ cm₂ hp

private theorem sve_read_footprint (op : SveInstr) (s s' : State) (m₂ : Memory)
    (hperm : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (instEffectsBase s s' (.sve op)) a →
      s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execSveInst op s) (execSveInst op (s.setMem m₂)) := by
  have hsp_eq : (s.setMem m₂).spAligned = s.spAligned := rfl
  have hreg_eq : ∀ r, (s.setMem m₂).readReg64 r = s.readReg64 r := fun _ => rfl
  have hpreg_eq : ∀ p, (s.setMem m₂).readPReg p = s.readPReg p := fun _ => rfl
  have hzreg_eq : ∀ z, (s.setMem m₂).readZReg z = s.readZReg z := fun _ => rfl
  have hffr_eq : (s.setMem m₂).readFfr = s.readFfr := rfl
  have hsve_eq : (s.setMem m₂).sve = s.sve := rfl
  have hmc : match Sve.execMemOrCtrl? op s, Sve.execMemOrCtrl? op (s.setMem m₂) with
      | none, none => True
      | some a, some b => SameNonMem a b
      | _, _ => False := by
    cases op with
    | ldrZ zt rn imm9 =>
      dsimp only [instEffectsBase] at hag
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hsve_eq, setMem_mem, canRead_eq_of_samePerms hperm]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        by_cases hcr : (!s.mem.canRead (s.readReg64 (Reg.fromSPBits rn) +
            imm9.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes) s.sve.vlBytes) = true
        · simp only [hcr, ↓reduceIte]; rfl
        · simp only [hcr, readMemZ_eq ha]; rfl
    | strZ zt rn imm9 =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hsve_eq, setMem_mem, canWrite_eq_of_samePerms hperm]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        by_cases hcw : (!s.mem.canWrite (s.readReg64 (Reg.fromSPBits rn) +
            imm9.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes) s.sve.vlBytes) = true
        · simp only [hcw, ↓reduceIte]; rfl
        · simp only [hcw]; exact snm_advancePC (snm_setMem_l (snm_setMem_r snm_refl))
    | ldrP pt rn imm9 =>
      dsimp only [instEffectsBase] at hag
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hsve_eq, setMem_mem, canRead_eq_of_samePerms hperm]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        by_cases hcr : (!s.mem.canRead (s.readReg64 (Reg.fromSPBits rn) +
            imm9.signExtend 64 * BitVec.ofNat 64 s.sve.plBytes) s.sve.plBytes) = true
        · simp only [hcr, ↓reduceIte]; rfl
        · simp only [hcr, readMemP_eq ha]; rfl
    | strP pt rn imm9 =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hsve_eq, setMem_mem, canWrite_eq_of_samePerms hperm]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        by_cases hcw : (!s.mem.canWrite (s.readReg64 (Reg.fromSPBits rn) +
            imm9.signExtend 64 * BitVec.ofNat 64 s.sve.plBytes) s.sve.plBytes) = true
        · simp only [hcw, ↓reduceIte]; rfl
        · simp only [hcw]; exact snm_advancePC (snm_setMem_l (snm_setMem_r snm_refl))
    | ld1Imm kind es msz signed pg rn zt imm4 =>
      dsimp only [instEffectsBase] at hag
      dsimp only [Sve.execMemOrCtrl?]
      cases kind with
      | firstFault | nonFault => rfl
      | normal | nonTemporal =>
        have ha := agreeOn_of_mem hag (List.Mem.head _)
        simp only [hsp_eq, hreg_eq, hsve_eq]
        by_cases hsp : (rn == 31#5 && !s.spAligned) = true
        · simp only [hsp, ↓reduceIte]; rfl
        · simp only [hsp]
          have h0 : s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * BitVec.ofNat 64 (es.lanes s.sve.vlBytes * msz.bytes) =
              s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * BitVec.ofNat 64 (es.lanes s.sve.vlBytes * msz.bytes) + BitVec.ofNat 64 0 := by simp
          unfold Sve.execLd1 Sve.execLd1Normal; dsimp only
          simp only [hsve_eq, hpreg_eq]
          have hgo := execLd1Normal_go_eq es msz signed s m₂ (s.readPReg (pg.zeroExtend 4)) _ _ hperm ha
            (es.lanes s.sve.vlBytes) 0 0 0#2048 (by omega)
          rw [← h0] at hgo
          rw [hgo]
          cases Sve.execLd1Normal.go es msz signed s _ _ _ 0 _ 0#2048 <;> rfl
    | ld1Reg kind es msz signed pg rn rm zt =>
      dsimp only [instEffectsBase] at hag
      dsimp only [Sve.execMemOrCtrl?]
      cases kind with
      | firstFault | nonFault => rfl
      | normal | nonTemporal =>
        have ha := agreeOn_of_mem hag (List.Mem.head _)
        simp only [hsp_eq, hreg_eq]
        by_cases hsp : (rn == 31#5 && !s.spAligned) = true
        · simp only [hsp, ↓reduceIte]; rfl
        · simp only [hsp]
          have h0 : s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< msz.shift) =
              s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< msz.shift) + BitVec.ofNat 64 0 := by simp
          unfold Sve.execLd1 Sve.execLd1Normal; dsimp only
          simp only [hsve_eq, hpreg_eq]
          have hgo := execLd1Normal_go_eq es msz signed s m₂ (s.readPReg (pg.zeroExtend 4)) _ _ hperm ha
            (es.lanes s.sve.vlBytes) 0 0 0#2048 (by omega)
          rw [← h0] at hgo
          rw [hgo]
          cases Sve.execLd1Normal.go es msz signed s _ _ _ 0 _ 0#2048 <;> rfl
    | st1Imm _ es msz pg rn zt imm4 =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hsve_eq]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        unfold Sve.execSt1; dsimp only
        simp only [hsve_eq, hpreg_eq, hzreg_eq, setMem_mem]
        have his := execSt1_go_isSome_eq es msz (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
            (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0
            (s.readReg64 (Reg.fromSPBits rn) +
              imm4.signExtend 64 * BitVec.ofNat 64 (es.lanes s.sve.vlBytes * msz.bytes))
            s.mem m₂ hperm
        cases h1 : Sve.execSt1.go es msz _ _ _ _ 0 _ s.mem <;>
          cases h2 : Sve.execSt1.go es msz _ _ _ _ 0 _ m₂ <;>
          simp only [h1, h2] at his <;> first | rfl | cases his
    | st1Reg _ es msz pg rn rm zt =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        unfold Sve.execSt1; dsimp only
        simp only [hsve_eq, hpreg_eq, hzreg_eq, setMem_mem]
        have his := execSt1_go_isSome_eq es msz (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
            (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0
            (s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< msz.shift))
            s.mem m₂ hperm
        cases h1 : Sve.execSt1.go es msz _ _ _ _ 0 _ s.mem <;>
          cases h2 : Sve.execSt1.go es msz _ _ _ _ 0 _ m₂ <;>
          simp only [h1, h2] at his <;> first | rfl | cases his
    | ld1r es msz signed pg rn zt imm6 =>
      dsimp only [instEffectsBase] at hag
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hpreg_eq, hsve_eq, setMem_mem, canRead_eq_of_samePerms hperm]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        by_cases hact : (!Sve.anyActivePred (s.readPReg (pg.zeroExtend 4)) (es.lanes s.sve.vlBytes) es.bytes) = true
        · simp only [hact, ↓reduceIte]; rfl
        · simp only [hact]
          by_cases hcr : (!s.mem.canRead (s.readReg64 (Reg.fromSPBits rn) +
              BitVec.ofNat 64 (imm6.toNat * msz.bytes)) msz.bytes) = true
          · simp only [hcr, ↓reduceIte]; rfl
          · simp only [hcr, readMemElem_eq msz signed ha]; rfl
    | ld1rqImm es pg rn zt imm4 =>
      dsimp only [instEffectsBase] at hag
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        unfold Sve.execLd1rq; dsimp only
        simp only [hpreg_eq]
        have h0 : s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * 16#64 =
            s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * 16#64 + BitVec.ofNat 64 0 := by simp
        have hgo := execLd1rq_goQuad_eq es s m₂ (s.readPReg (pg.zeroExtend 4)) _ hperm ha
          (16 / es.bytes) 0 0 0#128 (by have := Nat.div_mul_le_self 16 es.bytes; omega)
        rw [← h0] at hgo
        rw [hgo]
        cases Sve.execLd1rq.goQuad es s _ _ _ 0 _ 0#128 <;> rfl
    | ld1rqReg es pg rn rm zt =>
      dsimp only [instEffectsBase] at hag
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        unfold Sve.execLd1rq; dsimp only
        simp only [hpreg_eq]
        have h0 : s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< es.shift) =
            s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< es.shift) + BitVec.ofNat 64 0 := by simp
        have hgo := execLd1rq_goQuad_eq es s m₂ (s.readPReg (pg.zeroExtend 4)) _ hperm ha
          (16 / es.bytes) 0 0 0#128 (by have := Nat.div_mul_le_self 16 es.bytes; omega)
        rw [← h0] at hgo
        rw [hgo]
        cases Sve.execLd1rq.goQuad es s _ _ _ 0 _ 0#128 <;> rfl
    | ldNImm nreg es pg rn zt imm4 =>
      dsimp only [instEffectsBase] at hag
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hsve_eq]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        unfold Sve.execLdN; dsimp only
        simp only [hsve_eq, hpreg_eq]
        have hregs := execLdN_goRegs_snm zt
          (fun r => Sve.execLdN.goLane nreg es _ s (s.readPReg (pg.zeroExtend 4)) r (es.lanes s.sve.vlBytes) 0 0#2048)
          (fun r => Sve.execLdN.goLane nreg es _ (s.setMem m₂) (s.readPReg (pg.zeroExtend 4)) r (es.lanes s.sve.vlBytes) 0 0#2048)
          nreg 0 s (s.setMem m₂) (snm_setMem_r snm_refl)
          (fun r _ hr => (execLdN_goLane_eq nreg es _ s m₂ _ r (es.lanes s.sve.vlBytes) (by omega)
            hperm ha (Nat.div_mul_le_self _ _) (es.lanes s.sve.vlBytes) 0 0#2048 (by omega)).symm)
        cases h1 : Sve.execLdN.goRegs zt _ nreg 0 s with
        | none =>
          cases h2 : Sve.execLdN.goRegs zt _ nreg 0 (s.setMem m₂) with
          | none => rfl
          | some _ => simp only [h1, h2] at hregs
        | some a₁ =>
          cases h2 : Sve.execLdN.goRegs zt _ nreg 0 (s.setMem m₂) with
          | none => simp only [h1, h2] at hregs
          | some a₂ => simp only [h1, h2] at hregs; exact snm_advancePC hregs
    | ldNReg nreg es pg rn rm zt =>
      dsimp only [instEffectsBase] at hag
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        unfold Sve.execLdN; dsimp only
        simp only [hsve_eq, hpreg_eq]
        have hregs := execLdN_goRegs_snm zt
          (fun r => Sve.execLdN.goLane nreg es _ s (s.readPReg (pg.zeroExtend 4)) r (es.lanes s.sve.vlBytes) 0 0#2048)
          (fun r => Sve.execLdN.goLane nreg es _ (s.setMem m₂) (s.readPReg (pg.zeroExtend 4)) r (es.lanes s.sve.vlBytes) 0 0#2048)
          nreg 0 s (s.setMem m₂) (snm_setMem_r snm_refl)
          (fun r _ hr => (execLdN_goLane_eq nreg es _ s m₂ _ r (es.lanes s.sve.vlBytes) (by omega)
            hperm ha (Nat.div_mul_le_self _ _) (es.lanes s.sve.vlBytes) 0 0#2048 (by omega)).symm)
        cases h1 : Sve.execLdN.goRegs zt _ nreg 0 s with
        | none =>
          cases h2 : Sve.execLdN.goRegs zt _ nreg 0 (s.setMem m₂) with
          | none => rfl
          | some _ => simp only [h1, h2] at hregs
        | some a₁ =>
          cases h2 : Sve.execLdN.goRegs zt _ nreg 0 (s.setMem m₂) with
          | none => simp only [h1, h2] at hregs
          | some a₂ => simp only [h1, h2] at hregs; exact snm_advancePC hregs
    | stNImm nreg es pg rn zt imm4 =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hsve_eq]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        unfold Sve.execStN; dsimp only
        simp only [hsve_eq, hpreg_eq, setMem_mem]
        have his := execStN_goLane_isSome_eq nreg es zt s m₂ (s.readPReg (pg.zeroExtend 4))
            (BitVec.ofNat 64 es.bytes) (es.lanes s.sve.vlBytes) 0
            (s.readReg64 (Reg.fromSPBits rn) +
              imm4.signExtend 64 * BitVec.ofNat 64 (nreg * s.sve.vlBytes))
            s.mem m₂ hperm
        cases h1 : Sve.execStN.goLane nreg es zt s _ _ _ 0 _ s.mem <;>
          cases h2 : Sve.execStN.goLane nreg es zt (s.setMem m₂) _ _ _ 0 _ m₂ <;>
          simp only [h1, h2] at his <;> first | rfl | cases his
    | stNReg nreg es pg rn rm zt =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        unfold Sve.execStN; dsimp only
        simp only [hsve_eq, hpreg_eq, setMem_mem]
        have his := execStN_goLane_isSome_eq nreg es zt s m₂ (s.readPReg (pg.zeroExtend 4))
            (BitVec.ofNat 64 es.bytes) (es.lanes s.sve.vlBytes) 0
            (s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< es.shift))
            s.mem m₂ hperm
        cases h1 : Sve.execStN.goLane nreg es zt s _ _ _ 0 _ s.mem <;>
          cases h2 : Sve.execStN.goLane nreg es zt (s.setMem m₂) _ _ _ 0 _ m₂ <;>
          simp only [h1, h2] at his <;> first | rfl | cases his
    | ld1GatherScalarVec is64 msz signed firstFault scaled offSigned offIs64 pg rn zm zt =>
      dsimp only [instEffectsBase] at hag
      dsimp only [Sve.execMemOrCtrl?]
      cases firstFault with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hag ⊢
        simp only [hsp_eq, hreg_eq, hpreg_eq, hzreg_eq, hsve_eq]
        by_cases hsp : (rn == 31#5 && !s.spAligned) = true
        · simp only [hsp, ↓reduceIte]; rfl
        · simp only [hsp]
          have hgo := goGatherSV_eq msz signed offSigned offIs64
            (if is64 then .D64 else .S32) s m₂ (s.readPReg (pg.zeroExtend 4))
            (s.readReg64 (Reg.fromSPBits rn)) (s.readZReg zm) (if scaled then msz.shift else 0)
            ((if is64 then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) hperm
            (fun e he hact => agreeOn_of_mem hag (List.Mem.tail _ (List.mem_filterMap.mpr
              ⟨e, List.mem_range.mpr he, by simp [hact]⟩)))
            ((if is64 then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) 0 0#2048 (by omega)
          rw [hgo]
          cases Sve.execMemOrCtrl?.goGatherSV s msz signed offSigned offIs64 _ _ _ _ _ _ 0 0#2048 <;> rfl
    | ld1GatherVecImm is64 msz signed firstFault pg zn zt imm5 =>
      dsimp only [instEffectsBase] at hag
      dsimp only [Sve.execMemOrCtrl?]
      cases firstFault with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hag ⊢
        simp only [hpreg_eq, hzreg_eq, hsve_eq]
        have hgo := goGatherVI_eq is64 msz (if is64 then .D64 else .S32) signed
          s m₂ (s.readPReg (pg.zeroExtend 4)) (s.readZReg zn) (BitVec.ofNat 64 (imm5.toNat * msz.bytes))
          ((if is64 then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) hperm
          (fun e he hact => agreeOn_of_mem hag (List.Mem.tail _ (List.mem_filterMap.mpr
            ⟨e, List.mem_range.mpr he, by simp [hact]⟩)))
          ((if is64 then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) 0 0#2048 (by omega)
        rw [hgo]
        cases Sve.execMemOrCtrl?.goGatherVI s is64 msz signed _ _ _ _ _ 0 0#2048 <;> rfl
    | st1ScatterScalarVec is64 msz scaled offSigned offIs64 pg rn zm zt =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hsp_eq, hreg_eq, hpreg_eq, hzreg_eq, hsve_eq, setMem_mem]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp]
        have hs := goScatterSV_same msz offSigned offIs64 (if is64 then .D64 else .S32)
          (s.readPReg (pg.zeroExtend 4)) (s.readReg64 (Reg.fromSPBits rn)) (s.readZReg zm) (s.readZReg zt)
          (if scaled then msz.shift else 0) ((if is64 then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) 0 s.mem m₂ hperm
        cases h1 : Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 _ _ _ _ _ _ _ 0 s.mem with
        | error _ =>
          cases h2 : Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 _ _ _ _ _ _ _ 0 m₂ with
          | error _ => simp only [h1, h2] at hs; rw [hs]; rfl
          | ok _ => simp only [h1, h2] at hs
        | ok _ =>
          cases h2 : Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 _ _ _ _ _ _ _ 0 m₂ with
          | error _ => simp only [h1, h2] at hs
          | ok _ => rfl
    | st1ScatterVecImm is64 msz pg zn zt imm5 =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [hpreg_eq, hzreg_eq, hsve_eq, setMem_mem]
      have hs := goScatterVI_same is64 msz (if is64 then .D64 else .S32)
        (s.readPReg (pg.zeroExtend 4)) (s.readZReg zn) (s.readZReg zt)
        (BitVec.ofNat 64 (imm5.toNat * msz.bytes)) ((if is64 then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) 0 s.mem m₂ hperm
      cases h1 : Sve.execMemOrCtrl?.goScatterVI is64 msz _ _ _ _ _ _ 0 s.mem with
      | error _ =>
        cases h2 : Sve.execMemOrCtrl?.goScatterVI is64 msz _ _ _ _ _ _ 0 m₂ with
        | error _ => simp only [h1, h2] at hs; rw [hs]; rfl
        | ok _ => simp only [h1, h2] at hs
      | ok _ =>
        cases h2 : Sve.execMemOrCtrl?.goScatterVI is64 msz _ _ _ _ _ _ 0 m₂ with
        | error _ => simp only [h1, h2] at hs
        | ok _ => rfl
    | ptrue _ setFlags _ _ | predLogic _ setFlags _ _ _ _ _ | predBrk _ setFlags _ _ _ _
    | predBrkp _ setFlags _ _ _ _ | predBrkn setFlags _ _ _ =>
      cases setFlags <;> (dsimp only [Sve.execMemOrCtrl?]; rfl)
    | rdffr pred setFlags _ =>
      cases pred <;> cases setFlags <;> (dsimp only [Sve.execMemOrCtrl?]; rfl)
    | _ => dsimp only [Sve.execMemOrCtrl?]; all_goals (first | trivial | rfl)
  have har_map : Sve.execArith? op (s.setMem m₂) = (Sve.execArith? op s).map (·.setMem m₂) := by
    cases op <;> dsimp only [Sve.execArith?] <;>
      (try simp only [hpreg_eq]) <;> (try simp only [hsve_eq]) <;>
      repeat (first | rfl | split)
  have hfp_map : Sve.execFp? op (s.setMem m₂) = (Sve.execFp? op s).map (·.setMem m₂) := by
    cases op <;> dsimp only [Sve.execFp?] <;>
      repeat (first | rfl | split)
  unfold execSveInst
  cases h1 : Sve.execMemOrCtrl? op s with
  | some a₁ =>
    cases h2 : Sve.execMemOrCtrl? op (s.setMem m₂) with
    | some a₂ => simp only [h1, h2] at hmc; exact hmc
    | none => simp only [h1, h2] at hmc
  | none =>
    cases h2 : Sve.execMemOrCtrl? op (s.setMem m₂) with
    | some _ => simp only [h1, h2] at hmc
    | none =>
      rw [har_map]
      cases Sve.execArith? op s with
      | some a₁ => rfl
      | none =>
        rw [hfp_map]
        cases Sve.execFp? op s with
        | some a₁ => rfl
        | none => exact snm_setMem_r snm_refl

theorem execInstPure_read_footprint (inst : Instr) (s s' : State) (m₂ : Memory)
    (hperm : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (instEffectsBase s s' inst) a → s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execInstPure inst s) (execInstPure inst (s.setMem m₂)) := by
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure, execLdr]
    simp only [checkAddrSPAligned_setMem, evalAddrMode_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkAddrSPAligned s addr; · snm_close
    cases hcr : s.mem.canRead (evalAddrMode s addr).1 sz.bytes; · snm_close
    simp only [hsp, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    rw [readSized_eq sz signed (agreeOn_of_mem hag (List.Mem.head _))]
    cases (evalAddrMode s addr).2 <;> snm_close
  | ldrLit w signed rt offset =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure, execLdrLit]
    simp only [setMem_pc, setMem_mem, canRead_eq_of_samePerms hperm]
    cases hcr : s.mem.canRead (s.pc + offset) (if signed then MemWidth.W32 else (w : MemWidth)).bytes
    · snm_close
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      rw [readSized_eq _ signed (agreeOn_of_mem hag (List.Mem.head _))]
      snm_close
  | ldp w signed rt1 rt2 addr =>
    exact execLdp_snm w signed rt1 rt2 addr s s' m₂ hperm hag
  | ldnp sz rn rt1 rt2 offset =>
    dsimp only [execInstPure]
    dsimp only [instEffectsBase] at hag
    cases sz
    · exact execLdp_snm .W32 false rt1 rt2 (.Offset rn offset) s s' m₂ hperm hag
    · exact execLdp_snm .W32 false rt1 rt2 (.Offset rn offset) s s' m₂ hperm hag
    · exact execLdp_snm .W32 false rt1 rt2 (.Offset rn offset) s s' m₂ hperm hag
    · exact execLdp_snm .W64 false rt1 rt2 (.Offset rn offset) s s' m₂ hperm hag
  | ldarStlr sz isLoad rn rt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn
    · simp only [Bool.not_false, ↓reduceIte]; exact snm_setStatus (snm_setMem_r snm_refl) rfl
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact snm_setStatus (snm_setMem_r snm_refl) rfl
    cases isLoad
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact snm_ite rfl (snm_setStatus (snm_setMem_r snm_refl) rfl)
        (snm_advancePC (snm_setMem_l (snm_setMem_r (snm_setMem_r snm_refl))))
    · cases hcr : s.mem.canRead (s.readReg64 rn) sz.bytes
      · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact snm_setStatus (snm_setMem_r snm_refl) rfl
      simp only [hsp, hal, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      rw [readSized_eq sz false (agreeOn_of_mem hag (List.Mem.head _))]
      exact snm_advancePC (snm_writeReg (snm_setMem_r snm_refl) rfl)
  | ldxr sz acq rn rt | ldapr sz rn rt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hal : sz.isAligned (s.readReg64 rn); · snm_close
    cases hcr : s.mem.canRead (s.readReg64 rn) sz.bytes; · snm_close
    simp only [hsp, hal, hcr, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    rw [readSized_eq sz false (agreeOn_of_mem hag (List.Mem.head _))]
    snm_close
  | ldxp sz acq rn rt rt2 =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hal : (s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64
    · have hne : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true := by
        simp [bne, hal]
      simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; snm_close
    · have hne : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = false := by
        simp [bne, hal]
      simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hcr : s.mem.canRead (s.readReg64 rn) (2 * sz.bytes); · snm_close
      simp only [hsp, hal, hcr, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      rw [readSized_eq sz false (agreeOn_of_mem hag (List.Mem.head _)),
          readSized_eq sz false (agreeOn_of_mem hag (List.Mem.tail _ (List.Mem.head _)))]
      snm_close
  | cas sz acq rel rs rn rt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hal : sz.isAligned (s.readReg64 rn); · snm_close
    cases hcrw : (s.mem.canRead (s.readReg64 rn) sz.bytes && s.mem.canWrite (s.readReg64 rn) sz.bytes)
    · snm_close
    · simp only [hsp, hal, hcrw, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      have ha : AgreeOn s.mem m₂ (s.readReg64 rn) sz.bytes := by
        apply agreeOn_of_mem hag
        cases sz <;> (dsimp only [MemWidth.bytes]; split <;> exact List.Mem.head _)
      rw [readSized_eq sz false ha]
      exact snm_advancePC (snm_writeReg (snm_ite rfl
        (snm_setMem_l (snm_setMem_r (snm_setMem_r snm_refl)))
        (snm_setMem_r snm_refl)) rfl)
  | casp sz acq rel rs rs2 rn rt rt2 =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, readReg_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hal : (s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64
    · have hne : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true := by
        simp [bne, hal]
      simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; snm_close
    · have hne : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = false := by
        simp [bne, hal]
      simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hcrw : (s.mem.canRead (s.readReg64 rn) (2 * sz.bytes) &&
          s.mem.canWrite (s.readReg64 rn) (2 * sz.bytes))
      · snm_close
      · simp only [hsp, hal, hcrw, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hag ⊢
        have h1 : AgreeOn s.mem m₂ (s.readReg64 rn) sz.bytes := by
          apply agreeOn_of_mem hag
          cases sz <;> (dsimp only [MemWidth.bytes]; split <;> exact List.Mem.head _)
        have h2 : AgreeOn s.mem m₂ (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) sz.bytes := by
          apply agreeOn_of_mem hag
          cases sz <;> (dsimp only [MemWidth.bytes]; split <;> exact List.Mem.tail _ (List.Mem.head _))
        rw [readSized_eq sz false h1, readSized_eq sz false h2]
        exact snm_advancePC (snm_writeReg (snm_writeReg (snm_ite rfl
          (snm_setMem_l (snm_setMem_r (snm_setMem_r snm_refl)))
          (snm_setMem_r snm_refl)) rfl) rfl)
  | atomicRmw op sz acq rel rs rn rt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn
    · simp only [Bool.not_false, ↓reduceIte]; exact snm_setStatus (snm_setMem_r snm_refl) rfl
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact snm_setStatus (snm_setMem_r snm_refl) rfl
    cases hcrw : (s.mem.canRead (s.readReg64 rn) sz.bytes && s.mem.canWrite (s.readReg64 rn) sz.bytes)
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact snm_setStatus (snm_setMem_r snm_refl) rfl
    · simp only [hsp, hal, hcrw, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      rw [readSized_eq sz false (agreeOn_of_mem hag (List.Mem.head _))]
      exact snm_advancePC (snm_writeReg (snm_setMem_l (snm_setMem_r (snm_setMem_r snm_refl))) rfl)
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hal : sz.isAligned (s.readReg64 rn + offset); · snm_close
    cases hopc : opc == 0#2
    · cases hcr : s.mem.canRead (s.readReg64 rn + offset) sz.bytes; · snm_close
      simp only [hsp, hal, hopc, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      have ha := agreeOn_of_mem hag (List.Mem.head _)
      rw [readSized_eq sz false ha, readSized_eq sz true ha]
      snm_close
    · snm_close
  | ldrSimd sz vt addr =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkAddrSPAligned_setMem, evalAddrMode_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkAddrSPAligned s addr; · snm_close
    cases hcr : s.mem.canRead (evalAddrMode s addr).1 sz.bytes; · snm_close
    simp only [hsp, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    rw [readSimdSized_eq sz (agreeOn_of_mem hag (List.Mem.head _))]
    cases (evalAddrMode s addr).2 <;> snm_close
  | ldrSimdLit sz vt offset =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [setMem_pc, setMem_mem, canRead_eq_of_samePerms hperm]
    cases hcr : s.mem.canRead (s.pc + offset) sz.bytes; · snm_close
    simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    rw [readSimdSized_eq sz (agreeOn_of_mem hag (List.Mem.head _))]
    snm_close
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkAddrSPAligned_setMem, evalAddrMode_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkAddrSPAligned s addr; · snm_close
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    cases sz <;> (
      dsimp only [SimdMemSize.bytes] at hag ⊢
      split at hag <;> rename_i hcr
      · have h1 := agreeOn_of_mem hag (List.Mem.head _)
        have h2 := agreeOn_of_mem hag (List.Mem.tail _ (List.Mem.head _))
        simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [readSimdSized_eq (m₁ := s.mem) (m₂ := m₂) _ h1,
            readSimdSized_eq (m₁ := s.mem) (m₂ := m₂) _ h2]
        cases (evalAddrMode s addr).2 <;> snm_close
      · simp only [hcr, Bool.not_false, ↓reduceIte]; snm_close)
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hcr : (s.mem.canRead (s.readReg64 rn + offset) sz.bytes &&
        s.mem.canRead (s.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes)
    · snm_close
    · simp only [hsp, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      rw [readSimdSized_eq sz (agreeOn_of_mem hag (List.Mem.head _)),
          readSimdSized_eq sz (agreeOn_of_mem hag (List.Mem.tail _ (List.Mem.head _)))]
      snm_close
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, readVReg128_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
    cases hv : validSimdLdSt1Single opcode sBit size; · snm_close
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases isLoad
    · snm_close
    · cases hcr : s.mem.canRead (s.readReg64 rn) (simdSingleWidth opcode size).bytes
      · simp only [simdSingleWidth] at hcr
        simp only [hcr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; snm_close
      · simp only [hv, hsp, hcr, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hag
        have ha := agreeOn_of_mem hag (List.Mem.head _)
        have hrd := readSized_eq (simdSingleWidth opcode size) false ha
        simp only [simdSingleWidth] at hcr hrd
        simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
        snm_close
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    exact simdLdStSingle_snm isLoad q postIdx selem rm scale sBit size rn vt s s' m₂ hperm hag
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm, canWrite_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases isLoad
    · snm_close
    · cases hcr : s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes); · snm_close
      simp only [hsp, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      have hld := simdLoadRegs_snm (SimdMemSize.ofQ q) nregs vt (s.readReg64 rn)
        (snm_setMem_r (m := m₂) (snm_refl (t := s))) (agreeOn_of_mem hag (List.Mem.head _))
      cases postIdx
      · exact snm_ite_neg Bool.noConfusion (snm_advancePC hld)
      · exact snm_ite_pos rfl (snm_advancePC (snm_writeReg64 hld rfl))
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact simdLdStMulti_snm isLoad q size selem rn postIdx rm vt s s' m₂ hperm hag
  | simdLd1r q size rn postIdx rm vt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hcr : s.mem.canRead (s.readReg64 rn) (MemWidth.ofBits size).bytes; · snm_close
    simp only [hsp, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    rw [readSized_eq _ false (agreeOn_of_mem hag (List.Mem.head _))]
    snm_close
  | simdLd2r q size rn postIdx rm vt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hcr : s.mem.canRead (s.readReg64 rn) (2 * (MemWidth.ofBits size).bytes); · snm_close
    simp only [hsp, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    have ha := agreeOn_of_mem hag (List.Mem.head _)
    rw [readSized_eq _ false (agreeOn_shift (off := 0) (by omega) ha),
        readSized_eq _ false (agreeOn_shift (by omega) ha)]
    snm_close
  | simdLd3r q size rn postIdx rm vt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hcr : s.mem.canRead (s.readReg64 rn) (3 * (MemWidth.ofBits size).bytes); · snm_close
    simp only [hsp, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    have ha := agreeOn_of_mem hag (List.Mem.head _)
    rw [readSized_eq _ false (agreeOn_shift (off := 0) (by omega) ha),
        readSized_eq _ false (agreeOn_shift (by omega) ha),
        readSized_eq _ false (agreeOn_shift_r2 (by omega) ha)]
    snm_close
  | simdLd4r q size rn postIdx rm vt =>
    dsimp only [instEffectsBase] at hag
    dsimp only [execInstPure]
    simp only [checkRegSPAligned_setMem, readReg64_setMem, setMem_mem,
      canRead_eq_of_samePerms hperm]
    cases hsp : checkRegSPAligned s rn; · snm_close
    cases hcr : s.mem.canRead (s.readReg64 rn) (4 * (MemWidth.ofBits size).bytes); · snm_close
    simp only [hsp, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    have ha := agreeOn_of_mem hag (List.Mem.head _)
    rw [readSized_eq _ false (agreeOn_shift (off := 0) (by omega) ha),
        readSized_eq _ false (agreeOn_shift (by omega) ha),
        readSized_eq _ false (agreeOn_shift_r2 (by omega) ha),
        readSized_eq _ false (agreeOn_shift_r3 (by omega) ha)]
    snm_close
  | str _ _ _ | stp _ _ _ _ | stnp _ _ _ _ _ | dcZva _ | stxr _ _ _ _ _ | stxp _ _ _ _ _ _
  | strSimd _ _ _ | stpSimd _ _ _ _ | stnpSimd _ _ _ _ _ | st1SinglePost _ _ _ _ _ _ _ =>
    exact execInstPure_store_snm _ s m₂ hperm rfl
  | sve op => exact sve_read_footprint op s s' m₂ hperm hag
  | _ =>
    exact execInstPure_pure_snm _ s m₂ rfl

/-- Read-footprint completeness lifted to `instEffects`. -/
theorem execInstPure_read_in_instEffects (inst : Instr) (s : State) (m₂ : Memory)
    (hperm : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (instEffects s (execInstPure inst s) inst) a →
      s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execInstPure inst s) (execInstPure inst (s.setMem m₂)) := by
  apply execInstPure_read_footprint inst s (execInstPure inst s) m₂ hperm
  rintro a ⟨ea, n, hmem, hspan⟩
  refine hag a ⟨ea, n, ?_, hspan⟩
  simp only [instEffects]
  split
  · exact hmem
  · split
    · exact hmem
    · exact List.mem_append_left _ hmem

end ProofLib.Testing.Effects.FootprintSoundness

end
