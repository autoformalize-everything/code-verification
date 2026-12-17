/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.State

/-!
# AArch64 Read-Only Reconvergent Branch Diamond (`ProofLib.Arm64.FastExec.ReconvergentDiamond`)

- **Layer / Role**: AArch64 fast partial-execution diamond merge (`ProofLibFastExecArm64`,
  `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Executable Instruction-Window Verifier (`fetchDiamondInstr?`, `checkDiamondSlot`,
     `checkZeroSlackDiamondWindow`)**:
     Verifies every reachable instruction word in the 22-word (`0x58`-byte) read-only allocator
     zero-slack branch diamond directly against `decCache` and `FastMem` (`fastRead32Exec?` or
     `fastCanExec` + `read32` + concrete `memTags`), using explicit pattern matching with zero
     opaque `BEq` instances.
  2. **Reconvergent Diamond Step (`zeroSlackDiamondPostState`, `tryStepZeroSlackDiamond`)**:
     Handles the read-only zero-slack reconvergent branch diamond entered at `cbz w4, +0x10` when
     a byte loaded from a reused allocator slot carries a relocatable pointer byte (`.relByte`),
     making the branch direction genuinely depend on the demonic `mmap` placement `ρ`. When the
     zero-slack preconditions hold (`x5 = 0`, `x3 < 32`, upper 32 bits of `x1 = 0`, and
     `mem[x0 - 4] = 0`), all dynamic paths through the diamond are pure, read-only,
     `.varTime`-free, and reconverge at `pc + 0x58` with `w1 = 0`, `w4 = 0`, unchanged memory,
     and only scratch registers `x3`, `x7`, `x8`, and `pstate` poisoned.
  3. **Turnkey Soundness Theorems (`tryStepZeroSlackDiamond_sound`,
     `tryStepZeroSlackDiamond_sound_ct`)**:
     Prove full multi-step demonic reachability under `Arm64.Program.pureMem` (`Arm64.StepReaches`
     and constant-time `Arm64.StepReachesTrace`), preserving `Agrees` and `KeepsFrozen`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. Instruction-Window Fetch & Transparent Slot Matchers -/

/-- Fetch and decode the 32-bit instruction word at `addr` without mutating `ps`:
    consults `ps.fs.decCache` first, then falls back to concrete `memTags` plus
    `ps.fs.mem.fastRead32Exec?` (or `fastCanExec` + `read32`) and `Arm64.decode`. -/
@[expose] def fetchDiamondInstr? (ps : Arm64PartialFastState) (addr : BitVec 64) :
    Option Arm64.Instr :=
  Option.casesOn (motive := fun _ => Option Arm64.Instr)
    (ps.fs.decCache.get? addr)
    (if ps.memTags.isRangeAllConc addr 4 then
      Option.casesOn (motive := fun _ => Option Arm64.Instr)
        (ps.fs.mem.fastRead32Exec? addr)
        (if ps.fs.mem.fastCanExec addr 4 then
          Arm64.decode (ps.fs.mem.read32 addr)
        else none)
        Arm64.decode
    else none)
    some

/-- Check that `addr` decodes to an instruction satisfying predicate `p`. -/
@[expose, inline] def checkDiamondSlot (ps : Arm64PartialFastState) (addr : BitVec 64)
    (p : Arm64.Instr → Bool) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (fetchDiamondInstr? ps addr) false p

/-- Slot 0 & Slot 5: `cbz w4, +0x10`. -/
@[expose] def isDiamondCbzW4 : Arm64.Instr → Bool
  | .cbz .W32 false (.gpr r) off => r == 4#5 && off == 0x10#64
  | _ => false

/-- Slot 1: `ldurh w1, [x0, #-2]`. -/
@[expose] def isDiamondLdrhW1 : Arm64.Instr → Bool
  | .ldr .W32 .H16 false (.gpr rt) (.UnscaledOffset (.gpr rb) off) =>
    rt == 1#5 && rb == 0#5 && off == 0xfffffffffffffffe#64
  | _ => false

/-- Slot 2: `add w1, w1, #1`. -/
@[expose] def isDiamondAddW1 : Arm64.Instr → Bool
  | .addSubImm .W32 .ADD (.gpr rd) (.gpr rn) imm false =>
    rd == 1#5 && rn == 1#5 && imm == 1#12
  | _ => false

/-- Slot 3: `and w1, w1, #0xff`. -/
@[expose] def isDiamondAndW1 : Arm64.Instr → Bool
  | .logicalImm .W32 .AND (.gpr rd) (.gpr rn) mask =>
    rd == 1#5 && rn == 1#5 && mask == 0x000000ff000000ff#64
  | _ => false

/-- Slot 4: `ldurb w4, [x0, #-4]`. -/
@[expose] def isDiamondLdrbW4 : Arm64.Instr → Bool
  | .ldr .W32 .B8 false (.gpr rt) (.UnscaledOffset (.gpr rb) off) =>
    rt == 4#5 && rb == 0#5 && off == 0xfffffffffffffffc#64
  | _ => false

/-- Slot 9 & Slot 20: `cmp x5, w1, sxtw`. -/
@[expose] def isDiamondCmpX5W1 : Arm64.Instr → Bool
  | .addSubExt .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .SXTW amt =>
    rn == 5#5 && rm == 1#5 && amt == 0
  | _ => false

/-- Slot 10: `b.cs +0x30`. -/
@[expose] def isDiamondBcs : Arm64.Instr → Bool
  | .bCond .CS off => off == 0x30#64
  | _ => false

/-- Slot 11: `orr x3, x5, x3, lsr #5`. -/
@[expose] def isDiamondOrrX3Lsr5 : Arm64.Instr → Bool
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSR amt =>
    rd == 3#5 && rn == 5#5 && rm == 3#5 && amt == 5
  | _ => false

/-- Slot 12: `orn w7, wzr, w5`. -/
@[expose] def isDiamondOrnW7 : Arm64.Instr → Bool
  | .logicalShift .W32 .ORN (.gpr rd) .xzr (.gpr rm) .LSL amt =>
    rd == 7#5 && rm == 5#5 && amt == 0
  | _ => false

/-- Slot 13: `orr x3, x3, x3, lsr #2`. -/
@[expose] def isDiamondOrrX3Lsr2 : Arm64.Instr → Bool
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSR amt =>
    rd == 3#5 && rn == 3#5 && rm == 3#5 && amt == 2
  | _ => false

/-- Slot 14: `orr x3, x3, x3, lsr #4`. -/
@[expose] def isDiamondOrrX3Lsr4 : Arm64.Instr → Bool
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSR amt =>
    rd == 3#5 && rn == 3#5 && rm == 3#5 && amt == 4
  | _ => false

/-- Slot 15: `and w8, w1, w3`. -/
@[expose] def isDiamondAndW8 : Arm64.Instr → Bool
  | .logicalShift .W32 .AND (.gpr rd) (.gpr rn) (.gpr rm) .LSL amt =>
    rd == 8#5 && rn == 1#5 && rm == 3#5 && amt == 0
  | _ => false

/-- Slot 16: `and w1, w1, w3`. -/
@[expose] def isDiamondAndW1W3 : Arm64.Instr → Bool
  | .logicalShift .W32 .AND (.gpr rd) (.gpr rn) (.gpr rm) .LSL amt =>
    rd == 1#5 && rn == 1#5 && rm == 3#5 && amt == 0
  | _ => false

/-- Slot 17: `cmp x5, x1`. -/
@[expose] def isDiamondCmpX5X1 : Arm64.Instr → Bool
  | .addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL amt =>
    rn == 5#5 && rm == 1#5 && amt == 0
  | _ => false

/-- Slot 18: `add w1, w8, w7`. -/
@[expose] def isDiamondAddW1W8W7 : Arm64.Instr → Bool
  | .addSubShift .W32 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL amt =>
    rd == 1#5 && rn == 8#5 && rm == 7#5 && amt == 0
  | _ => false

/-- Slot 19: `csel w1, w1, w8, cc`. -/
@[expose] def isDiamondCselW1 : Arm64.Instr → Bool
  | .condSelect .W32 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .CC =>
    rd == 1#5 && rn == 1#5 && rm == 8#5
  | _ => false

/-- Slot 21: `b.cc -0x3c`. -/
@[expose] def isDiamondBcc : Arm64.Instr → Bool
  | .bCond .CC off => off == 0xffffffffffffffc4#64
  | _ => false

/-- Verify all 19 reachable instruction slots (`0..5` and `9..21`) of the zero-slack diamond
    window starting at `pc`. Words `6..8` are bypassed by `cbz w4, +0x10` at slot 5 whenever
    `mem[x0 - 4] = 0`. -/
@[expose] def checkZeroSlackDiamondWindow (ps : Arm64PartialFastState) (pc : BitVec 64) : Bool :=
  checkDiamondSlot ps pc               isDiamondCbzW4 &&
  checkDiamondSlot ps (pc + 0x04#64)   isDiamondLdrhW1 &&
  checkDiamondSlot ps (pc + 0x08#64)   isDiamondAddW1 &&
  checkDiamondSlot ps (pc + 0x0c#64)   isDiamondAndW1 &&
  checkDiamondSlot ps (pc + 0x10#64)   isDiamondLdrbW4 &&
  checkDiamondSlot ps (pc + 0x14#64)   isDiamondCbzW4 &&
  checkDiamondSlot ps (pc + 0x24#64)   isDiamondCmpX5W1 &&
  checkDiamondSlot ps (pc + 0x28#64)   isDiamondBcs &&
  checkDiamondSlot ps (pc + 0x2c#64)   isDiamondOrrX3Lsr5 &&
  checkDiamondSlot ps (pc + 0x30#64)   isDiamondOrnW7 &&
  checkDiamondSlot ps (pc + 0x34#64)   isDiamondOrrX3Lsr2 &&
  checkDiamondSlot ps (pc + 0x38#64)   isDiamondOrrX3Lsr4 &&
  checkDiamondSlot ps (pc + 0x3c#64)   isDiamondAndW8 &&
  checkDiamondSlot ps (pc + 0x40#64)   isDiamondAndW1W3 &&
  checkDiamondSlot ps (pc + 0x44#64)   isDiamondCmpX5X1 &&
  checkDiamondSlot ps (pc + 0x48#64)   isDiamondAddW1W8W7 &&
  checkDiamondSlot ps (pc + 0x4c#64)   isDiamondCselW1 &&
  checkDiamondSlot ps (pc + 0x50#64)   isDiamondCmpX5W1 &&
  checkDiamondSlot ps (pc + 0x54#64)   isDiamondBcc

/-! ## 2. Diamond Post-State & Entrypoint (`tryStepZeroSlackDiamond`) -/

/-- Joined post-state at the diamond reconvergence point `pc + 0x58`:
    sets `w1 := 0` and `w4 := 0` concretely, poisons scratch registers `x3`, `x7`, `x8`, and
    `pstate`, advances `pc` by `0x58`, and preserves all other registers, memory, tags, `mmaps`,
    and OS state identically. -/
@[expose] def zeroSlackDiamondPostState (ps : Arm64PartialFastState) : Arm64PartialFastState :=
  let pc' := ps.fs.pc + 0x58#64
  ((((((ps.setReg64Conc (.gpr 1#5) 0#64).setReg64 (.gpr 3#5) 0#64 .unknown).setReg64Conc
    (.gpr 4#5) 0#64).setReg64 (.gpr 7#5) 0#64 .unknown).setReg64 (.gpr 8#5) 0#64
    .unknown).poisonPState).setPc pc'

/-- Diamond-merge step for a read-only zero-slack reconvergent branch diamond entered at
    `cbz w4, +0x10`.

    When `w4` carries a relocatable pointer byte whose zero/nonzero test depends on the placement
    map `ρ`, concrete branch evaluation cannot choose a single successor. Whenever the zero-slack
    preconditions hold (`x5 = 0`, `x3 < 32`, `x1[63:32] = 0`, and `mem[x0 - 4] = 0` with a readable
    4-byte header at `[x0 - 4, x0)`) and the 19 reachable instructions in `[pc, pc + 0x58)` match
    the diamond template, every dynamic path is pure, read-only, and reconverges at `pc + 0x58`
    matching `zeroSlackDiamondPostState ps`. -/
@[expose] def tryStepZeroSlackDiamond (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  let t1 := ps.getGprTag (.gpr 1#5)
  let pc := ps.fs.pc
  if !((ps.getGprTag (.gpr 5#5)).isConc && ps.fs.readReg64 (.gpr 5#5) == 0#64 &&
       (ps.getGprTag (.gpr 3#5)).isConc && decide ((ps.fs.readReg64 (.gpr 3#5)).toNat < 32) &&
       (t1.byteTag 4).isConc && (t1.byteTag 5).isConc &&
       (t1.byteTag 6).isConc && (t1.byteTag 7).isConc &&
       (ps.fs.readReg64 (.gpr 1#5)).extractLsb' 32 32 == 0#32 &&
       (pc.toNat &&& 3) == 0 && decide (pc.toNat + 0x58 ≤ Arm64.USER_VA_LIMIT)) then
    none
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (ps.resolveAddr (ps.fs.readReg64 (.gpr 0#5)) (ps.getGprTag (.gpr 0#5))
        0xfffffffffffffffc#64 4)
      none
      fun ra =>
        let shEa := ra.shadowEa
        if !(ps.fs.mem.fastCanRead shEa 4 &&
             ps.fs.mem.read8 shEa == 0#8 &&
             (ps.memTags.get shEa).isConc &&
             checkZeroSlackDiamondWindow ps pc) then
          none
        else
          some (zeroSlackDiamondPostState ps)

/-! ## 3. Private Soundness Helpers -/

private theorem not_inActiveMmap_of_shadow_mapped {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {a : BitVec 64} (hmap : (ps.fs.mem.perm a).mapped = true) :
    ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
  intro r hr ⟨hact, hlo, hhi⟩
  have hlim : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT :=
    (h.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  let off := a.toNat - (ρ r.id).toNat
  have hoff : off < r.len := by omega
  have ha_eq : ρ r.id + BitVec.ofNat 64 off = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hnone := h.relDisjointStatic r hr hact off hoff
  rw [ha_eq] at hnone
  rw [hnone] at hmap
  cases hmap

private theorem perm_mapped_of_x {p : Option AsmCore.Perm} (hx : p.x = true) :
    p.mapped = true := by
  cases p with
  | none => cases hx
  | some _ => rfl

private theorem fetchMem_of_static_exec {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {addr : BitVec 64}
    (hag : ps.Agrees ρ s)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hconc : ps.memTags.isRangeAllConc addr 4 = true)
    (hex : ps.fs.mem.toMem.canExec addr 4 = true) :
    s.mem.canExec addr 4 = true ∧
    s.mem.read32 addr = ps.fs.mem.toMem.read32 addr := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hex4 := DecCache.allPerm_four_iff.mp hex
  have hconc4 := PartialMemTags.isRangeAllConc_sound hconc
  have hbyte : ∀ j < 4,
      s.mem.perm (addr + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.perm (addr + BitVec.ofNat 64 j) ∧
      s.mem.read8 (addr + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.read8 (addr + BitVec.ofNat 64 j) := by
    intro j hj
    have hj_lt : (addr + BitVec.ofNat 64 j).toNat < Arm64.USER_VA_LIMIT := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hxj : (ps.fs.mem.perm (addr + BitVec.ofNat 64 j)).x = true := by
      rw [FastMem.perm_eq]; exact hex4 j hj
    have hmapj : (ps.fs.mem.perm (addr + BitVec.ofNat 64 j)).mapped = true :=
      perm_mapped_of_x hxj
    have hno := not_inActiveMmap_of_shadow_mapped hag hmapj
    obtain ⟨hperm, _, hread⟩ := hag.staticMem (addr + BitVec.ofNat 64 j) hj_lt hno
    have htag := hconc4 j hj
    have hb := hread hmapj
    rw [htag] at hb
    exact ⟨hperm.trans (FastMem.perm_eq ps.fs.mem _), hb.trans (FastMem.read8_eq ps.fs.mem _)⟩
  refine ⟨DecCache.allPerm_four_iff.mpr (fun j hj => by rw [(hbyte j hj).1]; exact hex4 j hj), ?_⟩
  unfold AsmCore.Mem.read32
  have hb0 := (hbyte 0 (by omega)).2
  have hb1 := (hbyte 1 (by omega)).2
  have hb2 := (hbyte 2 (by omega)).2
  have hb3 := (hbyte 3 (by omega)).2
  rw [hb0, hb1, hb2, hb3]

private theorem fetchDiamondInstr?_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {addr : BitVec 64} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hmod : addr.toNat % 4 = 0)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hfetch : fetchDiamondInstr? ps addr = some inst) :
    Arm64.Program.pureMem.fetchMem s.mem addr = some inst := by
  unfold fetchDiamondInstr? at hfetch
  cases hget : ps.fs.decCache.get? addr with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hinst; subst hinst
    exact DecCache.fetchMem_of_get? hag.decCacheInv hget Arm64.Program.pureMem
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch
    by_cases hconc : ps.memTags.isRangeAllConc addr 4 = true
    · simp only [hconc, ↓reduceIte] at hfetch
      cases hfr : ps.fs.mem.fastRead32Exec? addr with
      | some w =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        obtain ⟨hex, _, hw_eq⟩ := FastMem.fastRead32Exec?_eq_some hag.permSound hfr
        obtain ⟨hcanExec_s, hread32_s⟩ := fetchMem_of_static_exec hag hlim hconc hex
        unfold Arm64.CpuProgram.fetchMem
        simp [hmod, hcanExec_s, hread32_s, ← hw_eq, hfetch]
      | none =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        by_cases hce : ps.fs.mem.fastCanExec addr 4 = true
        · simp only [hce, ↓reduceIte] at hfetch
          have hex : ps.fs.mem.toMem.canExec addr 4 = true := by
            rwa [FastMem.fastCanExec_eq hag.permSound] at hce
          obtain ⟨hcanExec_s, hread32_s⟩ := fetchMem_of_static_exec hag hlim hconc hex
          unfold Arm64.CpuProgram.fetchMem
          simp [hmod, hcanExec_s, hread32_s, ← FastMem.read32_eq, hfetch]
        · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hfetch
          cases hfetch
    · simp only [hconc, Bool.false_eq_true, ↓reduceIte] at hfetch
      cases hfetch

private theorem checkDiamondSlot_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {addr : BitVec 64}
    {p : Arm64.Instr → Bool} {want : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hmod : addr.toNat % 4 = 0)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hchk : checkDiamondSlot ps addr p = true)
    (hp : ∀ inst, p inst = true → inst = want) :
    Arm64.Program.pureMem.fetchMem s.mem addr = some want := by
  unfold checkDiamondSlot at hchk
  cases hfd : fetchDiamondInstr? ps addr with
  | none => rw [hfd] at hchk; cases hchk
  | some inst =>
    rw [hfd] at hchk
    have hinst := hp inst hchk
    subst hinst
    exact fetchDiamondInstr?_sound hag hmod hlim hfd

private theorem window_addr_props {pc : BitVec 64} (hmod : pc.toNat % 4 = 0)
    (hlim : pc.toNat + 0x58 ≤ Arm64.USER_VA_LIMIT) {off : Nat}
    (hoff4 : off % 4 = 0) (hoff : off + 4 ≤ 0x58) :
    (pc + BitVec.ofNat 64 off).toNat % 4 = 0 ∧
    (pc + BitVec.ofNat 64 off).toNat + 4 ≤ Arm64.USER_VA_LIMIT := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hto : (pc + BitVec.ofNat 64 off).toNat = pc.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hto]
  omega

private theorem isDiamondCbzW4_eq {inst : Arm64.Instr} (h : isDiamondCbzW4 inst = true) :
    inst = .cbz .W32 false (.gpr 4#5) 0x10#64 := by
  unfold isDiamondCbzW4 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · cases h

private theorem isDiamondLdrhW1_eq {inst : Arm64.Instr} (h : isDiamondLdrhW1 inst = true) :
    inst = .ldr .W32 .H16 false (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64) := by
  unfold isDiamondLdrhW1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondAddW1_eq {inst : Arm64.Instr} (h : isDiamondAddW1 inst = true) :
    inst = .addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false := by
  unfold isDiamondAddW1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondAndW1_eq {inst : Arm64.Instr} (h : isDiamondAndW1 inst = true) :
    inst = .logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64 := by
  unfold isDiamondAndW1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondLdrbW4_eq {inst : Arm64.Instr} (h : isDiamondLdrbW4 inst = true) :
    inst = .ldr .W32 .B8 false (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64) := by
  unfold isDiamondLdrbW4 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondCmpX5W1_eq {inst : Arm64.Instr} (h : isDiamondCmpX5W1 inst = true) :
    inst = .addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0 := by
  unfold isDiamondCmpX5W1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondBcs_eq {inst : Arm64.Instr} (h : isDiamondBcs inst = true) :
    inst = .bCond .CS 0x30#64 := by
  unfold isDiamondBcs at h
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

private theorem isDiamondOrrX3Lsr5_eq {inst : Arm64.Instr} (h : isDiamondOrrX3Lsr5 inst = true) :
    inst = .logicalShift .W64 .ORR (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .LSR 5 := by
  unfold isDiamondOrrX3Lsr5 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondOrnW7_eq {inst : Arm64.Instr} (h : isDiamondOrnW7 inst = true) :
    inst = .logicalShift .W32 .ORN (.gpr 7#5) .xzr (.gpr 5#5) .LSL 0 := by
  unfold isDiamondOrnW7 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondOrrX3Lsr2_eq {inst : Arm64.Instr} (h : isDiamondOrrX3Lsr2 inst = true) :
    inst = .logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 2 := by
  unfold isDiamondOrrX3Lsr2 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondOrrX3Lsr4_eq {inst : Arm64.Instr} (h : isDiamondOrrX3Lsr4 inst = true) :
    inst = .logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 4 := by
  unfold isDiamondOrrX3Lsr4 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondAndW8_eq {inst : Arm64.Instr} (h : isDiamondAndW8 inst = true) :
    inst = .logicalShift .W32 .AND (.gpr 8#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 := by
  unfold isDiamondAndW8 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondAndW1W3_eq {inst : Arm64.Instr} (h : isDiamondAndW1W3 inst = true) :
    inst = .logicalShift .W32 .AND (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 := by
  unfold isDiamondAndW1W3 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondCmpX5X1_eq {inst : Arm64.Instr} (h : isDiamondCmpX5X1 inst = true) :
    inst = .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .LSL 0 := by
  unfold isDiamondCmpX5X1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondAddW1W8W7_eq {inst : Arm64.Instr} (h : isDiamondAddW1W8W7 inst = true) :
    inst = .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 7#5) .LSL 0 := by
  unfold isDiamondAddW1W8W7 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondCselW1_eq {inst : Arm64.Instr} (h : isDiamondCselW1 inst = true) :
    inst = .condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 8#5) .CC := by
  unfold isDiamondCselW1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondBcc_eq {inst : Arm64.Instr} (h : isDiamondBcc inst = true) :
    inst = .bCond .CC 0xffffffffffffffc4#64 := by
  unfold isDiamondBcc at h
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

private theorem regTag_eq_conc_of_isConc {t : RegTag} (h : t.isConc = true) : t = .conc := by
  cases t <;> simp [RegTag.isConc] at h ⊢

private theorem mem_canRead_subrange4 {m : AsmCore.Memory} {a : BitVec 64}
    (h : m.canRead a 4 = true) :
    m.canRead a 1 = true ∧ m.canRead (a + 2#64) 2 = true := by
  simp only [AsmCore.Mem.canRead, AsmCore.Mem.allPerm, AsmCore.Mem.allMetaReadable,
    Bool.and_eq_true, Bool.and_true] at h ⊢
  have ha2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  rw [ha2] at h
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨⟨h.1.2.2.1, h.1.2.2.2⟩, ⟨h.2.2.2.1, h.2.2.2.2⟩⟩⟩

private theorem bv64_hi32_eq_of_bytes {a b : BitVec 64}
    (h4 : a.extractLsb' (8 * 4) 8 = b.extractLsb' (8 * 4) 8)
    (h5 : a.extractLsb' (8 * 5) 8 = b.extractLsb' (8 * 5) 8)
    (h6 : a.extractLsb' (8 * 6) 8 = b.extractLsb' (8 * 6) 8)
    (h7 : a.extractLsb' (8 * 7) 8 = b.extractLsb' (8 * 7) 8) :
    a.extractLsb' 32 32 = b.extractLsb' 32 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  have hbyte : ∀ j, j < 4 → (a.extractLsb' (8 * (4 + j)) 8 = b.extractLsb' (8 * (4 + j)) 8) →
      ∀ r, r < 8 → a.getLsbD (8 * (4 + j) + r) = b.getLsbD (8 * (4 + j) + r) := by
    intro j _ heq r hr
    have h := congrArg (fun x : BitVec 8 => x.getLsbD r) heq
    simpa [BitVec.getLsbD_extractLsb', hr] using h
  by_cases h0 : k < 8
  · exact hbyte 0 (by omega) h4 k h0
  · by_cases h1 : k < 16
    · have := hbyte 1 (by omega) h5 (k - 8) (by omega)
      simpa [show 8 * (4 + 1) + (k - 8) = 32 + k by omega] using this
    · by_cases h2 : k < 24
      · have := hbyte 2 (by omega) h6 (k - 16) (by omega)
        simpa [show 8 * (4 + 2) + (k - 16) = 32 + k by omega] using this
      · have := hbyte 3 (by omega) h7 (k - 24) (by omega)
        simpa [show 8 * (4 + 3) + (k - 24) = 32 + k by omega] using this

private theorem bv64_eq_zero_of_trunc32_hi32 {v : BitVec 64}
    (hlo : v.truncate 32 = 0#32) (hhi : v.extractLsb' 32 32 = 0#32) : v = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_zero]
  by_cases hk32 : k < 32
  · have h := congrArg (fun x : BitVec 32 => x.getLsbD k) hlo
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hk32] using h
  · have h := congrArg (fun x : BitVec 32 => x.getLsbD (k - 32)) hhi
    simpa [BitVec.getLsbD_extractLsb', show k - 32 < 32 by omega,
      show 32 + (k - 32) = k by omega] using h

private theorem bv64_addWithCarry_zero_sub_c (y : BitVec 64) :
    (Arm64.AddWithCarry64 0#64 (~~~y) true).2.c = (y == 0#64) := by
  unfold Arm64.AddWithCarry64
  dsimp only
  simp only [↓reduceIte, BitVec.msb_eq_decide]
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    have := @BitVec.toNat_not 64 y
    omega
  have hlt := y.isLt
  have hsum :
      (1#65 + (BitVec.zeroExtend 65 (~~~y) + BitVec.zeroExtend 65 0#64)).toNat =
        2 ^ 64 - y.toNat := by
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h0 : 0 % 2 ^ 64 % 2 ^ 65 = 0 := by decide
    have h1 : 1 % 2 ^ 65 = 1 := by decide
    have hny : (~~~y).toNat % 2 ^ 65 = 2 ^ 64 - 1 - y.toNat := by
      rw [hnot]; exact Nat.mod_eq_of_lt (by omega)
    rw [h0, h1, hny, Nat.add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hsum]
  by_cases hy : y = 0#64
  · subst hy; decide
  · have hpos : 0 < y.toNat := by
      have : y.toNat ≠ 0 := fun hz => hy (BitVec.eq_of_toNat_eq hz)
      omega
    have hmsb : ¬ (2 ^ 64 ≤ 2 ^ 64 - y.toNat) := by omega
    simp only [show 65 - 1 = 64 from rfl, hmsb, decide_false, beq_false_of_ne hy]

private theorem bv64_sxtw_eq_zero_iff (v : BitVec 64) :
    Arm64.extendVal .W64 v .SXTW 0 = 0#64 ↔ v.truncate 32 = 0#32 := by
  unfold Arm64.extendVal
  dsimp only
  simp only [BitVec.shiftLeft_zero]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x : BitVec 64 => x.getLsbD k) h
    simp only [BitVec.getLsbD_signExtend, show k < 64 by omega, decide_true, Bool.true_and,
      hk, ↓reduceIte, BitVec.getLsbD_zero] at h1
    rw [BitVec.getLsbD_zero]; exact h1
  · intro h; rw [h]; decide

private theorem bv64_ushr5_eq_zero_of_lt32 {v : BitVec 64} (h : v.toNat < 32) :
    v >>> 5 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
  omega

/-- Architectural state fields invariant across every instruction in the read-only diamond. -/
private structure DiamondBaseEq (s s' : Arm64.State) : Prop where
  vregs     : s'.vregs = s.vregs
  sp        : s'.sp = s.sp
  mem       : s'.mem = s.mem
  tpidrEl0  : s'.tpidrEl0 = s.tpidrEl0
  fpsr      : s'.fpsr = s.fpsr
  dit       : s'.dit = s.dit
  exclFails : s'.exclFails = s.exclFails
  status    : s'.status = s.status
  os        : s'.os = s.os

/-- Any concrete state `sf` agreeing with `s` on `DiamondBaseEq`, having `pc = s.pc + 0x58`,
    `x1 = 0`, `x4 = 0`, and unchanged registers outside `{x1, x3, x4, x7, x8}` satisfies
    `(zeroSlackDiamondPostState ps).Agrees ρ sf`. -/
private theorem zeroSlackDiamondPostState_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s sf : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hbase : DiamondBaseEq s sf)
    (hpc : sf.pc = s.pc + 0x58#64)
    (hx1 : sf.regs.read 1#5 = 0#64)
    (hx4 : sf.regs.read 4#5 = 0#64)
    (hother : ∀ i : BitVec 5,
      i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 7#5 → i ≠ 8#5 → sf.regs.read i = s.regs.read i) :
    (zeroSlackDiamondPostState ps).Agrees ρ sf := by
  have h1 := Arm64PartialFastState.setReg64Conc_agrees hag (.gpr 1#5) 0#64
  have h2 := Arm64PartialFastState.setReg64_agrees h1 (.gpr 3#5)
    (val := 0#64) (aval := sf.regs.read 3#5) (tag := .unknown) trivial trivial (fun h => by cases h)
  have h3 := Arm64PartialFastState.setReg64Conc_agrees h2 (.gpr 4#5) 0#64
  have h4 := Arm64PartialFastState.setReg64_agrees h3 (.gpr 7#5)
    (val := 0#64) (aval := sf.regs.read 7#5) (tag := .unknown) trivial trivial (fun h => by cases h)
  have h5 := Arm64PartialFastState.setReg64_agrees h4 (.gpr 8#5)
    (val := 0#64) (aval := sf.regs.read 8#5) (tag := .unknown) trivial trivial (fun h => by cases h)
  have h6 := Arm64PartialFastState.poisonPState_agrees h5 sf.pstate
  have h7 := Arm64PartialFastState.setPc_agrees h6 (ps.fs.pc + 0x58#64)
  have h7' : (zeroSlackDiamondPostState ps).Agrees ρ
      { (((((((s.writeReg64 (.gpr 1#5) 0#64).writeReg64 (.gpr 3#5) (sf.regs.read 3#5)).writeReg64
        (.gpr 4#5) 0#64).writeReg64 (.gpr 7#5) (sf.regs.read 7#5)).writeReg64
        (.gpr 8#5) (sf.regs.read 8#5)).setPState sf.pstate).setPC (ps.fs.pc + 0x58#64)) with
        sve := sf.sve } := { h7 with }
  have hsf_eq :
      { (((((((s.writeReg64 (.gpr 1#5) 0#64).writeReg64 (.gpr 3#5) (sf.regs.read 3#5)).writeReg64
        (.gpr 4#5) 0#64).writeReg64 (.gpr 7#5) (sf.regs.read 7#5)).writeReg64
        (.gpr 8#5) (sf.regs.read 8#5)).setPState sf.pstate).setPC (ps.fs.pc + 0x58#64)) with
        sve := sf.sve } = sf := by
    apply Arm64.CpuState.ext
    · apply Arm64.RegFile.ext
      funext i
      dsimp only [Arm64.CpuState.setPC, Arm64.CpuState.setPState, Arm64.CpuState.writeReg64,
        Arm64.RegFile.write]
      simp only [show (1#5 == 31#5) = false from rfl, show (3#5 == 31#5) = false from rfl,
        show (4#5 == 31#5) = false from rfl, show (7#5 == 31#5) = false from rfl,
        show (8#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hi8 : i = 8#5
      · subst hi8; rfl
      · simp only [hi8, ↓reduceIte]
        by_cases hi7 : i = 7#5
        · subst hi7; rfl
        · simp only [hi7, ↓reduceIte]
          by_cases hi4 : i = 4#5
          · subst hi4; exact hx4.symm
          · simp only [hi4, ↓reduceIte]
            by_cases hi3 : i = 3#5
            · subst hi3; rfl
            · simp only [hi3, ↓reduceIte]
              by_cases hi1 : i = 1#5
              · subst hi1; exact hx1.symm
              · simp only [hi1, ↓reduceIte]
                exact (hother i hi1 hi3 hi4 hi7 hi8).symm
    · exact hbase.vregs.symm
    · exact hbase.sp.symm
    · rw [Arm64.CpuState.setPC, hpc, hag.pc]
    · rfl
    · exact hbase.mem.symm
    · exact hbase.tpidrEl0.symm
    · exact hbase.fpsr.symm
    · exact hbase.dit.symm
    · exact hbase.exclFails.symm
    · rfl
    · exact hbase.status.symm
    · exact hbase.os.symm
  simpa only [zeroSlackDiamondPostState, hsf_eq] using h7'

private theorem ctTrace?_append_isSome {tr1 tr2 : List Arm64.Effect}
    (h1 : (AsmCore.ctTrace? tr1).isSome = true)
    (h2 : (AsmCore.ctTrace? tr2).isSome = true) :
    (AsmCore.ctTrace? (tr1 ++ tr2)).isSome = true := by
  rw [← appendCtTrace?_eq]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  rw [ha, hb]
  rfl

private theorem step_det_of_non_svc {prog : Arm64.Program} {s s' : Arm64.State}
    {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hne : inst ≠ .system false 0#16)
    (hstep : Arm64.Step prog s s') :
    s' = Arm64.execInstPure inst s := by
  cases hstep with
  | exec _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    subst hi
    rfl
  | exec_svc _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    exact absurd hi hne
  | halt_unmapped _ hfetch' =>
    rw [hfetch] at hfetch'
    cases hfetch'

private theorem stepReachesTrace_pure_step
    {Q : Arm64.State → List Arm64.Effect → Prop}
    {s : Arm64.State} {tr : List Arm64.Effect} {inst : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hnvt : instIsNoVarTime inst = true)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hcont : ∀ tr', (AsmCore.ctTrace? tr').isSome = true →
      Arm64.StepReachesTrace Arm64.Program.pureMem Q (Arm64.execInstPure inst s) tr') :
    Arm64.StepReachesTrace Arm64.Program.pureMem Q s tr := by
  have hne : inst ≠ .system false 0#16 := ne_svc0_of_instIsNoVarTime hnvt
  refine Arm64.StepReachesTrace.step hrun
    ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetch hne⟩
    fun s' hs' => ?_
  rw [step_det_of_non_svc hfetch hne hs']
  exact hcont _ (ctTrace?_append_isSome hct_tr (ctTrace?_stepEffects_of_exec hfetch hnvt))

private theorem stepReaches_of_stepReachesTrace {prog : Arm64.Program}
    {Q : Arm64.State → Prop} {Qtr : Arm64.State → List Arm64.Effect → Prop}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (himp : ∀ sf trf, Qtr sf trf → Q sf)
    (hr : Arm64.StepReachesTrace prog Qtr s tr) :
    Arm64.StepReaches prog Q s := by
  induction hr with
  | here h => exact .here (himp _ _ h)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-! ## 4. Soundness Theorems -/

/-- Internal constant-time soundness of `tryStepZeroSlackDiamond` additionally preserving exact
    memory equality `s'.mem = s.mem`, `ps'.fs.mem = ps.fs.mem`, and `ps'.guardedStatic = ps.guardedStatic`. -/
private theorem tryStepZeroSlackDiamond_sound_ct_full
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        s'.mem = s.mem ∧ ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr := by
  unfold tryStepZeroSlackDiamond at hstep
  dsimp only at hstep
  by_cases hpre :
      ((ps.getGprTag (.gpr 5#5)).isConc && ps.fs.readReg64 (.gpr 5#5) == 0#64 &&
       (ps.getGprTag (.gpr 3#5)).isConc && decide ((ps.fs.readReg64 (.gpr 3#5)).toNat < 32) &&
       ((ps.getGprTag (.gpr 1#5)).byteTag 4).isConc &&
       ((ps.getGprTag (.gpr 1#5)).byteTag 5).isConc &&
       ((ps.getGprTag (.gpr 1#5)).byteTag 6).isConc &&
       ((ps.getGprTag (.gpr 1#5)).byteTag 7).isConc &&
       (ps.fs.readReg64 (.gpr 1#5)).extractLsb' 32 32 == 0#32 &&
       (ps.fs.pc.toNat &&& 3) == 0 &&
       decide (ps.fs.pc.toNat + 0x58 ≤ Arm64.USER_VA_LIMIT)) = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hres : ps.resolveAddr (ps.fs.readReg64 (.gpr 0#5)) (ps.getGprTag (.gpr 0#5))
        0xfffffffffffffffc#64 4 with
    | none => rw [hres] at hstep; cases hstep
    | some ra =>
      rw [hres] at hstep
      dsimp only at hstep
      by_cases hmemw :
          (ps.fs.mem.fastCanRead ra.shadowEa 4 &&
           ps.fs.mem.read8 ra.shadowEa == 0#8 &&
           (ps.memTags.get ra.shadowEa).isConc &&
           checkZeroSlackDiamondWindow ps ps.fs.pc) = true
      · simp only [hmemw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        -- Unpack register & PC preconditions
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht5_b, hv5⟩, ht3_b⟩, hv3⟩, ht14_b⟩, ht15_b⟩, ht16_b⟩, ht17_b⟩, hv1hi⟩,
          hmod_b⟩, hlim⟩ := hpre
        have hmod : ps.fs.pc.toNat % 4 = 0 := by
          rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
        have ht5 : ps.getGprTag (.gpr 5#5) = .conc := regTag_eq_conc_of_isConc ht5_b
        have ht3 : ps.getGprTag (.gpr 3#5) = .conc := regTag_eq_conc_of_isConc ht3_b
        have hs_x5 : s.readReg64 (.gpr 5#5) = 0#64 := by
          rw [hag.readReg64_eq_of_conc ht5, hv5]
        have hs_x3 : (s.readReg64 (.gpr 3#5)).toNat < 32 := by
          rw [hag.readReg64_eq_of_conc ht3]; exact hv3
        have hs_x1hi : (s.readReg64 (.gpr 1#5)).extractLsb' 32 32 = 0#32 := by
          have hb := RegTag.agrees_toByteTag8 (hag.readReg64_agrees (.gpr 1#5))
          have hb4 := hb 4 (by omega)
          have hb5 := hb 5 (by omega)
          have hb6 := hb 6 (by omega)
          have hb7 := hb 7 (by omega)
          have ht14 : (ps.getGprTag (.gpr 1#5)).toByteTag8.get 4 = .conc :=
            (ByteTag.isConc_iff _).mp ht14_b
          have ht15 : (ps.getGprTag (.gpr 1#5)).toByteTag8.get 5 = .conc :=
            (ByteTag.isConc_iff _).mp ht15_b
          have ht16 : (ps.getGprTag (.gpr 1#5)).toByteTag8.get 6 = .conc :=
            (ByteTag.isConc_iff _).mp ht16_b
          have ht17 : (ps.getGprTag (.gpr 1#5)).toByteTag8.get 7 = .conc :=
            (ByteTag.isConc_iff _).mp ht17_b
          rw [ht14] at hb4; rw [ht15] at hb5; rw [ht16] at hb6; rw [ht17] at hb7
          rw [bv64_hi32_eq_of_bytes hb4 hb5 hb6 hb7, hv1hi]
        -- Unpack memory & instruction-window preconditions
        simp only [Bool.and_eq_true, beq_iff_eq] at hmemw
        obtain ⟨⟨⟨hcr4_sh, hr8_sh⟩, hmt0_b⟩, hwin⟩ := hmemw
        have hmt0 : ps.memTags.get ra.shadowEa = .conc := (ByteTag.isConc_iff _).mp hmt0_b
        obtain ⟨_, hrealEa, hval⟩ :=
          Arm64PartialFastState.resolveAddr_sound hres (hag.readReg64_agrees (.gpr 0#5))
        obtain ⟨hcr4_s', hbytes_s⟩ := hag.resolvedAddr_canRead hval hcr4_sh
        have hcr4_s : s.mem.canRead (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffc#64) 4 = true := by
          rwa [hrealEa] at hcr4_s'
        obtain ⟨hcr1_s, hcr2_s'⟩ := mem_canRead_subrange4 hcr4_s
        have hcr2_s : s.mem.canRead (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64) 2 = true := by
          have hadd : s.readReg64 (.gpr 0#5) + 0xfffffffffffffffc#64 + 2#64 =
              s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64 := by bv_omega
          rwa [← hadd]
        have hr8_s : s.mem.read8 (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffc#64) = 0#8 := by
          have h0 := hbytes_s 0 (by omega)
          simp only [BitVec.add_zero] at h0
          rw [hmt0] at h0
          rw [← hrealEa, h0, ← FastMem.read8_eq, hr8_sh]
        -- Unpack all 19 verified instruction fetches from `checkZeroSlackDiamondWindow`
        unfold checkZeroSlackDiamondWindow at hwin
        simp only [Bool.and_eq_true] at hwin
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc9⟩, hc10⟩, hc11⟩, hc12⟩,
          hc13⟩, hc14⟩, hc15⟩, hc16⟩, hc17⟩, hc18⟩, hc19⟩, hc20⟩, hc21⟩ := hwin
        have hslot := fun {off : Nat} (hoff4 : off % 4 = 0) (hoff : off + 4 ≤ 0x58)
            {p : Arm64.Instr → Bool} {want : Arm64.Instr}
            (hchk : checkDiamondSlot ps (ps.fs.pc + BitVec.ofNat 64 off) p = true)
            (hp : ∀ inst, p inst = true → inst = want) =>
          let ⟨hm, hl⟩ := window_addr_props hmod hlim hoff4 hoff
          checkDiamondSlot_sound hag hm hl hchk hp
        have hf0 : Arm64.Program.pureMem.fetchMem s.mem s.pc =
            some (.cbz .W32 false (.gpr 4#5) 0x10#64) := by
          rw [hag.pc]
          exact checkDiamondSlot_sound hag hmod (by omega) hc0 (fun _ => isDiamondCbzW4_eq)
        have hf1 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x04#64) =
            some (.ldr .W32 .H16 false (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)) := by
          rw [hag.pc]; exact hslot (off := 0x04) (by omega) (by omega) hc1 (fun _ => isDiamondLdrhW1_eq)
        have hf2 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x08#64) =
            some (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false) := by
          rw [hag.pc]; exact hslot (off := 0x08) (by omega) (by omega) hc2 (fun _ => isDiamondAddW1_eq)
        have hf3 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x0c#64) =
            some (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64) := by
          rw [hag.pc]; exact hslot (off := 0x0c) (by omega) (by omega) hc3 (fun _ => isDiamondAndW1_eq)
        have hf4 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x10#64) =
            some (.ldr .W32 .B8 false (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)) := by
          rw [hag.pc]; exact hslot (off := 0x10) (by omega) (by omega) hc4 (fun _ => isDiamondLdrbW4_eq)
        have hf5 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x14#64) =
            some (.cbz .W32 false (.gpr 4#5) 0x10#64) := by
          rw [hag.pc]; exact hslot (off := 0x14) (by omega) (by omega) hc5 (fun _ => isDiamondCbzW4_eq)
        have hf9 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x24#64) =
            some (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) := by
          rw [hag.pc]; exact hslot (off := 0x24) (by omega) (by omega) hc9 (fun _ => isDiamondCmpX5W1_eq)
        have hf10 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x28#64) =
            some (.bCond .CS 0x30#64) := by
          rw [hag.pc]; exact hslot (off := 0x28) (by omega) (by omega) hc10 (fun _ => isDiamondBcs_eq)
        have hf11 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x2c#64) =
            some (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .LSR 5) := by
          rw [hag.pc]; exact hslot (off := 0x2c) (by omega) (by omega) hc11 (fun _ => isDiamondOrrX3Lsr5_eq)
        have hf12 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x30#64) =
            some (.logicalShift .W32 .ORN (.gpr 7#5) .xzr (.gpr 5#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x30) (by omega) (by omega) hc12 (fun _ => isDiamondOrnW7_eq)
        have hf13 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x34#64) =
            some (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 2) := by
          rw [hag.pc]; exact hslot (off := 0x34) (by omega) (by omega) hc13 (fun _ => isDiamondOrrX3Lsr2_eq)
        have hf14 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x38#64) =
            some (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 4) := by
          rw [hag.pc]; exact hslot (off := 0x38) (by omega) (by omega) hc14 (fun _ => isDiamondOrrX3Lsr4_eq)
        have hf15 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x3c#64) =
            some (.logicalShift .W32 .AND (.gpr 8#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x3c) (by omega) (by omega) hc15 (fun _ => isDiamondAndW8_eq)
        have hf16 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x40#64) =
            some (.logicalShift .W32 .AND (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x40) (by omega) (by omega) hc16 (fun _ => isDiamondAndW1W3_eq)
        have hf17 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x44#64) =
            some (.addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x44) (by omega) (by omega) hc17 (fun _ => isDiamondCmpX5X1_eq)
        have hf18 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x48#64) =
            some (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 7#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x48) (by omega) (by omega) hc18 (fun _ => isDiamondAddW1W8W7_eq)
        have hf19 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x4c#64) =
            some (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 8#5) .CC) := by
          rw [hag.pc]; exact hslot (off := 0x4c) (by omega) (by omega) hc19 (fun _ => isDiamondCselW1_eq)
        have hf20 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x50#64) =
            some (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) := by
          rw [hag.pc]; exact hslot (off := 0x50) (by omega) (by omega) hc20 (fun _ => isDiamondCmpX5W1_eq)
        have hf21 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x54#64) =
            some (.bCond .CC 0xffffffffffffffc4#64) := by
          rw [hag.pc]; exact hslot (off := 0x54) (by omega) (by omega) hc21 (fun _ => isDiamondBcc_eq)
        -- Tail continuation from `s17` at `s.pc + 0x44` (slot 17)
        have htail : ∀ (s17 : Arm64.State) (tr17 : List Arm64.Effect),
            DiamondBaseEq s s17 →
            s17.pc = s.pc + 0x44#64 →
            s17.readReg64 (.gpr 5#5) = 0#64 →
            s17.readReg64 (.gpr 1#5) = 0#64 →
            s17.readReg64 (.gpr 4#5) = 0#64 →
            s17.readReg64 (.gpr 8#5) = 0#64 →
            (∀ i : BitVec 5, i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 7#5 → i ≠ 8#5 →
              s17.regs.read i = s.regs.read i) →
            (AsmCore.ctTrace? tr17).isSome = true →
            Arm64.StepReachesTrace Arm64.Program.pureMem
              (fun sf trf => ∃ ρ', (zeroSlackDiamondPostState ps).Agrees ρ' sf ∧
                s.mem.KeepsFrozen sf.mem ∧
                sf.mem = s.mem ∧
                (zeroSlackDiamondPostState ps).fs.mem = ps.fs.mem ∧
                (zeroSlackDiamondPostState ps).guardedStatic = ps.guardedStatic ∧
                (AsmCore.ctTrace? trf).isSome = true) s17 tr17 := by
          intro s17 tr17 h17base h17pc h17x5 h17x1 h17x4 h17x8 h17other h17ct
          have h17st : s17.status = .Running := h17base.status.trans hrun
          -- Slot 17: cmp x5, x1 => pstate := pZero (c = true)
          refine stepReachesTrace_pure_step h17st (by rw [h17base.mem, h17pc]; exact hf17)
            rfl h17ct fun tr18 h18ct => ?_
          let pZero := (Arm64.AddWithCarry64 0#64 (~~~0#64) true).2
          have hs18_eq : Arm64.execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .LSL 0) s17 =
              (s17.setPState pZero).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execAddSubShift, Arm64.CpuState.readReg]
            rw [h17x5, h17x1]; rfl
          rw [hs18_eq]
          let s18 := (s17.setPState pZero).advancePC
          change Arm64.StepReachesTrace _ _ s18 _
          have hs18_pc : s18.pc = s.pc + 0x48#64 := by
            dsimp only [s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState]
            rw [h17pc]; bv_omega
          -- Slot 18: add w1, w8, w7
          refine stepReachesTrace_pure_step h17st
            (by rw [show s18.mem = s.mem from h17base.mem, hs18_pc]; exact hf18)
            rfl h18ct fun tr19 h19ct => ?_
          let v18 := (Arm64.evalAddSub .W32 .ADD (s18.readReg .W32 (.gpr 8#5))
            (Arm64.shiftVal .W32 (s18.readReg .W32 (.gpr 7#5)) .LSL 0) none).1
          have hs19_eq : Arm64.execInstPure (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 7#5) .LSL 0) s18 =
              (s18.writeReg .W32 (.gpr 1#5) v18).advancePC := rfl
          rw [hs19_eq]
          let s19 := (s18.writeReg .W32 (.gpr 1#5) v18).advancePC
          change Arm64.StepReachesTrace _ _ s19 _
          have hs19_pc : s19.pc = s.pc + 0x4c#64 := by
            dsimp only [s19, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs18_pc]; bv_omega
          have hs19_cc : Arm64.ConditionHolds .CC s19.pstate = false := by
            dsimp only [s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
              Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64]
            decide
          have hs19_w8 : s19.readReg .W32 (.gpr 8#5) = 0#64 := by
            dsimp only [s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
              Arm64.CpuState.readReg, Arm64.CpuState.readReg32, Arm64.CpuState.readReg64,
              Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
              Arm64.RegFile.write]
            simp only [show (8#5 == 31#5) = false from rfl, show (1#5 == 31#5) = false from rfl,
              show (8#5 : BitVec 5) ≠ 1#5 by decide, Bool.false_eq_true, ↓reduceIte]
            have h8 := h17x8
            dsimp only [Arm64.CpuState.readReg64, Arm64.RegFile.read] at h8
            simp only [show (8#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h8
            rw [h8]; rfl
          -- Slot 19: csel w1, w1, w8, cc => w1 := w8 = 0
          refine stepReachesTrace_pure_step h17st
            (by rw [show s19.mem = s.mem from h17base.mem, hs19_pc]; exact hf19)
            rfl h19ct fun tr20 h20ct => ?_
          have hs20_eq : Arm64.execInstPure (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 8#5) .CC) s19 =
              (s19.writeReg .W32 (.gpr 1#5) 0#64).advancePC := by
            simp [Arm64.execInstPure, Arm64.execCondSelect, hs19_cc, hs19_w8]
          rw [hs20_eq]
          let s20 := (s19.writeReg .W32 (.gpr 1#5) 0#64).advancePC
          change Arm64.StepReachesTrace _ _ s20 _
          have hs20_pc : s20.pc = s.pc + 0x50#64 := by
            dsimp only [s20, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs19_pc]; bv_omega
          have hs20_x5 : s20.readReg .W64 (.gpr 5#5) = 0#64 := by
            dsimp only [s20, s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
              Arm64.CpuState.readReg, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp only [show (5#5 == 31#5) = false from rfl, show (1#5 == 31#5) = false from rfl,
              show (5#5 : BitVec 5) ≠ 1#5 by decide, Bool.false_eq_true, ↓reduceIte]
            exact h17x5
          have hs20_x1 : s20.readReg64 (.gpr 1#5) = 0#64 := by
            dsimp only [s20, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64,
              Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
              Arm64.RegFile.write]
            simp
          -- Slot 20: cmp x5, w1, sxtw => pstate := pZero (c = true)
          refine stepReachesTrace_pure_step h17st
            (by rw [show s20.mem = s.mem from h17base.mem, hs20_pc]; exact hf20)
            rfl h20ct fun tr21 h21ct => ?_
          have hs21_eq : Arm64.execInstPure (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) s20 =
              (s20.setPState pZero).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execAddSubExt]
            rw [hs20_x5, hs20_x1]; rfl
          rw [hs21_eq]
          let s21 := (s20.setPState pZero).advancePC
          change Arm64.StepReachesTrace _ _ s21 _
          have hs21_pc : s21.pc = s.pc + 0x54#64 := by
            dsimp only [s21, Arm64.CpuState.advancePC, Arm64.CpuState.setPState]
            rw [hs20_pc]; bv_omega
          -- Slot 21: b.cc -0x3c => not taken, falls through to s.pc + 0x58
          refine stepReachesTrace_pure_step h17st
            (by rw [show s21.mem = s.mem from h17base.mem, hs21_pc]; exact hf21)
            rfl h21ct fun trf hfct => ?_
          have hsf_eq : Arm64.execInstPure (.bCond .CC 0xffffffffffffffc4#64) s21 = s21.advancePC := by
            have hcc : Arm64.ConditionHolds .CC pZero = false := by decide
            simp [Arm64.execInstPure, s21, Arm64.CpuState.advancePC, Arm64.CpuState.setPState, hcc]
          rw [hsf_eq]
          refine .here ⟨ρ, ?_,
            (by rw [show s21.advancePC.mem = s.mem from h17base.mem]; exact DecCache.keepsFrozen_of_cells fun _ _ => rfl),
            h17base.mem, (by simp [zeroSlackDiamondPostState]),
            (by simp [zeroSlackDiamondPostState]), hfct⟩
          refine zeroSlackDiamondPostState_agrees hag
            ⟨h17base.vregs, h17base.sp, h17base.mem, h17base.tpidrEl0, h17base.fpsr,
             h17base.dit, h17base.exclFails, h17base.status, h17base.os⟩
            (by dsimp only [Arm64.CpuState.advancePC]; rw [hs21_pc]; bv_omega)
            (by
              dsimp only [s21, s20, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp)
            (by
              dsimp only [s21, s20, s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl,
                show (4#5 : BitVec 5) ≠ 1#5 by decide, Bool.false_eq_true, ↓reduceIte]
              simpa [Arm64.CpuState.readReg64, Arm64.RegFile.read] using h17x4)
            (fun i hi1 hi3 hi4 hi7 hi8 => by
              dsimp only [s21, s20, s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl, hi1, Bool.false_eq_true, ↓reduceIte]
              exact h17other i hi1 hi3 hi4 hi7 hi8)
        -- Mid continuation from `s11` at `s.pc + 0x2c` (slot 11)
        have hmid : ∀ (s11 : Arm64.State) (tr11 : List Arm64.Effect),
            DiamondBaseEq s s11 →
            s11.pc = s.pc + 0x2c#64 →
            s11.readReg64 (.gpr 5#5) = 0#64 →
            (s11.readReg64 (.gpr 3#5)).toNat < 32 →
            s11.readReg64 (.gpr 4#5) = 0#64 →
            (∀ i : BitVec 5, i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 7#5 → i ≠ 8#5 →
              s11.regs.read i = s.regs.read i) →
            (AsmCore.ctTrace? tr11).isSome = true →
            Arm64.StepReachesTrace Arm64.Program.pureMem
              (fun sf trf => ∃ ρ', (zeroSlackDiamondPostState ps).Agrees ρ' sf ∧
                s.mem.KeepsFrozen sf.mem ∧
                sf.mem = s.mem ∧
                (zeroSlackDiamondPostState ps).fs.mem = ps.fs.mem ∧
                (zeroSlackDiamondPostState ps).guardedStatic = ps.guardedStatic ∧
                (AsmCore.ctTrace? trf).isSome = true) s11 tr11 := by
          intro s11 tr11 h11base h11pc h11x5 h11x3 h11x4 h11other h11ct
          have h11st : s11.status = .Running := h11base.status.trans hrun
          -- Slot 11: orr x3, x5, x3, lsr #5 => x3 := 0
          refine stepReachesTrace_pure_step h11st (by rw [h11base.mem, h11pc]; exact hf11)
            rfl h11ct fun tr12 h12ct => ?_
          have hs12_eq : Arm64.execInstPure (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .LSR 5) s11 =
              (s11.writeReg .W64 (.gpr 3#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift, Arm64.CpuState.readReg]
            rw [h11x5]
            unfold Arm64.shiftVal Arm64.shift64 Arm64.evalLogical
            simp [bv64_ushr5_eq_zero_of_lt32 h11x3]
          rw [hs12_eq]
          let s12 := (s11.writeReg .W64 (.gpr 3#5) 0#64).advancePC
          change Arm64.StepReachesTrace _ _ s12 _
          have hs12_pc : s12.pc = s.pc + 0x30#64 := by
            dsimp only [s12, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [h11pc]; bv_omega
          -- Slot 12: orn w7, wzr, w5
          refine stepReachesTrace_pure_step h11st
            (by rw [show s12.mem = s.mem from h11base.mem, hs12_pc]; exact hf12)
            rfl h12ct fun tr13 h13ct => ?_
          let v12 := (Arm64.evalLogical .W32 .ORN 0#64
            (Arm64.shiftVal .W32 (s12.readReg .W32 (.gpr 5#5)) .LSL 0) s12.pstate).1
          have hs13_eq : Arm64.execInstPure (.logicalShift .W32 .ORN (.gpr 7#5) .xzr (.gpr 5#5) .LSL 0) s12 =
              (s12.writeReg .W32 (.gpr 7#5) v12).advancePC := rfl
          rw [hs13_eq]
          let s13 := (s12.writeReg .W32 (.gpr 7#5) v12).advancePC
          change Arm64.StepReachesTrace _ _ s13 _
          have hs13_pc : s13.pc = s.pc + 0x34#64 := by
            dsimp only [s13, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs12_pc]; bv_omega
          have hs13_x3 : s13.readReg .W64 (.gpr 3#5) = 0#64 := by
            dsimp only [s13, s12, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
              Arm64.RegFile.read, Arm64.RegFile.write]
            simp [show (3#5 : BitVec 5) ≠ 7#5 by decide]
          -- Slot 13: orr x3, x3, x3, lsr #2 => x3 := 0
          refine stepReachesTrace_pure_step h11st
            (by rw [show s13.mem = s.mem from h11base.mem, hs13_pc]; exact hf13)
            rfl h13ct fun tr14 h14ct => ?_
          have hs14_eq : Arm64.execInstPure (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 2) s13 =
              (s13.writeReg .W64 (.gpr 3#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
            rw [hs13_x3]; rfl
          rw [hs14_eq]
          let s14 := (s13.writeReg .W64 (.gpr 3#5) 0#64).advancePC
          change Arm64.StepReachesTrace _ _ s14 _
          have hs14_pc : s14.pc = s.pc + 0x38#64 := by
            dsimp only [s14, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs13_pc]; bv_omega
          have hs14_x3 : s14.readReg .W64 (.gpr 3#5) = 0#64 := by
            dsimp only [s14, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
              Arm64.RegFile.read, Arm64.RegFile.write]
            simp
          -- Slot 14: orr x3, x3, x3, lsr #4 => x3 := 0
          refine stepReachesTrace_pure_step h11st
            (by rw [show s14.mem = s.mem from h11base.mem, hs14_pc]; exact hf14)
            rfl h14ct fun tr15 h15ct => ?_
          have hs15_eq : Arm64.execInstPure (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 4) s14 =
              (s14.writeReg .W64 (.gpr 3#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
            rw [hs14_x3]; rfl
          rw [hs15_eq]
          let s15 := (s14.writeReg .W64 (.gpr 3#5) 0#64).advancePC
          change Arm64.StepReachesTrace _ _ s15 _
          have hs15_pc : s15.pc = s.pc + 0x3c#64 := by
            dsimp only [s15, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs14_pc]; bv_omega
          have hs15_w3 : s15.readReg .W32 (.gpr 3#5) = 0#64 := by
            dsimp only [s15, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg32, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp
          -- Slot 15: and w8, w1, w3 => w8 := 0
          refine stepReachesTrace_pure_step h11st
            (by rw [show s15.mem = s.mem from h11base.mem, hs15_pc]; exact hf15)
            rfl h15ct fun tr16 h16ct => ?_
          have hs16_eq : Arm64.execInstPure (.logicalShift .W32 .AND (.gpr 8#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) s15 =
              (s15.writeReg .W32 (.gpr 8#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
            rw [hs15_w3]; unfold Arm64.shiftVal Arm64.shift32 Arm64.evalLogical; simp
          rw [hs16_eq]
          let s16 := (s15.writeReg .W32 (.gpr 8#5) 0#64).advancePC
          change Arm64.StepReachesTrace _ _ s16 _
          have hs16_pc : s16.pc = s.pc + 0x40#64 := by
            dsimp only [s16, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs15_pc]; bv_omega
          have hs16_w3 : s16.readReg .W32 (.gpr 3#5) = 0#64 := by
            dsimp only [s16, s15, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg32, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp [show (3#5 : BitVec 5) ≠ 8#5 by decide]
          -- Slot 16: and w1, w1, w3 => w1 := 0
          refine stepReachesTrace_pure_step h11st
            (by rw [show s16.mem = s.mem from h11base.mem, hs16_pc]; exact hf16)
            rfl h16ct fun tr17 h17ct => ?_
          have hs17_eq : Arm64.execInstPure (.logicalShift .W32 .AND (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) s16 =
              (s16.writeReg .W32 (.gpr 1#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
            rw [hs16_w3]; unfold Arm64.shiftVal Arm64.shift32 Arm64.evalLogical; simp
          rw [hs17_eq]
          refine htail ((s16.writeReg .W32 (.gpr 1#5) 0#64).advancePC) tr17
            ⟨h11base.vregs, h11base.sp, h11base.mem, h11base.tpidrEl0, h11base.fpsr,
             h11base.dit, h11base.exclFails, h11base.status, h11base.os⟩
            (by dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64]; rw [hs16_pc]; bv_omega)
            (by
              dsimp only [s16, s15, s14, s13, s12, Arm64.CpuState.advancePC,
                Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
                Arm64.RegFile.read, Arm64.RegFile.write]
              simp only [show (5#5 == 31#5) = false from rfl, show (1#5 == 31#5) = false from rfl,
                show (8#5 == 31#5) = false from rfl, show (3#5 == 31#5) = false from rfl,
                show (7#5 == 31#5) = false from rfl,
                show (5#5 : BitVec 5) ≠ 1#5 by decide, show (5#5 : BitVec 5) ≠ 8#5 by decide,
                show (5#5 : BitVec 5) ≠ 3#5 by decide, show (5#5 : BitVec 5) ≠ 7#5 by decide,
                Bool.false_eq_true, ↓reduceIte]
              exact h11x5)
            (by
              dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.readReg64,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp)
            (by
              dsimp only [s16, s15, s14, s13, s12, Arm64.CpuState.advancePC,
                Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
                Arm64.RegFile.read, Arm64.RegFile.write]
              simp only [show (4#5 == 31#5) = false from rfl, show (1#5 == 31#5) = false from rfl,
                show (8#5 == 31#5) = false from rfl, show (3#5 == 31#5) = false from rfl,
                show (7#5 == 31#5) = false from rfl,
                show (4#5 : BitVec 5) ≠ 1#5 by decide, show (4#5 : BitVec 5) ≠ 8#5 by decide,
                show (4#5 : BitVec 5) ≠ 3#5 by decide, show (4#5 : BitVec 5) ≠ 7#5 by decide,
                Bool.false_eq_true, ↓reduceIte]
              exact h11x4)
            (by
              dsimp only [s16, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp [show (8#5 : BitVec 5) ≠ 1#5 by decide])
            (fun i hi1 hi3 hi4 hi7 hi8 => by
              dsimp only [s16, s15, s14, s13, s12, Arm64.CpuState.advancePC,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl, show (8#5 == 31#5) = false from rfl,
                show (3#5 == 31#5) = false from rfl, show (7#5 == 31#5) = false from rfl,
                hi1, hi3, hi7, hi8, Bool.false_eq_true, ↓reduceIte]
              exact h11other i hi1 hi3 hi4 hi7 hi8)
            h17ct
        -- Unified continuation from `s4` at `s.pc + 0x10` (slot 4)
        have hcont : ∀ (s4 : Arm64.State) (tr4 : List Arm64.Effect),
            DiamondBaseEq s s4 →
            s4.pc = s.pc + 0x10#64 →
            (s4.readReg64 (.gpr 1#5)).extractLsb' 32 32 = 0#32 →
            (∀ i : BitVec 5, i ≠ 1#5 → s4.regs.read i = s.regs.read i) →
            (AsmCore.ctTrace? tr4).isSome = true →
            Arm64.StepReachesTrace Arm64.Program.pureMem
              (fun sf trf => ∃ ρ', (zeroSlackDiamondPostState ps).Agrees ρ' sf ∧
                s.mem.KeepsFrozen sf.mem ∧
                sf.mem = s.mem ∧
                (zeroSlackDiamondPostState ps).fs.mem = ps.fs.mem ∧
                (zeroSlackDiamondPostState ps).guardedStatic = ps.guardedStatic ∧
                (AsmCore.ctTrace? trf).isSome = true) s4 tr4 := by
          intro s4 tr4 h4base h4pc h4x1hi h4regs h4ct
          have h4st : s4.status = .Running := h4base.status.trans hrun
          have h4x0 : s4.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
            simpa [Arm64.CpuState.readReg64] using h4regs 0#5 (by decide)
          have h4x3 : (s4.readReg64 (.gpr 3#5)).toNat < 32 := by
            have h3 : s4.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by
              simpa [Arm64.CpuState.readReg64] using h4regs 3#5 (by decide)
            rw [h3]; exact hs_x3
          have h4x5 : s4.readReg64 (.gpr 5#5) = 0#64 := by
            have h5 : s4.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 5#5) := by
              simpa [Arm64.CpuState.readReg64] using h4regs 5#5 (by decide)
            rw [h5]; exact hs_x5
          -- Slot 4: ldurb w4, [x0, #-4] => w4 := 0
          refine stepReachesTrace_pure_step h4st (by rw [h4base.mem, h4pc]; exact hf4)
            rfl h4ct fun tr5 h5ct => ?_
          have hs5_eq : Arm64.execInstPure
              (.ldr .W32 .B8 false (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)) s4 =
              (s4.writeReg .W32 (.gpr 4#5) 0#64).advancePC := by
            simp only [Arm64.execInstPure, Arm64.execLdr, Arm64.checkAddrSPAligned,
              Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
              Arm64.MemWidth.bytes, h4base.mem, h4x0, hcr1_s, AsmCore.Mem.readSized, hr8_s]
            rfl
          rw [hs5_eq]
          let s5 := (s4.writeReg .W32 (.gpr 4#5) 0#64).advancePC
          change Arm64.StepReachesTrace _ _ s5 _
          have hs5_pc : s5.pc = s.pc + 0x14#64 := by
            dsimp only [s5, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [h4pc]; bv_omega
          -- Slot 5: cbz w4, +0x10 => taken, jumps to s.pc + 0x24 (slot 9)
          refine stepReachesTrace_pure_step h4st
            (by rw [show s5.mem = s.mem from h4base.mem, hs5_pc]; exact hf5)
            rfl h5ct fun tr9 h9ct => ?_
          have hs5_w4 : s5.readReg .W32 (.gpr 4#5) = 0#64 := by
            dsimp only [s5, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg32, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp
          have hs9_eq : Arm64.execInstPure (.cbz .W32 false (.gpr 4#5) 0x10#64) s5 =
              s5.setPC (s5.pc + 0x10#64) := by
            simp [Arm64.execInstPure, hs5_w4]
          rw [hs9_eq]
          let s9 := s5.setPC (s5.pc + 0x10#64)
          change Arm64.StepReachesTrace _ _ s9 _
          have hs9_pc : s9.pc = s.pc + 0x24#64 := by
            dsimp only [s9, Arm64.CpuState.setPC]; rw [hs5_pc]; bv_omega
          -- Slot 9: cmp x5, w1, sxtw
          refine stepReachesTrace_pure_step h4st
            (by rw [show s9.mem = s.mem from h4base.mem, hs9_pc]; exact hf9)
            rfl h9ct fun tr10 h10ct => ?_
          let v1 := s4.readReg64 (.gpr 1#5)
          have hs9_x5 : s9.readReg .W64 (.gpr 5#5) = 0#64 := by
            dsimp only [s9, s5, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
              Arm64.CpuState.readReg, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp only [show (5#5 == 31#5) = false from rfl, show (4#5 == 31#5) = false from rfl,
              show (5#5 : BitVec 5) ≠ 4#5 by decide, Bool.false_eq_true, ↓reduceIte]
            exact h4x5
          have hs9_x1 : s9.readReg64 (.gpr 1#5) = v1 := by
            dsimp only [s9, s5, v1, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
              Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
              Arm64.RegFile.read, Arm64.RegFile.write]
            simp [show (1#5 : BitVec 5) ≠ 4#5 by decide]
          let s10 := Arm64.execInstPure (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) s9
          change Arm64.StepReachesTrace _ _ s10 _
          have hs10_eq : s10 =
              (s9.setPState (Arm64.AddWithCarry64 0#64 (~~~(Arm64.extendVal .W64 v1 .SXTW 0)) true).2).advancePC := by
            dsimp only [s10, Arm64.execInstPure, Arm64.execAddSubExt]
            rw [hs9_x5, hs9_x1]
            unfold Arm64.evalAddSub; dsimp only; rfl
          have hs10_base : DiamondBaseEq s s10 := by
            rw [hs10_eq]
            exact ⟨h4base.vregs, h4base.sp, h4base.mem, h4base.tpidrEl0, h4base.fpsr,
              h4base.dit, h4base.exclFails, h4base.status, h4base.os⟩
          have hs10_pc : s10.pc = s.pc + 0x28#64 := by
            rw [hs10_eq]; dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.setPState]
            rw [hs9_pc]; bv_omega
          have hs10_c : s10.pstate.c = (v1.truncate 32 == 0#32) := by
            rw [hs10_eq]; dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.setPState]
            rw [bv64_addWithCarry_zero_sub_c]
            by_cases h0 : v1.truncate 32 = 0#32
            · have hsx := (bv64_sxtw_eq_zero_iff v1).mpr h0; simp [h0, hsx]
            · have hsx : Arm64.extendVal .W64 v1 .SXTW 0 ≠ 0#64 :=
                fun h => h0 ((bv64_sxtw_eq_zero_iff v1).mp h)
              simp [beq_false_of_ne h0, beq_false_of_ne hsx]
          -- Slot 10: b.cs +0x30
          refine stepReachesTrace_pure_step (hs10_base.status.trans hrun)
            (by rw [hs10_base.mem, hs10_pc]; exact hf10) rfl h10ct fun tr11 h11ct => ?_
          by_cases hv1z : v1.truncate 32 = 0#32
          · -- Subcase A: v1 = 0, b.cs jumps directly to s.pc + 0x58
            have hv1_64 : v1 = 0#64 := bv64_eq_zero_of_trunc32_hi32 hv1z h4x1hi
            have hcond_cs : Arm64.ConditionHolds .CS s10.pstate = true := by
              simp [Arm64.ConditionHolds, hs10_c, hv1z]
            have hsf_eq : Arm64.execInstPure (.bCond .CS 0x30#64) s10 =
                s10.setPC (s10.pc + 0x30#64) := by
              simp [Arm64.execInstPure, hcond_cs]
            rw [hsf_eq]
            refine .here ⟨ρ, ?_,
              (by rw [show (s10.setPC (s10.pc + 0x30#64)).mem = s.mem from hs10_base.mem]; exact DecCache.keepsFrozen_of_cells fun _ _ => rfl),
              hs10_base.mem, (by simp [zeroSlackDiamondPostState]),
              (by simp [zeroSlackDiamondPostState]), h11ct⟩
            refine zeroSlackDiamondPostState_agrees hag
              ⟨hs10_base.vregs, hs10_base.sp, hs10_base.mem, hs10_base.tpidrEl0, hs10_base.fpsr,
               hs10_base.dit, hs10_base.exclFails, hs10_base.status, hs10_base.os⟩
              (by dsimp only [Arm64.CpuState.setPC]; rw [hs10_pc]; bv_omega)
              (by
                rw [hs10_eq]
                dsimp only [Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, s9, s5, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp only [show (4#5 == 31#5) = false from rfl,
                  show (1#5 : BitVec 5) ≠ 4#5 by decide, Bool.false_eq_true, ↓reduceIte]
                simpa [v1, Arm64.CpuState.readReg64, Arm64.RegFile.read] using hv1_64)
              (by
                rw [hs10_eq]
                dsimp only [Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, s9, s5, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp)
              (fun i hi1 _ hi4 _ _ => by
                rw [hs10_eq]
                dsimp only [Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, s9, s5, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp only [show (4#5 == 31#5) = false from rfl, hi4, Bool.false_eq_true, ↓reduceIte]
                exact h4regs i hi1)
          · -- Subcase B: v1 ≠ 0, falls through slots 11..21 to s.pc + 0x58
            have hcond_cs : Arm64.ConditionHolds .CS s10.pstate = false := by
              simp [Arm64.ConditionHolds, hs10_c, beq_false_of_ne hv1z]
            have hs11_eq : Arm64.execInstPure (.bCond .CS 0x30#64) s10 = s10.advancePC := by
              simp [Arm64.execInstPure, hcond_cs]
            rw [hs11_eq]
            exact hmid s10.advancePC tr11
              ⟨hs10_base.vregs, hs10_base.sp, hs10_base.mem, hs10_base.tpidrEl0, hs10_base.fpsr,
               hs10_base.dit, hs10_base.exclFails, hs10_base.status, hs10_base.os⟩
              (by dsimp only [Arm64.CpuState.advancePC]; rw [hs10_pc]; bv_omega)
              (by dsimp only [Arm64.CpuState.advancePC]; rw [hs10_eq]; exact hs9_x5)
              (by
                dsimp only [Arm64.CpuState.advancePC]; rw [hs10_eq]
                dsimp only [s9, s5, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp only [show (3#5 == 31#5) = false from rfl,
                  show (4#5 == 31#5) = false from rfl,
                  show (3#5 : BitVec 5) ≠ 4#5 by decide, Bool.false_eq_true, ↓reduceIte]
                exact h4x3)
              (by
                dsimp only [Arm64.CpuState.advancePC]; rw [hs10_eq]
                dsimp only [s9, s5, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp)
              (fun i hi1 _ hi4 _ _ => by
                dsimp only [Arm64.CpuState.advancePC]; rw [hs10_eq]
                dsimp only [s9, s5, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
                  Arm64.RegFile.read, Arm64.RegFile.write]
                simp only [show (4#5 == 31#5) = false from rfl, hi4, Bool.false_eq_true, ↓reduceIte]
                exact h4regs i hi1)
              h11ct
        -- Entry slot 0: cbz w4, +0x10
        refine stepReachesTrace_pure_step hrun hf0 rfl hct_tr fun tr1 h1ct => ?_
        by_cases hw4 : (s.readReg .W32 (.gpr 4#5) == 0#64) = true
        · -- Path A: w4 == 0, jumps directly to slot 4
          have hcbz : Arm64.execInstPure (.cbz .W32 false (.gpr 4#5) 0x10#64) s =
              s.setPC (s.pc + 0x10#64) := by
            simp [Arm64.execInstPure, hw4]
          rw [hcbz]
          exact hcont (s.setPC (s.pc + 0x10#64)) tr1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            rfl hs_x1hi (fun _ _ => rfl) h1ct
        · -- Path B: w4 ≠ 0, executes slots 1, 2, 3 to reach slot 4
          have hcbz : Arm64.execInstPure (.cbz .W32 false (.gpr 4#5) 0x10#64) s = s.advancePC := by
            simp [Arm64.execInstPure, Bool.eq_false_iff.mpr hw4]
          rw [hcbz]
          let s1 := s.advancePC
          change Arm64.StepReachesTrace _ _ s1 _
          have hs1_pc : s1.pc = s.pc + 0x04#64 := rfl
          -- Slot 1: ldurh w1, [x0, #-2]
          refine stepReachesTrace_pure_step hrun (by rw [hs1_pc]; exact hf1)
            rfl h1ct fun tr2 h2ct => ?_
          have hs2_eq : Arm64.execInstPure
              (.ldr .W32 .H16 false (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)) s1 =
              (s1.writeReg .W32 (.gpr 1#5)
                (s.mem.readSized .H16 false (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64))).advancePC := by
            have hs1_mem : s1.mem = s.mem := rfl
            have hs1_x0 : s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := rfl
            simp only [Arm64.execInstPure, Arm64.execLdr, Arm64.checkAddrSPAligned,
              Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
              Arm64.MemWidth.bytes, hs1_mem, hs1_x0, hcr2_s]
            rfl
          rw [hs2_eq]
          let v2 := s.mem.readSized .H16 false (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64)
          let s2 := (s1.writeReg .W32 (.gpr 1#5) v2).advancePC
          change Arm64.StepReachesTrace _ _ s2 _
          have hs2_pc : s2.pc = s.pc + 0x08#64 := by
            dsimp only [s2, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs1_pc]; bv_omega
          -- Slot 2: add w1, w1, #1
          refine stepReachesTrace_pure_step hrun (by rw [hs2_pc]; exact hf2)
            rfl h2ct fun tr3 h3ct => ?_
          let v3 := (Arm64.evalAddSub .W32 .ADD (s2.readReg .W32 (.gpr 1#5))
            (BitVec.zeroExtend 64 1#12) none).1
          have hs3_eq : Arm64.execInstPure (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false) s2 =
              (s2.writeReg .W32 (.gpr 1#5) v3).advancePC := rfl
          rw [hs3_eq]
          let s3 := (s2.writeReg .W32 (.gpr 1#5) v3).advancePC
          change Arm64.StepReachesTrace _ _ s3 _
          have hs3_pc : s3.pc = s.pc + 0x0c#64 := by
            dsimp only [s3, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs2_pc]; bv_omega
          -- Slot 3: and w1, w1, #0xff
          refine stepReachesTrace_pure_step hrun (by rw [hs3_pc]; exact hf3)
            rfl h3ct fun tr4 h4ct => ?_
          let v4' := (Arm64.evalLogical .W32 .AND (s3.readReg .W32 (.gpr 1#5))
            0x000000ff000000ff#64 s3.pstate).1
          have hs4'_eq : Arm64.execInstPure (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64) s3 =
              (s3.writeReg .W32 (.gpr 1#5) v4').advancePC := rfl
          rw [hs4'_eq]
          refine hcont ((s3.writeReg .W32 (.gpr 1#5) v4').advancePC) tr4
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64]; rw [hs3_pc]; bv_omega)
            (by
              dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.readReg64,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              apply BitVec.eq_of_getLsbD_eq; intro k hk
              simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.truncate,
                BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
                show 32 + k < 64 by omega, show ¬ (32 + k < 32) by omega,
                decide_false, Bool.false_and, BitVec.getLsbD_zero])
            (fun i hi1 => by
              dsimp only [s3, s2, s1, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
                Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl, hi1, Bool.false_eq_true, ↓reduceIte])
            h4ct
      · simp only [Bool.eq_false_iff.mpr hmemw, Bool.not_false, ↓reduceIte] at hstep
        cases hstep
  · simp only [Bool.eq_false_iff.mpr hpre, Bool.not_false, ↓reduceIte] at hstep
    cases hstep

private theorem stepReachesTrace_mono {P : Arm64.Program}
    {Q₁ Q₂ : Arm64.State → List Arm64.Effect → Prop}
    (himp : ∀ s' tr', Q₁ s' tr' → Q₂ s' tr')
    {s : Arm64.State} {tr : List Arm64.Effect}
    (h : Arm64.StepReachesTrace P Q₁ s tr) :
    Arm64.StepReachesTrace P Q₂ s tr := by
  induction h with
  | here hp => exact .here (himp _ _ hp)
  | step hrun' hprog _ ih => exact .step hrun' hprog ih

/-- Constant-time (`StepReachesTrace`) soundness of `tryStepZeroSlackDiamond` under
    `Arm64.Program.pureMem`: every dynamic path through the zero-slack diamond executes only pure,
    read-only, `.varTime`-free instructions and reconverges at `ps'` while preserving `Agrees`,
    `KeepsFrozen`, and `(AsmCore.ctTrace? tr').isSome = true`. -/
theorem tryStepZeroSlackDiamond_sound_ct
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, _, hct⟩ => ⟨ρ', hag', hkf, hct⟩)
    (tryStepZeroSlackDiamond_sound_ct_full hag hrun hct_tr hstep)

/-- Guarded constant-time (`StepReachesTrace`) soundness of `tryStepZeroSlackDiamond`: preserves
    `Agrees`, `KeepsFrozen`, `s'.mem = s.mem`, `ps'.fs.mem = ps.fs.mem`,
    `ps'.guardedStatic = ps.guardedStatic`, and `(AsmCore.ctTrace? tr').isSome = true`. -/
theorem tryStepZeroSlackDiamond_guarded_sound_ct
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, hmem, hfm, hgs, hct⟩ =>
      ⟨ρ', hag', hkf, hgs, fun hgm =>
        ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hfm]; exact hm) hgm,
         GuardedPreserved.of_eq hmem⟩, hct⟩)
    (tryStepZeroSlackDiamond_sound_ct_full hag hrun hct_tr hstep)

/-- Guarded relational soundness of `tryStepZeroSlackDiamond` under `Arm64.Program.pureMem`:
    preserves `Agrees`, `KeepsFrozen`, `ps'.guardedStatic = ps.guardedStatic`,
    `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem tryStepZeroSlackDiamond_guarded_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_stepReachesTrace
    (fun _ _ ⟨ρ', hag', hkf, hgs, hg, _⟩ => ⟨ρ', hag', hkf, hgs, hg⟩)
    (tryStepZeroSlackDiamond_guarded_sound_ct (tr := []) hag hrun rfl hstep)

/-- Relational soundness of `tryStepZeroSlackDiamond` under `Arm64.Program.pureMem`:
    every dynamic path through the zero-slack diamond executes pure read-only instructions and
    reconverges at `ps'` while preserving `Agrees` and `s.mem.KeepsFrozen`. -/
theorem tryStepZeroSlackDiamond_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_of_stepReachesTrace
    (fun _ _ ⟨ρ', hag', hkf, _⟩ => ⟨ρ', hag', hkf⟩)
    (tryStepZeroSlackDiamond_sound_ct (tr := []) hag hrun rfl hstep)

end ProofLib.Arm64.FastExec
