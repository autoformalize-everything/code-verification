/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.FastExec
public import ProofLib.Arm64.FastExec.DecCache
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.EvalHotAlu
public import ProofLib.Arm64.FastExec.EvalHotMem
public import ProofLib.Arm64.FastExec.EvalFallback
public import ProofLib.Arm64.FastExec.FastSyscalls
public import ProofLib.Arm64.FastExec.ReconvergentDiamond

/-!
# AArch64 Fast Partial-Execution Runner & Whole-Binary Drivers (`ProofLib.Arm64.FastExec.Runner`)

- **Layer / Role**: Top-level AArch64 fast-execution driver (`ProofLibFastExecArm64`, `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Cached Instruction Fetch & Decode (`fastFetchDecode`, `fastFetchDecode_sound`,
     `fastFetchDecode_guarded`)**:
     Queries the frozen `DecCache` in $O(1)$ before falling back to `FastMem.fastRead32Exec?`
     (populating the cache on frozen executable misses) or `FastMem.fastCanExec` (uncached
     fallback), proved sound against `Arm64.Program.pureMem.fetchMem`.
  2. **Unified Single-Step Dispatchers (`fastStep1PartialCore`, `fastStep1Partial`,
     `fastStep1PartialNoVarTimeCore`, `fastStep1PartialNoVarTime`, `fastStep1PartialCtCore`,
     `fastStep1PartialCt`)**:
     `fastStep1PartialCore` strictly dispatches 1 step: `SVC #0` to `fastExecSyscallPartial` (all
     25 modeled syscalls) and all other instructions through `evalHotAluPartial` →
     `evalHotMemPartial` → `evalFallbackPartial` with $O(1)$ hot-field WHNF forcing
     (`forceHotStep`) to prevent thunk accumulation during kernel reduction. `fastStep1Partial`,
     `fastStep1PartialNoVarTime`, and `fastStep1PartialCt` add a zero-overhead fallback to
     `tryStepZeroSlackDiamond` for reconvergent zero-slack diamonds, with guarded soundness
     theorems preserving `Agrees`, `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`, and
     `GuardedPreserved` for both `Arm64.StepReaches` and `Arm64.StepReachesTrace`.
  3. **Balanced Binary-Tree & Exact-Count Multi-Step Runners (`fastRunPowPartial`,
     `fastRunStepsPartial`, `fastRunUntilPcPartial`, `fastRunUntilExitPartial`, and CT variants)**:
     Run up to `2 ^ k` or exact `n` steps with logarithmic recursion depth, short-circuiting on
     non-`.Running` states or breakpoint `targetPc`, with both standard (`*_sound`) and guarded
     (`*_guarded_sound`) `StepReaches` / `StepReachesTrace` soundness theorems.
  4. **Computable ELF Initialization (`initElfPartialState`, `initElfPartialState_agrees`,
     `initElfPartialState_exists_loadState`, `initElfPartialState_guardedStaticMapped`)**:
     Computably initializes `Arm64PartialFastState` directly from a validated
     `FastElfCore.FastElfDesc`, lazy `FastRegion`s, and `AsmCore.Process.ProcessInputs`, proving
     both `ElfImage.loadState` success and initial `Agrees (fun _ => 0#64) s0`.
  5. **Whole-Binary Process & Hook Composition Theorems (`FastOutcomeAgrees`,
     `FastOutcomeAgrees.checkStderrIn_sound`, `FastOutcomeAgrees.matchesFilesExcluding_sound`,
     `processRunsTo_of_fastRunUntilExit`, `elfRunsTo_of_fastRunUntilExit`,
     `composePartialHookStep`, `elfRunsTo_of_fastRunWithHook`, and CT counterparts)**:
     Lift fast partial execution—optionally spliced with verified Hoare/subroutine hooks via
     `HoareHookBridge` and `applyHookReturn`—directly to `Arm64.Process.ProcessRunsTo` and
     `Arm64.Process.ElfRunsTo`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. $O(1)$ Hot-Field WHNF Forcing & Cached Fetch/Decode (`fastFetchDecode`) -/

/-- Force the outer `FastMem` constructor and top dirty-map root to WHNF in $O(1)$ without
    traversing segment lists or previous VMA layers. -/
@[expose, inline] def forceFastMemHead {α : Type} : FastMem → (FastMem → α) → α
  | .init baseRegs stackBase stackLen dirty, k =>
    dirty.force fun dirty' => k (.init baseRegs stackBase stackLen dirty')
  | .vmaOp prev op dirty, k =>
    dirty.force fun dirty' => k (.vmaOp prev op dirty')

@[simp] theorem forceFastMemHead_eq {α : Type} (fm : FastMem) (k : FastMem → α) :
    forceFastMemHead fm k = k fm := by
  cases fm <;> simp [forceFastMemHead]

/-- Force hot per-step fields of `Arm64PartialFastState` to WHNF in $O(1)$ (never traversing
    `FastFs` byte lists, `trace`, `mmaps`, or `memTags.layers`), preventing lazy thunk buildup
    across long kernel-reduction runs. -/
@[expose, inline] def forceHotStep {α : Type} (ps : Arm64PartialFastState)
    (k : Arm64PartialFastState → α) : α :=
  Arm64PartialFastState.casesOn (motive := fun _ => α) ps
    fun fs gprTags vregTags pstatePoison fpsrPoison ditPoison memTags mmaps nextMmapId
        staticLoEnd staticHiStart guardedStatic =>
      Arm64FastState.casesOn (motive := fun _ => α) fs
        fun regs vregs sp pc pstate fpsr tpidrEl0 dit exclFails status mem ffs decCache
            brkStart brk physMemAvail trace sigActions sigAltStack sigMask sigPending
            trackCt ctTrace? =>
          forceR32 regs fun regs =>
          forceR32 vregs fun vregs =>
          forceBv64 sp fun sp =>
          forceBv64 pc fun pc =>
          forcePState pstate fun pstate =>
          forceExecStatus status fun status =>
          forceFastMemHead mem fun mem =>
          decCache.force fun decCache =>
          forceR32 gprTags fun gprTags =>
          forceR32 vregTags fun vregTags =>
          forceBool pstatePoison fun pstatePoison =>
          forceBool fpsrPoison fun fpsrPoison =>
          forceBool ditPoison fun ditPoison =>
            k ⟨⟨regs, vregs, sp, pc, pstate, fpsr, tpidrEl0, dit, exclFails, status, mem,
                ffs, decCache, brkStart, brk, physMemAvail, trace, sigActions, sigAltStack,
                sigMask, sigPending, trackCt, ctTrace?⟩,
               gprTags, vregTags, pstatePoison, fpsrPoison, ditPoison, memTags, mmaps, nextMmapId,
               staticLoEnd, staticHiStart, guardedStatic⟩

@[simp] theorem forceHotStep_eq {α : Type} (ps : Arm64PartialFastState)
    (k : Arm64PartialFastState → α) : forceHotStep ps k = k ps := by
  rcases ps with ⟨fs, gprTags, vregTags, pstatePoison, fpsrPoison, ditPoison, memTags, mmaps,
    nextMmapId, staticLoEnd, staticHiStart, guardedStatic⟩
  cases fs
  simp only [forceHotStep, forceR32_eq, forceBv64_eq, forcePState_eq, forceExecStatus_eq,
    forceFastMemHead_eq, DecCache.force_eq, forceBool_eq]

/-- Force the result of a single step (`Option Arm64PartialFastState`) to WHNF in $O(1)$. -/
@[expose, inline] def forceOptHot (o : Option Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState) o none fun ps' =>
    forceHotStep ps' some

@[simp] theorem forceOptHot_eq (o : Option Arm64PartialFastState) :
    forceOptHot o = o := by
  cases o <;> simp [forceOptHot]

/-- Cached instruction fetch and decode at `ps.fs.pc`:
    1. Checks `ps.fs.decCache.get? ps.fs.pc` first ($O(1)$ hit, zero `FastMem` lookup or decode).
    2. On miss, verifies 4-byte alignment, 48-bit user VA bounds, and concrete memory tags across
       `[pc, pc + 4)`.
    3. Reads via `ps.fs.mem.fastRead32Exec? pc` (frozen executable `.text`), decodes via
       `Arm64.decode`, and inserts `(pc, inst)` into `decCache`; falls back to uncached
       `fastCanExec` + `read32` if executable memory is writable. -/
@[expose] def fastFetchDecode (ps : Arm64PartialFastState) :
    Option (Arm64.Instr × Arm64PartialFastState) :=
  let pc := ps.fs.pc
  Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
    (ps.fs.decCache.get? pc)
    (if (pc.toNat &&& 3) == 0 && decide (pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT) &&
        ps.memTags.isRangeAllConc pc 4 then
      Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
        (ps.fs.mem.fastRead32Exec? pc)
        (if ps.fs.mem.fastCanExec pc 4 then
          Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
            (Arm64.decode (ps.fs.mem.read32 pc))
            none
            fun inst => some (inst, ps)
        else none)
        fun w =>
          Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
            (Arm64.decode w)
            none
            fun inst => some (inst, ps.setDecCache (ps.fs.decCache.set pc inst))
    else none)
    fun inst => some (inst, ps)

private theorem bv64_and3_nat_eq_zero_iff (pc : BitVec 64) :
    ((pc.toNat &&& 3) == 0) = true ↔ pc.toNat % 4 = 0 := by
  rw [beq_iff_eq, Nat.and_two_pow_sub_one_eq_mod pc.toNat 2]

private theorem bv64_and3_eq_zero_of_mod4 {pc : BitVec 64} (h : pc.toNat % 4 = 0) :
    pc &&& 3#64 = 0#64 :=
  (bv64_and3_eq_zero_iff pc).mpr h

private theorem not_inActiveMmap_of_shadow_mapped {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {a : BitVec 64} (hmap : (ps.fs.mem.perm a).mapped = true) :
    ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
  intro r hr ⟨hact, hlo, hhi⟩
  have hlim : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT := (h.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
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
    {ps : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hmod : ps.fs.pc.toNat % 4 = 0)
    (hlim : ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hconc : ps.memTags.isRangeAllConc ps.fs.pc 4 = true)
    (hex : ps.fs.mem.toMem.canExec ps.fs.pc 4 = true) :
    s.mem.canExec ps.fs.pc 4 = true ∧
    (∀ j < 4, s.mem.perm (ps.fs.pc + BitVec.ofNat 64 j) =
      ps.fs.mem.toMem.perm (ps.fs.pc + BitVec.ofNat 64 j)) ∧
    s.mem.read32 ps.fs.pc = ps.fs.mem.toMem.read32 ps.fs.pc := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hex4 := DecCache.allPerm_four_iff.mp hex
  have hconc4 := PartialMemTags.isRangeAllConc_sound hconc
  have hbyte : ∀ j < 4,
      s.mem.perm (ps.fs.pc + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.perm (ps.fs.pc + BitVec.ofNat 64 j) ∧
      s.mem.read8 (ps.fs.pc + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.read8 (ps.fs.pc + BitVec.ofNat 64 j) := by
    intro j hj
    have hj_lt : (ps.fs.pc + BitVec.ofNat 64 j).toNat < Arm64.USER_VA_LIMIT := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hxj : (ps.fs.mem.perm (ps.fs.pc + BitVec.ofNat 64 j)).x = true := by
      rw [FastMem.perm_eq]; exact hex4 j hj
    have hmapj : (ps.fs.mem.perm (ps.fs.pc + BitVec.ofNat 64 j)).mapped = true :=
      perm_mapped_of_x hxj
    have hno := not_inActiveMmap_of_shadow_mapped hag hmapj
    obtain ⟨hperm, _, hread⟩ := hag.staticMem (ps.fs.pc + BitVec.ofNat 64 j) hj_lt hno
    have htag := hconc4 j hj
    have hread_eq := hread hmapj
    rw [htag] at hread_eq
    exact ⟨by rwa [FastMem.perm_eq] at hperm, by simpa [ByteTag.agrees, FastMem.read8_eq] using hread_eq⟩
  have hcanExec : s.mem.canExec ps.fs.pc 4 = true := by
    unfold AsmCore.Mem.canExec
    rw [DecCache.allPerm_four_iff]
    intro j hj
    rw [(hbyte j hj).1]
    exact hex4 j hj
  have hr0 := (hbyte 0 (by omega)).2
  have hr1 := (hbyte 1 (by omega)).2
  have hr2 := (hbyte 2 (by omega)).2
  have hr3 := (hbyte 3 (by omega)).2
  have hread32 : s.mem.read32 ps.fs.pc = ps.fs.mem.toMem.read32 ps.fs.pc := by
    unfold AsmCore.Mem.read32
    rw [show ps.fs.pc = ps.fs.pc + BitVec.ofNat 64 0 from by simp] at *
    rw [hr0, hr1, hr2, hr3]
  exact ⟨hcanExec, fun j hj => (hbyte j hj).1, hread32⟩

/-- Soundness of `fastFetchDecode`: a successful fetch certifies `Program.pureMem.fetchMem` on `s`
    and preserves `Agrees` (including `DecCache.Inv` when a newly fetched frozen instruction is
    cached). -/
theorem fastFetchDecode_sound {ρ : Nat → BitVec 64} {ps ps1 : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hfetch : fastFetchDecode ps = some (inst, ps1)) :
    Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst ∧ ps1.Agrees ρ s := by
  unfold fastFetchDecode at hfetch
  dsimp only at hfetch
  cases hget : ps.fs.decCache.get? ps.fs.pc with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hpair
    injection hpair with hinst hps1
    subst hinst hps1
    refine ⟨?_, hag⟩
    rw [hag.pc]
    exact DecCache.fetchMem_of_get? hag.decCacheInv hget Arm64.Program.pureMem
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch
    by_cases hchk : (((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT) &&
        ps.memTags.isRangeAllConc ps.fs.pc 4)) = true
    · simp only [hchk, ↓reduceIte] at hfetch
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hmod_b, hlim⟩, hconc⟩ := hchk
      have hmod : ps.fs.pc.toNat % 4 = 0 := (bv64_and3_nat_eq_zero_iff ps.fs.pc).mp hmod_b
      cases hfr : ps.fs.mem.fastRead32Exec? ps.fs.pc with
      | some w =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        cases hdec : Arm64.decode w with
        | none => rw [hdec] at hfetch; cases hfetch
        | some decInst =>
          rw [hdec] at hfetch
          injection hfetch with hpair
          injection hpair with hinst hps1
          subst hinst hps1
          obtain ⟨hex, hfrozen, hw_eq⟩ := FastMem.fastRead32Exec?_eq_some hag.permSound hfr
          obtain ⟨hcanExec_s, hperm_s, hread32_s⟩ :=
            fetchMem_of_static_exec hag hmod hlim hconc hex
          have hdec_s : Arm64.decode (s.mem.read32 ps.fs.pc) = some decInst := by
            rw [hread32_s, ← hw_eq, hdec]
          have hfm_s : Arm64.Program.pureMem.fetchMem s.mem s.pc = some decInst := by
            rw [hag.pc]
            unfold Arm64.CpuProgram.fetchMem
            simp [hmod, hcanExec_s, hdec_s]
          have hfr_s : ∀ j < 4, s.mem.Frozen (ps.fs.pc + BitVec.ofNat 64 j) := by
            intro j hj
            unfold AsmCore.Mem.Frozen
            rw [hperm_s j hj]
            exact hfrozen j hj
          have hdc_s : (ps.fs.decCache.set ps.fs.pc decInst).Inv s.mem :=
            DecCache.inv_set hag.decCacheInv (bv64_and3_eq_zero_of_mod4 hmod)
              hcanExec_s hfr_s hdec_s
          exact ⟨hfm_s, Arm64PartialFastState.setDecCache_agrees hag hdc_s⟩
      | none =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        by_cases hce : ps.fs.mem.fastCanExec ps.fs.pc 4 = true
        · simp only [hce, ↓reduceIte] at hfetch
          cases hdec : Arm64.decode (ps.fs.mem.read32 ps.fs.pc) with
          | none => rw [hdec] at hfetch; cases hfetch
          | some decInst =>
            rw [hdec] at hfetch
            injection hfetch with hpair
            injection hpair with hinst hps1
            subst hinst hps1
            have hex : ps.fs.mem.toMem.canExec ps.fs.pc 4 = true := by
              rwa [FastMem.fastCanExec_eq hag.permSound] at hce
            obtain ⟨hcanExec_s, _, hread32_s⟩ :=
              fetchMem_of_static_exec hag hmod hlim hconc hex
            have hdec_s : Arm64.decode (s.mem.read32 ps.fs.pc) = some decInst := by
              rw [hread32_s, ← FastMem.read32_eq, hdec]
            refine ⟨?_, hag⟩
            rw [hag.pc]
            unfold Arm64.CpuProgram.fetchMem
            simp [hmod, hcanExec_s, hdec_s]
        · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hfetch
          cases hfetch
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hfetch
      cases hfetch

/-- `fastFetchDecode` only updates `decCache`, leaving `guardedStatic` and `fs.mem` unchanged. -/
theorem fastFetchDecode_guarded {ps ps1 : Arm64PartialFastState} {inst : Arm64.Instr}
    (hfetch : fastFetchDecode ps = some (inst, ps1)) :
    ps1.guardedStatic = ps.guardedStatic ∧ ps1.fs.mem = ps.fs.mem := by
  unfold fastFetchDecode at hfetch
  dsimp only at hfetch
  cases hget : ps.fs.decCache.get? ps.fs.pc with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hpair
    injection hpair with _ hps1
    subst hps1
    exact ⟨rfl, rfl⟩
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch
    split at hfetch
    · cases hfr : ps.fs.mem.fastRead32Exec? ps.fs.pc with
      | some w =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        cases hdec : Arm64.decode w with
        | none => rw [hdec] at hfetch; cases hfetch
        | some decInst =>
          rw [hdec] at hfetch
          injection hfetch with hpair
          injection hpair with _ hps1
          subst hps1
          exact ⟨rfl, by simp [Arm64PartialFastState.setDecCache, Arm64FastState.withDecCache]⟩
      | none =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        split at hfetch
        · cases hdec : Arm64.decode (ps.fs.mem.read32 ps.fs.pc) with
          | none => rw [hdec] at hfetch; cases hfetch
          | some decInst =>
            rw [hdec] at hfetch
            injection hfetch with hpair
            injection hpair with _ hps1
            subst hps1
            exact ⟨rfl, rfl⟩
        · cases hfetch
    · cases hfetch

private theorem guardedStaticMapped_of_eq {ps ps1 : Arm64PartialFastState}
    (hgs : ps1.guardedStatic = ps.guardedStatic) (hfm : ps1.fs.mem = ps.fs.mem)
    (hgm : GuardedStaticMapped ps) : GuardedStaticMapped ps1 :=
  guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm

private theorem guarded_post_trans {ps0 ps1 ps2 : Arm64PartialFastState}
    {m0 m1 m2 : AsmCore.Memory}
    (hgs01 : ps1.guardedStatic = ps0.guardedStatic)
    (hg01 : GuardedStaticMapped ps0 →
      GuardedStaticMapped ps1 ∧ GuardedPreserved ps0.guardedStatic m0 m1)
    (hgs12 : ps2.guardedStatic = ps1.guardedStatic)
    (hg12 : GuardedStaticMapped ps1 →
      GuardedStaticMapped ps2 ∧ GuardedPreserved ps1.guardedStatic m1 m2) :
    ps2.guardedStatic = ps0.guardedStatic ∧
    (GuardedStaticMapped ps0 →
      GuardedStaticMapped ps2 ∧ GuardedPreserved ps0.guardedStatic m0 m2) :=
  ⟨hgs12.trans hgs01, fun hgm0 =>
    let ⟨hgm1, hgp01⟩ := hg01 hgm0
    let ⟨hgm2, hgp12⟩ := hg12 hgm1
    ⟨hgm2, GuardedPreserved.trans hgp01 (by rw [← hgs01]; exact hgp12)⟩⟩

/-! ## 2. Unified Single-Step Partial Dispatchers (`fastStep1PartialCore`, `fastStep1Partial`, & CT Variants) -/

/-- Tiered non-`SVC #0` partial evaluator: `evalHotAluPartial` → `evalHotMemPartial` →
    `evalFallbackPartial`. -/
@[expose, inline] def evalNonSvcPartial (ps : Arm64PartialFastState) (inst : Arm64.Instr) :
    Option Arm64PartialFastState :=
  optOrElse (evalHotAluPartial ps inst) fun _ =>
    optOrElse (evalHotMemPartial ps inst) fun _ =>
      evalFallbackPartial ps inst

/-- Guarded soundness of `evalNonSvcPartial`: preserves `Agrees`, `KeepsFrozen`, `inst ≠ SVC #0`,
    `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem evalNonSvcPartial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalNonSvcPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  unfold evalNonSvcPartial at hstep
  cases h1 : evalHotAluPartial ps inst with
  | some ps1 =>
    rw [h1] at hstep
    injection hstep with hps'; subst hps'
    exact evalHotAluPartial_guarded_sound hag h1
  | none =>
    rw [h1] at hstep
    dsimp only [optOrElse] at hstep
    cases h2 : evalHotMemPartial ps inst with
    | some ps2 =>
      rw [h2] at hstep
      injection hstep with hps'; subst hps'
      exact evalHotMemPartial_guarded_sound hag h2
    | none =>
      rw [h2] at hstep
      dsimp only [optOrElse] at hstep
      exact evalFallbackPartial_guarded_sound hag hstep

theorem evalNonSvcPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalNonSvcPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  obtain ⟨h1, h2, h3, _, _⟩ := evalNonSvcPartial_guarded_sound hag hstep
  exact ⟨h1, h2, h3⟩

/-- Strictly 1-step partial AArch64 dispatcher (without multi-step diamond fusion):
    - Returns `some ps` immediately if `ps.fs.status ≠ .Running`.
    - Fetches `(inst, ps1)` via `fastFetchDecode`.
    - Routes `SVC #0` to `fastExecSyscallPartial` (all 25 modeled syscalls) and all other
      instructions through `evalHotAluPartial` → `evalHotMemPartial` → `evalFallbackPartial`.
    - Forces hot state fields to WHNF in $O(1)$ (`forceOptHot`) to prevent thunk buildup. -/
@[expose] def fastStep1PartialCore (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status then some ps
  else
    optBind (fastFetchDecode ps) fun pair =>
      let inst := pair.1
      let ps1 := pair.2
      forceOptHot
        (if instIsSvc0 inst then fastExecSyscallPartial ps1
         else evalNonSvcPartial ps1 inst)

/-- Unified single-step partial AArch64 dispatcher: runs `fastStep1PartialCore` and, only when
    single-step partial execution fails (`none`), falls back to `tryStepZeroSlackDiamond` with
    zero hot-path overhead. -/
@[expose] def fastStep1Partial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  optOrElse (fastStep1PartialCore ps) fun _ => forceOptHot (tryStepZeroSlackDiamond ps)

/-- Strictly 1-step constant-time `.varTime`-guarded partial dispatcher covering all 25 modeled
    syscalls: fails closed (`none`) if a non-`SVC #0` instruction fails `instIsNoVarTime` or if an
    `SVC #0` step fails `svcStepIsNoVarTime`. -/
@[expose] def fastStep1PartialNoVarTimeCore (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status then some ps
  else
    optBind (fastFetchDecode ps) fun pair =>
      let inst := pair.1
      let ps1 := pair.2
      forceOptHot
        (if instIsSvc0 inst then
          if !(ps1.getGprTag .x8).isConc then none
          else
            let nr := ps1.fs.readReg64 .x8
            optBind (fastExecSyscallPartial ps1) fun ps' =>
              if svcStepIsNoVarTime nr ps'.fs.status then some ps' else none
         else if instIsNoVarTime inst then evalNonSvcPartial ps1 inst
         else none)

/-- Constant-time `.varTime`-guarded partial dispatcher with zero-slack reconvergent diamond
    fallback (`tryStepZeroSlackDiamond`, which is itself `.varTime`-free). -/
@[expose] def fastStep1PartialNoVarTime (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  optOrElse (fastStep1PartialNoVarTimeCore ps) fun _ => forceOptHot (tryStepZeroSlackDiamond ps)

/-- Syscall numbers whose 1-step `StepReachesTrace` `.varTime`-freedom is certified directly
    (`exit`, `exit_group`, `set_tid_address`, `getpid`, `gettid`). -/
@[expose, inline] def isDirectCtSvc (nr : BitVec 64) : Bool :=
  nr == Arm64.SYS_EXIT || nr == Arm64.SYS_EXIT_GROUP ||
    nr == Arm64.SYS_SET_TID_ADDRESS || nr == Arm64.SYS_GETPID || nr == Arm64.SYS_GETTID

/-- Strictly 1-step zero-allocation constant-time (`StepReachesTrace`) partial dispatcher:
    certifies `(AsmCore.ctTrace? tr).isSome = true` along every step for all `.varTime`-free
    non-`SVC #0` instructions (`instIsNoVarTime`) and direct `.varTime`-free syscalls
    (`exit`, `exit_group`, `set_tid_address`, `getpid`, `gettid`). -/
@[expose] def fastStep1PartialCtCore (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status then some ps
  else
    optBind (fastFetchDecode ps) fun pair =>
      let inst := pair.1
      let ps1 := pair.2
      forceOptHot
        (if instIsSvc0 inst then
          if !(ps1.getGprTag .x8).isConc then none
          else
            let nr := ps1.fs.readReg64 .x8
            if isDirectCtSvc nr then
              optBind (fastExecSyscallPartial ps1) fun ps' =>
                if svcStepIsNoVarTime nr ps'.fs.status then some ps' else none
            else none
         else if instIsNoVarTime inst then evalNonSvcPartial ps1 inst
         else none)

/-- Zero-allocation constant-time (`StepReachesTrace`) partial dispatcher with zero-slack
    reconvergent diamond fallback (`tryStepZeroSlackDiamond`). -/
@[expose] def fastStep1PartialCt (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  optOrElse (fastStep1PartialCtCore ps) fun _ => forceOptHot (tryStepZeroSlackDiamond ps)

private theorem isRunningStatus_eq_true_iff (st : AsmCore.ExecStatus) :
    isRunningStatus st = true ↔ st = .Running := by
  cases st <;> simp [isRunningStatus]

private theorem step_det_of_non_svc {prog : Arm64.Program} {s s' : Arm64.State} {inst : Arm64.Instr}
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

/-- Exact single-step guarded soundness of `fastStep1PartialCore` on a `.Running` state: certifies
    both progress (`∃ s', Step`) and universal 1-step post-state agreement (`Agrees`, `KeepsFrozen`,
    `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`). -/
theorem fastStep1PartialCore_step_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun_ps : ps.fs.status = .Running)
    (hstep : fastStep1PartialCore ps = some ps') :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) := by
  unfold fastStep1PartialCore at hstep
  have hrun_b : isRunningStatus ps.fs.status = true :=
    (isRunningStatus_eq_true_iff _).mpr hrun_ps
  simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hfd : fastFetchDecode ps with
  | none => rw [hfd] at hstep; cases hstep
  | some pair =>
    rcases pair with ⟨inst, ps1⟩
    rw [hfd] at hstep
    simp only [optBind, forceOptHot_eq] at hstep
    obtain ⟨hfetch, hag1⟩ := fastFetchDecode_sound hag hfd
    obtain ⟨hgs1, hfm1⟩ := fastFetchDecode_guarded hfd
    by_cases hsvc : instIsSvc0 inst = true
    · simp only [hsvc, ↓reduceIte] at hstep
      have hinst_svc : inst = .system false 0#16 := (instIsSvc0_eq_true_iff inst).mp hsvc
      subst hinst_svc
      obtain ⟨hrun, hprog, hnext⟩ := fastExecSyscallPartial_guarded_step_sound hag1 hfetch hstep
      refine ⟨hrun, hprog, fun s' hs' => ?_⟩
      obtain ⟨ρ', hag', hkf, hgs', hg'⟩ := hnext s' hs'
      refine ⟨ρ', hag', hkf, hgs'.trans hgs1, fun hgm => ?_⟩
      obtain ⟨hgm', hgp'⟩ := hg' (guardedStaticMapped_of_eq hgs1 hfm1 hgm)
      exact ⟨hgm', by rw [← hgs1]; exact hgp'⟩
    · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨hag', hkf, hne, hgs', hg'⟩ := evalNonSvcPartial_guarded_sound hag1 hstep
      have hrun : s.status = .Running := hag.status.trans hrun_ps
      refine ⟨hrun, ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetch hne⟩, fun s' hs' => ?_⟩
      rw [step_det_of_non_svc hfetch hne hs']
      refine ⟨ρ, hag', hkf, hgs'.trans hgs1, fun hgm => ?_⟩
      obtain ⟨hgm', hgp'⟩ := hg' (guardedStaticMapped_of_eq hgs1 hfm1 hgm)
      exact ⟨hgm', by rw [← hgs1]; exact hgp'⟩

/-- Exact single-step soundness of `fastStep1PartialCore` on a `.Running` state. -/
theorem fastStep1PartialCore_step_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun_ps : ps.fs.status = .Running)
    (hstep : fastStep1PartialCore ps = some ps') :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) := by
  obtain ⟨hrun, hprog, hnext⟩ := fastStep1PartialCore_step_guarded_sound hag hrun_ps hstep
  exact ⟨hrun, hprog, fun s' hs' =>
    let ⟨ρ', hag', hkf, _, _⟩ := hnext s' hs'
    ⟨ρ', hag', hkf⟩⟩

/-- Guarded soundness of `fastStep1PartialCore` against `Arm64.StepReaches`. -/
theorem fastStep1PartialCore_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1PartialCore ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · have hrun_ps : ps.fs.status = .Running := (isRunningStatus_eq_true_iff _).mp hrun_b
    obtain ⟨hrun, hprog, hnext⟩ := fastStep1PartialCore_step_guarded_sound hag hrun_ps hstep
    exact Arm64.StepReaches.step hrun hprog fun s' hs' => Arm64.StepReaches.here (hnext s' hs')
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    unfold fastStep1PartialCore at hstep
    simp only [hrun_f, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact Arm64.StepReaches.here
      ⟨ρ, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩

private theorem running_of_fastStep1PartialCore_none {ps : Arm64PartialFastState}
    (h : fastStep1PartialCore ps = none) : ps.fs.status = .Running := by
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · exact (isRunningStatus_eq_true_iff _).mp hrun_b
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    unfold fastStep1PartialCore at h
    simp only [hrun_f, Bool.not_false, ↓reduceIte] at h
    cases h

private theorem running_of_fastStep1PartialNoVarTimeCore_none {ps : Arm64PartialFastState}
    (h : fastStep1PartialNoVarTimeCore ps = none) : ps.fs.status = .Running := by
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · exact (isRunningStatus_eq_true_iff _).mp hrun_b
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    unfold fastStep1PartialNoVarTimeCore at h
    simp only [hrun_f, Bool.not_false, ↓reduceIte] at h
    cases h

private theorem running_of_fastStep1PartialCtCore_none {ps : Arm64PartialFastState}
    (h : fastStep1PartialCtCore ps = none) : ps.fs.status = .Running := by
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · exact (isRunningStatus_eq_true_iff _).mp hrun_b
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    unfold fastStep1PartialCtCore at h
    simp only [hrun_f, Bool.not_false, ↓reduceIte] at h
    cases h

/-- Guarded soundness of `fastStep1Partial` against `Arm64.StepReaches Arm64.Program.pureMem`,
    covering both `fastStep1PartialCore` and `tryStepZeroSlackDiamond` while preserving `Agrees`,
    `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem fastStep1Partial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1Partial ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  unfold fastStep1Partial at hstep
  cases hcore : fastStep1PartialCore ps with
  | some ps1 =>
    rw [hcore] at hstep
    injection hstep with hps'; subst hps'
    exact fastStep1PartialCore_guarded_sound hag hcore
  | none =>
    rw [hcore] at hstep
    simp only [optOrElse, forceOptHot_eq] at hstep
    have hrun : s.status = .Running :=
      hag.status.trans (running_of_fastStep1PartialCore_none hcore)
    exact tryStepZeroSlackDiamond_guarded_sound hag hrun hstep

/-- Soundness of `fastStep1Partial` against `Arm64.StepReaches Arm64.Program.pureMem`, preserving
    `Agrees` (under an updated relocation map `ρ'`) and `s.mem.KeepsFrozen`. -/
theorem fastStep1Partial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1Partial ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastStep1Partial_guarded_sound hag hstep)

/-- Every successful `fastStep1PartialNoVarTimeCore` step is also a valid `fastStep1PartialCore`
    step. -/
theorem fastStep1PartialCore_of_noVarTimeCore {ps ps' : Arm64PartialFastState}
    (h : fastStep1PartialNoVarTimeCore ps = some ps') :
    fastStep1PartialCore ps = some ps' := by
  unfold fastStep1PartialNoVarTimeCore at h
  unfold fastStep1PartialCore
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hfd : fastFetchDecode ps with
    | none => rw [hfd] at h; cases h
    | some pair =>
      rcases pair with ⟨inst, ps1⟩
      rw [hfd] at h
      simp only [optBind, forceOptHot_eq] at h ⊢
      by_cases hsvc : instIsSvc0 inst = true
      · simp only [hsvc, ↓reduceIte] at h ⊢
        by_cases ht8 : (!(ps1.getGprTag .x8).isConc) = true
        · simp only [ht8, ↓reduceIte] at h; cases h
        · simp only [ht8, Bool.false_eq_true, ↓reduceIte] at h
          cases hsy : fastExecSyscallPartial ps1 with
          | none => rw [hsy] at h; cases h
          | some ps2 =>
            rw [hsy] at h
            dsimp only [optBind] at h
            by_cases hct : svcStepIsNoVarTime (ps1.fs.readReg64 .x8) ps2.fs.status = true
            · simp only [hct, ↓reduceIte, Option.some.injEq] at h
              subst h; rfl
            · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hnvt : instIsNoVarTime inst = true
        · simp only [hnvt, ↓reduceIte] at h
          exact h
        · simp only [hnvt, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    simp only [hrun_f, Bool.not_false, ↓reduceIte] at h ⊢
    exact h

/-- Guarded soundness of `fastStep1PartialNoVarTime` against `Arm64.StepReaches`. -/
theorem fastStep1PartialNoVarTime_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1PartialNoVarTime ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  unfold fastStep1PartialNoVarTime at hstep
  cases hcore : fastStep1PartialNoVarTimeCore ps with
  | some ps1 =>
    rw [hcore] at hstep
    injection hstep with hps'; subst hps'
    exact fastStep1PartialCore_guarded_sound hag (fastStep1PartialCore_of_noVarTimeCore hcore)
  | none =>
    rw [hcore] at hstep
    simp only [optOrElse, forceOptHot_eq] at hstep
    have hrun : s.status = .Running :=
      hag.status.trans (running_of_fastStep1PartialNoVarTimeCore_none hcore)
    exact tryStepZeroSlackDiamond_guarded_sound hag hrun hstep

/-- Soundness of `fastStep1PartialNoVarTime` against `Arm64.StepReaches`. -/
theorem fastStep1PartialNoVarTime_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1PartialNoVarTime ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastStep1PartialNoVarTime_guarded_sound hag hstep)

/-! ### `StepReachesTrace` Helpers & Soundness of `fastStep1PartialCt` -/

/-- Weaken the postcondition of `Arm64.StepReachesTrace`. -/
theorem stepReachesTrace_mono {prog : Arm64.Program} {Q₁ Q₂ : Arm64.State → List Arm64.Effect → Prop}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (himp : ∀ sf tr', Q₁ sf tr' → Q₂ sf tr')
    (hr : Arm64.StepReachesTrace prog Q₁ s tr) :
    Arm64.StepReachesTrace prog Q₂ s tr := by
  induction hr with
  | here h => exact .here (himp _ _ h)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Sequential composition (`bind`) for `Arm64.StepReachesTrace`. -/
theorem stepReachesTrace_bind {prog : Arm64.Program} {Q₁ Q₂ : Arm64.State → List Arm64.Effect → Prop}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (h1 : Arm64.StepReachesTrace prog Q₁ s tr)
    (h2 : ∀ sf tr', Q₁ sf tr' → Arm64.StepReachesTrace prog Q₂ sf tr') :
    Arm64.StepReachesTrace prog Q₂ s tr := by
  induction h1 with
  | here h => exact h2 _ _ h
  | step hrun hprog _ ih => exact .step hrun hprog ih

private theorem ctTrace?_append_isSome {tr1 tr2 : List Arm64.Effect}
    (h1 : (AsmCore.ctTrace? tr1).isSome = true)
    (h2 : (AsmCore.ctTrace? tr2).isSome = true) :
    (AsmCore.ctTrace? (tr1 ++ tr2)).isSome = true := by
  rw [← appendCtTrace?_eq]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  rw [ha, hb]
  rfl

private theorem standard_dispatch_exit_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_EXIT) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execExit s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_exit_group_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_EXIT_GROUP) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execExit s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, Arm64.SYS_EXIT_GROUP, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_set_tid_address_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_SET_TID_ADDRESS) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execSetTidAddress s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable, Arm64.Syscall.timeTable,
    Arm64.Syscall.randomTable, Arm64.Syscall.miscTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    Arm64.SYS_RT_SIGPROCMASK, Arm64.SYS_CLOCK_GETTIME, Arm64.SYS_GETRANDOM,
    Arm64.SYS_SET_TID_ADDRESS, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_getpid_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_GETPID) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execGetpid s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable, Arm64.Syscall.timeTable,
    Arm64.Syscall.randomTable, Arm64.Syscall.miscTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    Arm64.SYS_RT_SIGPROCMASK, Arm64.SYS_CLOCK_GETTIME, Arm64.SYS_GETRANDOM,
    Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_FUTEX, Arm64.SYS_SCHED_GETAFFINITY, Arm64.SYS_GETPID,
    h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_gettid_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_GETTID) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execGetpid s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable, Arm64.Syscall.timeTable,
    Arm64.Syscall.randomTable, Arm64.Syscall.miscTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    Arm64.SYS_RT_SIGPROCMASK, Arm64.SYS_CLOCK_GETTIME, Arm64.SYS_GETRANDOM,
    Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_FUTEX, Arm64.SYS_SCHED_GETAFFINITY, Arm64.SYS_GETPID,
    Arm64.SYS_GETTID, h, Arm64.SvcRel.ofFn]

private theorem wrapSvcState_eq_self_of_keepsFrozen {s sRaw : Arm64.State}
    (hkf : s.mem.KeepsFrozen sRaw.mem) (htp : sRaw.tpidrEl0 = s.tpidrEl0) :
    Arm64.wrapSvcState s sRaw = sRaw := by
  unfold Arm64.wrapSvcState
  rcases sRaw with ⟨regs, vregs, sp, pc, pstate, mem, tpidrEl0, fpsr, dit, exclFails, sve, status, os⟩
  dsimp only at hkf htp ⊢
  subst htp
  congr 1
  apply AsmCore.Mem.ext
  funext a
  change (if (s.mem.perm a).frozen then s.mem.cells a else mem.cells a) = mem.cells a
  by_cases hf : (s.mem.perm a).frozen = true
  · simp only [hf, ↓reduceIte]
    have ⟨hr, hp, hv⟩ := hkf a hf
    unfold AsmCore.Mem.read8 at hr
    unfold AsmCore.Mem.perm at hp
    unfold AsmCore.Mem.vmMeta at hv
    cases hc1 : s.mem.cells a with
    | none =>
      unfold AsmCore.Mem.perm at hf; rw [hc1] at hf; cases hf
    | some c1 =>
      rcases c1 with ⟨pv1, b1⟩
      cases pv1 with
      | none =>
        unfold AsmCore.Mem.perm at hf; rw [hc1] at hf; cases hf
      | some pv1' =>
        rcases pv1' with ⟨p1, v1⟩
        cases hc2 : mem.cells a with
        | none =>
          rw [hc1, hc2] at hp; cases hp
        | some c2 =>
          rcases c2 with ⟨pv2, b2⟩
          cases pv2 with
          | none => rw [hc1, hc2] at hp; cases hp
          | some pv2' =>
            rcases pv2' with ⟨p2, v2⟩
            rw [hc1, hc2] at hr hp hv
            simp only [Option.some.injEq] at hp hv
            dsimp only at hr
            subst hp hr hv
            rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

private theorem evalSvcRel_det_stepReachesTrace_guarded {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s sRaw : Arm64.State} {tr : List Arm64.Effect}
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hdisp : ∀ s', Arm64.Syscall.standard s s' ↔ s' = sRaw)
    (hag' : ps'.Agrees ρ sRaw)
    (hkf : s.mem.KeepsFrozen sRaw.mem)
    (htp : sRaw.tpidrEl0 = s.tpidrEl0)
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hfm : ps'.fs.mem = ps.fs.mem)
    (hmem : sRaw.mem = s.mem)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hct_svc : svcStepIsNoVarTime (s.readReg64 .x8) sRaw.status = true) :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr := by
  have hwrap : Arm64.wrapSvcState s sRaw = sRaw :=
    wrapSvcState_eq_self_of_keepsFrozen hkf htp
  refine Arm64.StepReachesTrace.step hrun
    ⟨{ sRaw with sve := s.sve }, Arm64.Step.exec_svc hrun hfetch
      ⟨sRaw, s.sve, (hdisp sRaw).mpr rfl, rfl, by rw [hwrap]⟩⟩
    fun s' hs' => ?_
  obtain ⟨sR, sve', hst, _, rfl⟩ : Arm64.evalSvcRel Arm64.Program.pureMem.svc s s' := by
    cases hs' with
    | exec _ hf hne => rw [hfetch] at hf; injection hf with hi; exact absurd hi.symm hne
    | exec_svc _ _ hsvc => exact hsvc
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  have hsR_eq : sR = sRaw := (hdisp sR).mp hst
  rw [hsR_eq, hwrap]
  have hct_step :
      (AsmCore.ctTrace? (Arm64.stepEffects Arm64.Program.pureMem s { sRaw with sve := sve' })).isSome = true :=
    ctTrace?_stepEffects_of_svcStepIsNoVarTime Arm64.Program.pureMem s { sRaw with sve := sve' } hfetch hct_svc
  exact Arm64.StepReachesTrace.here
    ⟨ρ, hag'.setSve sve', hkf, hgs,
      fun hgm => ⟨guardedStaticMapped_of_eq hgs hfm hgm, GuardedPreserved.of_eq hmem⟩,
      ctTrace?_append_isSome hct_tr hct_step⟩

/-- Guarded soundness of `fastStep1PartialCtCore` against `Arm64.StepReachesTrace`. -/
theorem fastStep1PartialCtCore_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCtCore ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr := by
  unfold fastStep1PartialCtCore at hstep
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hfd : fastFetchDecode ps with
    | none => rw [hfd] at hstep; cases hstep
    | some pair =>
      rcases pair with ⟨inst, ps1⟩
      rw [hfd] at hstep
      simp only [optBind, forceOptHot_eq] at hstep
      obtain ⟨hfetch, hag1⟩ := fastFetchDecode_sound hag hfd
      obtain ⟨hgs1, hfm1⟩ := fastFetchDecode_guarded hfd
      have hrun : s.status = .Running :=
        hag.status.trans ((isRunningStatus_eq_true_iff _).mp hrun_b)
      by_cases hsvc : instIsSvc0 inst = true
      · simp only [hsvc, ↓reduceIte] at hstep
        have hinst_svc : inst = .system false 0#16 := (instIsSvc0_eq_true_iff inst).mp hsvc
        subst hinst_svc
        by_cases ht8 : (!(ps1.getGprTag .x8).isConc) = true
        · simp only [ht8, ↓reduceIte] at hstep; cases hstep
        · simp only [ht8, Bool.false_eq_true, ↓reduceIte] at hstep
          have ht8_eq : ps1.getGprTag .x8 = .conc := by
            cases h : ps1.getGprTag .x8 with
            | conc => rfl
            | _ => simp [h, RegTag.isConc] at ht8
          have hx8 : s.readReg64 .x8 = ps1.fs.readReg64 .x8 := by
            have h8 := hag1.readReg64_agrees .x8; rwa [ht8_eq] at h8
          by_cases hdir : isDirectCtSvc (ps1.fs.readReg64 .x8) = true
          · simp only [hdir, ↓reduceIte] at hstep
            cases hsy : fastExecSyscallPartial ps1 with
            | none => rw [hsy] at hstep; cases hstep
            | some ps2 =>
              rw [hsy] at hstep
              dsimp only [optBind] at hstep
              by_cases hct : svcStepIsNoVarTime (ps1.fs.readReg64 .x8) ps2.fs.status = true
              · simp only [hct, ↓reduceIte, Option.some.injEq] at hstep
                subst hstep
                unfold isDirectCtSvc at hdir
                simp only [Bool.or_eq_true, beq_iff_eq] at hdir
                have hrun1 : isRunningStatus ps1.fs.status = true := by
                  rw [isRunningStatus_eq_true_iff]; exact hag1.status.symm.trans hrun
                have hpre_f : (!isRunningStatus ps1.fs.status || !(ps1.getGprTag .x8).isConc) = false := by
                  simp [hrun1, ht8_eq, RegTag.isConc]
                rcases hdir with (((hex | hexg) | htid_addr) | hpid) | htid
                · -- SYS_EXIT
                  unfold fastExecSyscallPartial at hsy
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, hex] at hsy
                  simp only [Arm64.SYS_EXIT, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_WRITEV,
                    Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK, Arm64.SYS_MPROTECT,
                    Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE, Arm64.SYS_LSEEK,
                    Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL, Arm64.SYS_SET_TID_ADDRESS,
                    Arm64.SYS_GETPID, Arm64.SYS_GETTID, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hsy
                  change (if (ps1.getGprTag .x0).isConc then
                    some (ps1.setStatus (.Exited (ps1.fs.readReg64 .x0 &&& 0xff#64))) else none) = some ps2 at hsy
                  by_cases ht0 : (ps1.getGprTag .x0).isConc = true
                  · simp only [ht0, ↓reduceIte, Option.some.injEq] at hsy
                    subst hsy
                    have ht0_eq : ps1.getGprTag .x0 = .conc := by
                      cases h : ps1.getGprTag .x0 with
                      | conc => rfl
                      | _ => simp [h, RegTag.isConc] at ht0
                    have hx0 : s.readReg64 .x0 = ps1.fs.readReg64 .x0 := by
                      have h0 := hag1.readReg64_agrees .x0; rwa [ht0_eq] at h0
                    have hexec : Arm64.execExit s = s.setStatus (.Exited (ps1.fs.readReg64 .x0 &&& 0xff#64)) := by
                      unfold Arm64.execExit AsmCore.execExit Arm64.arm64Args; dsimp only; rw [hx0]; rfl
                    exact evalSvcRel_det_stepReachesTrace_guarded hrun hfetch
                      (fun _ => standard_dispatch_exit_local (hx8.trans hex))
                      (by rw [hexec]; exact Arm64PartialFastState.setStatus_agrees hag1 _)
                      (by rw [hexec]; exact keepsFrozen_refl s.mem)
                      (by rw [hexec]; rfl)
                      hgs1 (by simp [Arm64PartialFastState.setStatus, Arm64FastState.withStatus,
                        forceExecStatus_eq, hfm1])
                      (by rw [hexec]; rfl)
                      hct_tr (by rw [hx8, hexec]; exact hct)
                  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hsy; cases hsy
                · -- SYS_EXIT_GROUP
                  unfold fastExecSyscallPartial at hsy
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, hexg] at hsy
                  simp only [Arm64.SYS_EXIT_GROUP, Arm64.SYS_EXIT, Arm64.SYS_READ, Arm64.SYS_WRITE,
                    Arm64.SYS_WRITEV, Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK,
                    Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
                    Arm64.SYS_LSEEK, Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL,
                    Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_GETPID, Arm64.SYS_GETTID,
                    beq_self_eq_true, Bool.or_true, ↓reduceIte] at hsy
                  change (if (ps1.getGprTag .x0).isConc then
                    some (ps1.setStatus (.Exited (ps1.fs.readReg64 .x0 &&& 0xff#64))) else none) = some ps2 at hsy
                  by_cases ht0 : (ps1.getGprTag .x0).isConc = true
                  · simp only [ht0, ↓reduceIte, Option.some.injEq] at hsy
                    subst hsy
                    have ht0_eq : ps1.getGprTag .x0 = .conc := by
                      cases h : ps1.getGprTag .x0 with
                      | conc => rfl
                      | _ => simp [h, RegTag.isConc] at ht0
                    have hx0 : s.readReg64 .x0 = ps1.fs.readReg64 .x0 := by
                      have h0 := hag1.readReg64_agrees .x0; rwa [ht0_eq] at h0
                    have hexec : Arm64.execExit s = s.setStatus (.Exited (ps1.fs.readReg64 .x0 &&& 0xff#64)) := by
                      unfold Arm64.execExit AsmCore.execExit Arm64.arm64Args; dsimp only; rw [hx0]; rfl
                    exact evalSvcRel_det_stepReachesTrace_guarded hrun hfetch
                      (fun _ => standard_dispatch_exit_group_local (hx8.trans hexg))
                      (by rw [hexec]; exact Arm64PartialFastState.setStatus_agrees hag1 _)
                      (by rw [hexec]; exact keepsFrozen_refl s.mem)
                      (by rw [hexec]; rfl)
                      hgs1 (by simp [Arm64PartialFastState.setStatus, Arm64FastState.withStatus,
                        forceExecStatus_eq, hfm1])
                      (by rw [hexec]; rfl)
                      hct_tr (by rw [hx8, hexec]; exact hct)
                  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hsy; cases hsy
                · -- SYS_SET_TID_ADDRESS
                  unfold fastExecSyscallPartial at hsy
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, htid_addr] at hsy
                  have hsy' : some (retSyscallConc ps1 AsmCore.SIM_TID) = some ps2 := by
                    simpa [Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_READ, Arm64.SYS_WRITE,
                      Arm64.SYS_WRITEV, Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK,
                      Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
                      Arm64.SYS_LSEEK, Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL] using hsy
                  injection hsy' with hps2; subst hps2
                  have hexec : Arm64.execSetTidAddress s = (s.writeReg64 .x0 AsmCore.SIM_TID).advancePC := rfl
                  have hag2 : (retSyscallConc ps1 AsmCore.SIM_TID).Agrees ρ
                      (Arm64.execSetTidAddress s) := by
                    rw [hexec]
                    exact Arm64PartialFastState.advancePc_agrees
                      (Arm64PartialFastState.setReg64Conc_agrees hag1 .x0 AsmCore.SIM_TID)
                  exact evalSvcRel_det_stepReachesTrace_guarded hrun hfetch
                    (fun _ => standard_dispatch_set_tid_address_local (hx8.trans htid_addr))
                    hag2 (by rw [hexec]; exact keepsFrozen_refl s.mem) (by rw [hexec]; rfl)
                    hgs1 (by simp [retSyscallConc, Arm64PartialFastState.advancePc,
                      Arm64PartialFastState.setReg64Conc, hfm1])
                    (by rw [hexec]; rfl)
                    hct_tr (by rw [hx8, htid_addr, hexec]; simp [Arm64.CpuState.advancePC,
                      Arm64.CpuState.writeReg64, hrun, Arm64.SYS_SET_TID_ADDRESS]; rfl)
                · -- SYS_GETPID
                  unfold fastExecSyscallPartial at hsy
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, hpid] at hsy
                  have hsy' : some (retSyscallConc ps1 AsmCore.SIM_TID) = some ps2 := by
                    simpa [Arm64.SYS_GETPID, Arm64.SYS_READ, Arm64.SYS_WRITE,
                      Arm64.SYS_WRITEV, Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK,
                      Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
                      Arm64.SYS_LSEEK, Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL,
                      Arm64.SYS_SET_TID_ADDRESS] using hsy
                  injection hsy' with hps2; subst hps2
                  have hexec : Arm64.execGetpid s = (s.writeReg64 .x0 AsmCore.SIM_TID).advancePC := rfl
                  have hag2 : (retSyscallConc ps1 AsmCore.SIM_TID).Agrees ρ
                      (Arm64.execGetpid s) := by
                    rw [hexec]
                    exact Arm64PartialFastState.advancePc_agrees
                      (Arm64PartialFastState.setReg64Conc_agrees hag1 .x0 AsmCore.SIM_TID)
                  exact evalSvcRel_det_stepReachesTrace_guarded hrun hfetch
                    (fun _ => standard_dispatch_getpid_local (hx8.trans hpid))
                    hag2 (by rw [hexec]; exact keepsFrozen_refl s.mem) (by rw [hexec]; rfl)
                    hgs1 (by simp [retSyscallConc, Arm64PartialFastState.advancePc,
                      Arm64PartialFastState.setReg64Conc, hfm1])
                    (by rw [hexec]; rfl)
                    hct_tr (by rw [hx8, hpid, hexec]; simp [Arm64.CpuState.advancePC,
                      Arm64.CpuState.writeReg64, hrun, Arm64.SYS_GETPID]; rfl)
                · -- SYS_GETTID
                  unfold fastExecSyscallPartial at hsy
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, htid] at hsy
                  have hsy' : some (retSyscallConc ps1 AsmCore.SIM_TID) = some ps2 := by
                    simpa [Arm64.SYS_GETTID, Arm64.SYS_GETPID, Arm64.SYS_READ, Arm64.SYS_WRITE,
                      Arm64.SYS_WRITEV, Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK,
                      Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
                      Arm64.SYS_LSEEK, Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL,
                      Arm64.SYS_SET_TID_ADDRESS] using hsy
                  injection hsy' with hps2; subst hps2
                  have hexec : Arm64.execGetpid s = (s.writeReg64 .x0 AsmCore.SIM_TID).advancePC := rfl
                  have hag2 : (retSyscallConc ps1 AsmCore.SIM_TID).Agrees ρ
                      (Arm64.execGetpid s) := by
                    rw [hexec]
                    exact Arm64PartialFastState.advancePc_agrees
                      (Arm64PartialFastState.setReg64Conc_agrees hag1 .x0 AsmCore.SIM_TID)
                  exact evalSvcRel_det_stepReachesTrace_guarded hrun hfetch
                    (fun _ => standard_dispatch_gettid_local (hx8.trans htid))
                    hag2 (by rw [hexec]; exact keepsFrozen_refl s.mem) (by rw [hexec]; rfl)
                    hgs1 (by simp [retSyscallConc, Arm64PartialFastState.advancePc,
                      Arm64PartialFastState.setReg64Conc, hfm1])
                    (by rw [hexec]; rfl)
                    hct_tr (by rw [hx8, htid, hexec]; simp [Arm64.CpuState.advancePC,
                      Arm64.CpuState.writeReg64, hrun, Arm64.SYS_GETTID]; rfl)
              · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hnvt : instIsNoVarTime inst = true
        · simp only [hnvt, ↓reduceIte] at hstep
          obtain ⟨hag', hkf, hne, hgs', hg'⟩ := evalNonSvcPartial_guarded_sound hag1 hstep
          refine Arm64.StepReachesTrace.step hrun
            ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetch hne⟩
            fun s' hs' => ?_
          rw [step_det_of_non_svc hfetch hne hs']
          have hct_step := ctTrace?_stepEffects_of_exec hfetch hnvt
          exact Arm64.StepReachesTrace.here
            ⟨ρ, hag', hkf, hgs'.trans hgs1,
              fun hgm =>
                let ⟨hgm', hgp'⟩ := hg' (guardedStaticMapped_of_eq hgs1 hfm1 hgm)
                ⟨hgm', by rw [← hgs1]; exact hgp'⟩,
              ctTrace?_append_isSome hct_tr hct_step⟩
        · simp only [hnvt, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    simp only [hrun_f, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact Arm64.StepReachesTrace.here
      ⟨ρ, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct_tr⟩

/-- Guarded soundness of `fastStep1PartialCt` against `Arm64.StepReachesTrace`, covering both
    `fastStep1PartialCtCore` and `tryStepZeroSlackDiamond`. -/
theorem fastStep1PartialCt_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCt ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr := by
  unfold fastStep1PartialCt at hstep
  cases hcore : fastStep1PartialCtCore ps with
  | some ps1 =>
    rw [hcore] at hstep
    injection hstep with hps'; subst hps'
    exact fastStep1PartialCtCore_guarded_sound hag hct_tr hcore
  | none =>
    rw [hcore] at hstep
    simp only [optOrElse, forceOptHot_eq] at hstep
    have hrun : s.status = .Running :=
      hag.status.trans (running_of_fastStep1PartialCtCore_none hcore)
    exact tryStepZeroSlackDiamond_guarded_sound_ct hag hrun hct_tr hstep

/-- Soundness of `fastStep1PartialCt` against `Arm64.StepReachesTrace Arm64.Program.pureMem`,
    preserving `Agrees`, `KeepsFrozen`, and `(AsmCore.ctTrace? tr').isSome = true` with zero
    effect-list allocation. -/
theorem fastStep1PartialCt_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCt ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, hct⟩ => ⟨ρ', hag', hkf, hct⟩)
    (fastStep1PartialCt_guarded_sound hag hct_tr hstep)

/-! ## 3. Balanced Binary-Tree Multi-Step & Breakpoint Runners -/

/-- Check whether `pc` equals the optional breakpoint target `stopPc?`. -/
@[expose, inline] def isStopPc (pc : BitVec 64) : Option (BitVec 64) → Bool
  | none => false
  | some target => pc == target

/-- Immediate stop condition for multi-step runners: stopped status or hit optional `stopPc?`. -/
@[expose, inline] def shouldStopPartial (stopPc? : Option (BitVec 64))
    (ps : Arm64PartialFastState) : Bool :=
  !isRunningStatus ps.fs.status || isStopPc ps.fs.pc stopPc?

/-- Balanced binary-tree multi-step runner executing up to `2 ^ k` steps with recursion depth `k`,
    short-circuiting immediately when `ps.fs.status ≠ .Running` or `stopPc? == some ps.fs.pc`. -/
@[expose] def fastRunPowPartial (stopPc? : Option (BitVec 64)) :
    Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else fastStep1Partial ps
  | k + 1, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (fastRunPowPartial stopPc? k ps)
        none
        fun ps1 =>
          if shouldStopPartial stopPc? ps1 then some ps1
          else fastRunPowPartial stopPc? k ps1

/-- Structurally recursive binary decomposition helper executing up to `rem` steps using balanced
    power-of-two blocks (`fastRunPowPartial`), stopping immediately when `rem == 0` or
    `shouldStopPartial`. -/
@[expose] def fastRunStepsPowAux (stopPc? : Option (BitVec 64)) :
    Nat → Nat → Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, _, _, ps => some ps
  | bits + 1, pow, rem, ps =>
    if rem == 0 || shouldStopPartial stopPc? ps then some ps
    else
      let psOpt :=
        if (rem &&& 1) == 1 then fastRunPowPartial stopPc? pow ps
        else some ps
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState) psOpt
        none
        fun ps1 => fastRunStepsPowAux stopPc? bits (pow + 1) (rem >>> 1) ps1

/-- Execute up to `n` steps (for `n < 2 ^ 64`) via binary decomposition into balanced binary-tree
    blocks (`fastRunPowPartial`), ideal for chunking long runs across parallel modules. -/
@[expose] def fastRunStepsPartial (n : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  fastRunStepsPowAux none 64 0 n ps

/-- Execute up to `n` steps (for `n < 2 ^ 64`), stopping early on non-`.Running` or `targetPc`. -/
@[expose] def fastRunStepsUntilPcPartial (targetPc : BitVec 64) (n : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunStepsPowAux (some targetPc) 64 0 n ps

/-- Run up to `2 ^ maxLog2` steps stopping at `targetPc`, and require that the resulting state is
    still `.Running` with `pc == targetPc`. -/
@[expose] def fastRunUntilPcPartial (targetPc : BitVec 64) (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartial (some targetPc) maxLog2 ps)
    none
    fun ps' =>
      if isRunningStatus ps'.fs.status && ps'.fs.pc == targetPc then some ps' else none

/-- Run up to `2 ^ maxLog2` steps until the process stops running, and require
    `ps'.fs.status ≠ .Running`. -/
@[expose] def fastRunUntilExitPartial (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartial none maxLog2 ps)
    none
    fun ps' =>
      if !isRunningStatus ps'.fs.status then some ps' else none

/-- Guarded soundness of `fastRunPowPartial`: chains up to `2 ^ k` steps via `stepReaches_bind`,
    preserving `Agrees`, `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved`. -/
theorem fastRunPowPartial_guarded_sound {stopPc? : Option (BitVec 64)} :
    ∀ {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State},
      ps.Agrees ρ s →
      fastRunPowPartial stopPc? k ps = some ps' →
      Arm64.StepReaches Arm64.Program.pureMem
        (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s
  | 0, _, ps, ps', s, hag, hrun => by
    unfold fastRunPowPartial at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.StepReaches.here
        ⟨_, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      exact fastStep1Partial_guarded_sound hag hrun
  | k + 1, _, ps, ps', s, hag, hrun => by
    unfold fastRunPowPartial at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.StepReaches.here
        ⟨_, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases h1 : fastRunPowPartial stopPc? k ps with
      | none => rw [h1] at hrun; cases hrun
      | some ps1 =>
        rw [h1] at hrun
        dsimp only at hrun
        have hr1 := fastRunPowPartial_guarded_sound (stopPc? := stopPc?) hag h1
        by_cases hstop1 : shouldStopPartial stopPc? ps1 = true
        · simp only [hstop1, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          exact hr1
        · simp only [hstop1, Bool.false_eq_true, ↓reduceIte] at hrun
          exact stepReaches_bind hr1 fun s1 ⟨ρ1, hag1, hkf1, hgs1, hg1⟩ =>
            stepReaches_mono
              (fun s2 ⟨ρ2, hag2, hkf2, hgs2, hg2⟩ =>
                let ⟨hgs', hg'⟩ := guarded_post_trans hgs1 hg1 hgs2 hg2
                ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2, hgs', hg'⟩)
              (fastRunPowPartial_guarded_sound (stopPc? := stopPc?) hag1 hrun)

/-- Soundness of `fastRunPowPartial`: chains up to `2 ^ k` steps via `stepReaches_bind`, preserving
    `Agrees` and `KeepsFrozen`. -/
theorem fastRunPowPartial_sound {stopPc? : Option (BitVec 64)}
    {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunPowPartial stopPc? k ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastRunPowPartial_guarded_sound hag hrun)

private theorem fastRunStepsPowAux_guarded_sound {stopPc? : Option (BitVec 64)} :
    ∀ {bits pow rem : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State},
      ps.Agrees ρ s →
      fastRunStepsPowAux stopPc? bits pow rem ps = some ps' →
      Arm64.StepReaches Arm64.Program.pureMem
        (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s
  | 0, _, _, _, _, _, s, hag, hrun => by
    unfold fastRunStepsPowAux at hrun
    injection hrun with hps'; subst hps'
    exact Arm64.StepReaches.here
      ⟨_, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
  | bits + 1, pow, rem, ρ, ps, ps', s, hag, hrun => by
    unfold fastRunStepsPowAux at hrun
    by_cases hstop : (rem == 0 || shouldStopPartial stopPc? ps) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.StepReaches.here
        ⟨ρ, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hbit : ((rem &&& 1) == 1) = true
      · simp only [hbit, ↓reduceIte] at hrun
        cases h1 : fastRunPowPartial stopPc? pow ps with
        | none => rw [h1] at hrun; cases hrun
        | some ps1 =>
          rw [h1] at hrun
          dsimp only at hrun
          have hr1 := fastRunPowPartial_guarded_sound (stopPc? := stopPc?) hag h1
          exact stepReaches_bind hr1 fun s1 ⟨ρ1, hag1, hkf1, hgs1, hg1⟩ =>
            stepReaches_mono
              (fun s2 ⟨ρ2, hag2, hkf2, hgs2, hg2⟩ =>
                let ⟨hgs', hg'⟩ := guarded_post_trans hgs1 hg1 hgs2 hg2
                ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2, hgs', hg'⟩)
              (fastRunStepsPowAux_guarded_sound (stopPc? := stopPc?) hag1 hrun)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hrun
        exact fastRunStepsPowAux_guarded_sound (stopPc? := stopPc?) hag hrun

/-- Guarded soundness of `fastRunStepsPartial`. -/
theorem fastRunStepsPartial_guarded_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsPartial n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  fastRunStepsPowAux_guarded_sound (stopPc? := none) hag hrun

/-- Soundness of `fastRunStepsPartial`. -/
theorem fastRunStepsPartial_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsPartial n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastRunStepsPartial_guarded_sound hag hrun)

/-- Guarded soundness of `fastRunStepsUntilPcPartial`. -/
theorem fastRunStepsUntilPcPartial_guarded_sound {targetPc : BitVec 64} {n : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsUntilPcPartial targetPc n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  fastRunStepsPowAux_guarded_sound (stopPc? := some targetPc) hag hrun

/-- Soundness of `fastRunStepsUntilPcPartial`. -/
theorem fastRunStepsUntilPcPartial_sound {targetPc : BitVec 64} {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsUntilPcPartial targetPc n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastRunStepsUntilPcPartial_guarded_sound hag hrun)

/-- Guarded soundness of `fastRunUntilPcPartial`: reaches a `.Running` state at `targetPc`
    agreeing with `ps'`, preserving frozen memory, `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved`. -/
theorem fastRunUntilPcPartial_guarded_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilPcPartial targetPc maxLog2 ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  unfold fastRunUntilPcPartial at hrun
  cases hp : fastRunPowPartial (some targetPc) maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (isRunningStatus ps1.fs.status && ps1.fs.pc == targetPc) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hrun_st, hpc_eq⟩ := hok
      have hst_eq : ps1.fs.status = .Running := (isRunningStatus_eq_true_iff _).mp hrun_st
      refine stepReaches_mono ?_ (fastRunPowPartial_guarded_sound hag hp)
      intro s' ⟨ρ', hag', hkf, hgs', hg'⟩
      exact ⟨ρ', hag', hag'.status.trans hst_eq, hag'.pc.trans hpc_eq, hkf, hgs', hg'⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Soundness of `fastRunUntilPcPartial`: reaches a `.Running` state at `targetPc` agreeing with
    `ps'` and preserving frozen memory. -/
theorem fastRunUntilPcPartial_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilPcPartial targetPc maxLog2 ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hrun', hpc', hkf, _, _⟩ => ⟨ρ', hag', hrun', hpc', hkf⟩)
    (fastRunUntilPcPartial_guarded_sound hag hrun)

/-- Guarded soundness of `fastRunUntilExitPartial`: reaches a non-`.Running` state agreeing with
    `ps'`, preserving frozen memory, `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved`. -/
theorem fastRunUntilExitPartial_guarded_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilExitPartial maxLog2 ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  unfold fastRunUntilExitPartial at hrun
  cases hp : fastRunPowPartial none maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (!isRunningStatus ps1.fs.status) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      have hne : ps1.fs.status ≠ .Running := by
        intro heq
        rw [heq] at hok
        cases hok
      refine stepReaches_mono ?_ (fastRunPowPartial_guarded_sound hag hp)
      intro s' ⟨ρ', hag', hkf, hgs', hg'⟩
      exact ⟨ρ', hag', by rwa [hag'.status], hkf, hgs', hg'⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Soundness of `fastRunUntilExitPartial`: reaches a non-`.Running` state agreeing with `ps'` and
    preserving frozen memory. -/
theorem fastRunUntilExitPartial_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilExitPartial maxLog2 ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hne', hkf, _, _⟩ => ⟨ρ', hag', hne', hkf⟩)
    (fastRunUntilExitPartial_guarded_sound hag hrun)

/-! ### Constant-Time (`StepReachesTrace`) Balanced Multi-Step & Breakpoint Runners -/

/-- Balanced binary-tree `.varTime`-free runner executing up to `2 ^ k` steps via
    `fastStep1PartialCt`. -/
@[expose] def fastRunPowPartialCt (stopPc? : Option (BitVec 64)) :
    Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else fastStep1PartialCt ps
  | k + 1, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (fastRunPowPartialCt stopPc? k ps)
        none
        fun ps1 =>
          if shouldStopPartial stopPc? ps1 then some ps1
          else fastRunPowPartialCt stopPc? k ps1

/-- Structurally recursive binary-decomposition `.varTime`-free step runner helper. -/
@[expose] def fastRunStepsPowCtAux (stopPc? : Option (BitVec 64)) :
    Nat → Nat → Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, _, _, ps => some ps
  | bits + 1, pow, rem, ps =>
    if rem == 0 || shouldStopPartial stopPc? ps then some ps
    else
      let psOpt :=
        if (rem &&& 1) == 1 then fastRunPowPartialCt stopPc? pow ps
        else some ps
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState) psOpt
        none
        fun ps1 => fastRunStepsPowCtAux stopPc? bits (pow + 1) (rem >>> 1) ps1

/-- Execute up to `n` `.varTime`-free steps via binary decomposition. -/
@[expose] def fastRunStepsPartialCt (n : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  fastRunStepsPowCtAux none 64 0 n ps

/-- Run up to `2 ^ maxLog2` `.varTime`-free steps stopping at `targetPc`. -/
@[expose] def fastRunUntilPcPartialCt (targetPc : BitVec 64) (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartialCt (some targetPc) maxLog2 ps)
    none
    fun ps' =>
      if isRunningStatus ps'.fs.status && ps'.fs.pc == targetPc then some ps' else none

/-- Run up to `2 ^ maxLog2` `.varTime`-free steps until non-`.Running`. -/
@[expose] def fastRunUntilExitPartialCt (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartialCt none maxLog2 ps)
    none
    fun ps' =>
      if !isRunningStatus ps'.fs.status then some ps' else none

theorem fastRunPowPartialCt_guarded_sound {stopPc? : Option (BitVec 64)} :
    ∀ {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
      {s : Arm64.State} {tr : List Arm64.Effect},
      ps.Agrees ρ s →
      (AsmCore.ctTrace? tr).isSome = true →
      fastRunPowPartialCt stopPc? k ps = some ps' →
      Arm64.StepReachesTrace Arm64.Program.pureMem
        (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) s tr
  | 0, _, ps, ps', s, tr, hag, hct, hrun => by
    unfold fastRunPowPartialCt at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.StepReachesTrace.here
        ⟨_, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      exact fastStep1PartialCt_guarded_sound hag hct hrun
  | k + 1, _, ps, ps', s, tr, hag, hct, hrun => by
    unfold fastRunPowPartialCt at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.StepReachesTrace.here
        ⟨_, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases h1 : fastRunPowPartialCt stopPc? k ps with
      | none => rw [h1] at hrun; cases hrun
      | some ps1 =>
        rw [h1] at hrun
        dsimp only at hrun
        have hr1 := fastRunPowPartialCt_guarded_sound (stopPc? := stopPc?) hag hct h1
        by_cases hstop1 : shouldStopPartial stopPc? ps1 = true
        · simp only [hstop1, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          exact hr1
        · simp only [hstop1, Bool.false_eq_true, ↓reduceIte] at hrun
          exact stepReachesTrace_bind hr1 fun s1 tr1 ⟨ρ1, hag1, hkf1, hgs1, hg1, hct1⟩ =>
            stepReachesTrace_mono
              (fun s2 tr2 ⟨ρ2, hag2, hkf2, hgs2, hg2, hct2⟩ =>
                let ⟨hgs', hg'⟩ := guarded_post_trans hgs1 hg1 hgs2 hg2
                ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2, hgs', hg', hct2⟩)
              (fastRunPowPartialCt_guarded_sound (stopPc? := stopPc?) hag1 hct1 hrun)

theorem fastRunPowPartialCt_sound {stopPc? : Option (BitVec 64)}
    {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunPowPartialCt stopPc? k ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, hct'⟩ => ⟨ρ', hag', hkf, hct'⟩)
    (fastRunPowPartialCt_guarded_sound hag hct hrun)

private theorem fastRunStepsPowCtAux_guarded_sound {stopPc? : Option (BitVec 64)} :
    ∀ {bits pow rem : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
      {s : Arm64.State} {tr : List Arm64.Effect},
      ps.Agrees ρ s →
      (AsmCore.ctTrace? tr).isSome = true →
      fastRunStepsPowCtAux stopPc? bits pow rem ps = some ps' →
      Arm64.StepReachesTrace Arm64.Program.pureMem
        (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) s tr
  | 0, _, _, _, _, _, s, tr, hag, hct, hrun => by
    unfold fastRunStepsPowCtAux at hrun
    injection hrun with hps'; subst hps'
    exact Arm64.StepReachesTrace.here
      ⟨_, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
  | bits + 1, pow, rem, ρ, ps, ps', s, tr, hag, hct, hrun => by
    unfold fastRunStepsPowCtAux at hrun
    by_cases hstop : (rem == 0 || shouldStopPartial stopPc? ps) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.StepReachesTrace.here
        ⟨ρ, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hbit : ((rem &&& 1) == 1) = true
      · simp only [hbit, ↓reduceIte] at hrun
        cases h1 : fastRunPowPartialCt stopPc? pow ps with
        | none => rw [h1] at hrun; cases hrun
        | some ps1 =>
          rw [h1] at hrun
          dsimp only at hrun
          have hr1 := fastRunPowPartialCt_guarded_sound (stopPc? := stopPc?) hag hct h1
          exact stepReachesTrace_bind hr1 fun s1 tr1 ⟨ρ1, hag1, hkf1, hgs1, hg1, hct1⟩ =>
            stepReachesTrace_mono
              (fun s2 tr2 ⟨ρ2, hag2, hkf2, hgs2, hg2, hct2⟩ =>
                let ⟨hgs', hg'⟩ := guarded_post_trans hgs1 hg1 hgs2 hg2
                ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2, hgs', hg', hct2⟩)
              (fastRunStepsPowCtAux_guarded_sound (stopPc? := stopPc?) hag1 hct1 hrun)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hrun
        exact fastRunStepsPowCtAux_guarded_sound (stopPc? := stopPc?) hag hct hrun

theorem fastRunStepsPartialCt_guarded_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunStepsPartialCt n ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  fastRunStepsPowCtAux_guarded_sound (stopPc? := none) hag hct hrun

theorem fastRunStepsPartialCt_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunStepsPartialCt n ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, hct'⟩ => ⟨ρ', hag', hkf, hct'⟩)
    (fastRunStepsPartialCt_guarded_sound hag hct hrun)

theorem fastRunUntilPcPartialCt_guarded_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilPcPartialCt targetPc maxLog2 ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr := by
  unfold fastRunUntilPcPartialCt at hrun
  cases hp : fastRunPowPartialCt (some targetPc) maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (isRunningStatus ps1.fs.status && ps1.fs.pc == targetPc) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hrun_st, hpc_eq⟩ := hok
      have hst_eq : ps1.fs.status = .Running := (isRunningStatus_eq_true_iff _).mp hrun_st
      refine stepReachesTrace_mono ?_ (fastRunPowPartialCt_guarded_sound hag hct hp)
      intro s' tr' ⟨ρ', hag', hkf, hgs', hg', hct'⟩
      exact ⟨ρ', hag', hag'.status.trans hst_eq, hag'.pc.trans hpc_eq, hkf, hgs', hg', hct'⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

theorem fastRunUntilPcPartialCt_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilPcPartialCt targetPc maxLog2 ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem ∧ (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hrun', hpc', hkf, _, _, hct'⟩ => ⟨ρ', hag', hrun', hpc', hkf, hct'⟩)
    (fastRunUntilPcPartialCt_guarded_sound hag hct hrun)

theorem fastRunUntilExitPartialCt_guarded_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr := by
  unfold fastRunUntilExitPartialCt at hrun
  cases hp : fastRunPowPartialCt none maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (!isRunningStatus ps1.fs.status) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      have hne : ps1.fs.status ≠ .Running := by
        intro heq; rw [heq] at hok; cases hok
      refine stepReachesTrace_mono ?_ (fastRunPowPartialCt_guarded_sound hag hct hp)
      intro s' tr' ⟨ρ', hag', hkf, hgs', hg', hct'⟩
      exact ⟨ρ', hag', by rwa [hag'.status], hkf, hgs', hg', hct'⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

theorem fastRunUntilExitPartialCt_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem ∧ (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hne', hkf, _, _, hct'⟩ => ⟨ρ', hag', hne', hkf, hct'⟩)
    (fastRunUntilExitPartialCt_guarded_sound hag hct hrun)

/-! ## 4. ELF Initialization from `FastElfDesc` (`initElfPartialState`) -/

/-- Validate `inputs.dirs` and `inputs.files` path/size invariants matching
    `Arm64.Process.ElfImage.loadState`. -/
@[expose] def checkLoadInputsPaths (inputs : AsmCore.Process.ProcessInputs) : Bool :=
  !(inputs.dirs.any fun d => AsmCore.hasLeadingSlash d || AsmCore.hasDotDot d) &&
  !(inputs.files.any fun pbs =>
    AsmCore.hasLeadingSlash pbs.1 || AsmCore.hasDotDot pbs.1 ||
      !decide (pbs.2.length ≤ AsmCore.MAX_LFS_FILESIZE)) &&
  (inputs.init.rlimits.rlimAs.isNone &&
   inputs.init.rlimits.rlimData.isNone &&
   inputs.init.rlimits.rlimFsize.isNone)

/-- Initialize an `Arm64PartialFastState` from a validated `FastElfDesc`, pre-built lazy
    `FastRegion`s, `ProcessInputs`, and static gap boundary `staticLoEnd`. Checks all alignment,
    input-path, stack-frame, and `[staticLoEnd, stackBase)` gap invariants required for `Agrees`
    and `ElfImage.loadState`. -/
@[expose] def initElfPartialStateFromRegs (desc : FastElfCore.FastElfDesc)
    (baseSegs : List FastRegion) (inputs : AsmCore.Process.ProcessInputs)
    (staticLoEnd : Nat) : Option Arm64PartialFastState :=
  let top := inputs.init.stackTop.toNat
  let stackSize := inputs.init.stackSize
  if !checkLoadInputsPaths inputs ||
     !decide (top ≤ Arm64.USER_VA_LIMIT) ||
     !decide (stackSize ≤ top) then
    none
  else
    let stackBaseNat := top - stackSize
    if !decide (AsmCore.MMAP_MIN_ADDR ≤ staticLoEnd) ||
       !decide (desc.brkStart.toNat ≤ staticLoEnd) ||
       !decide (staticLoEnd ≤ stackBaseNat) ||
       !(desc.segments.all fun d => decide (d.start.toNat + d.regionSize ≤ staticLoEnd)) then
      none
    else
      Except.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (AsmCore.Process.buildInitialStackFor Arm64.Process.arm64ElfCfg desc.shellImg inputs)
        (fun _ => none)
        fun pair =>
          let sp := pair.1
          let stackRegion := pair.2
          if !decide (stackBaseNat ≤ stackRegion.start.toNat) ||
             !decide (stackRegion.start.toNat + stackRegion.bytes.length ≤ top) then
            none
          else
            let stackBase := BitVec.ofNat 64 stackBaseNat
            let fmem := initElfStackFastMem baseSegs stackRegion stackBase stackSize
            let ffs := FastFs.init inputs
            let fs : Arm64FastState :=
              { regs         := R32.const 0#64
                vregs        := R32.const 0#128
                sp           := sp
                pc           := desc.entry
                pstate       := Arm64.PState.zero
                fpsr         := 0#32
                tpidrEl0     := 0#64
                dit          := false
                exclFails    := inputs.init.exclFails
                status       := .Running
                mem          := fmem
                fs           := ffs
                decCache     := DecCache.empty
                brkStart     := desc.brkStart
                brk          := desc.brkStart
                physMemAvail := inputs.init.physMemAvail
                trace        := []
                sigActions   := []
                sigAltStack  := {}
                sigMask      := 0#64
                sigPending   := 0#64
                trackCt      := false
                ctTrace?     := some [] }
            some (Arm64PartialFastState.ofConcrete fs staticLoEnd stackBaseNat)

/-- Computably initialize an `Arm64PartialFastState` directly from a `FastElfDesc`, raw ELF bytes,
    `ProcessInputs`, and static gap boundary `staticLoEnd`, building lazy 1 KiB segment trees via
    `desc.toFastRegions elfBytes` and forcing their outer skeleton once via `forceFastRegions`. -/
@[expose] def initElfPartialState (desc : FastElfCore.FastElfDesc)
    (elfBytes : List (BitVec 8)) (inputs : AsmCore.Process.ProcessInputs)
    (staticLoEnd : Nat) : Option Arm64PartialFastState :=
  forceFastRegions (desc.toFastRegions elfBytes) fun baseSegs =>
    initElfPartialStateFromRegs desc baseSegs inputs staticLoEnd

private theorem buildInitialStackFor_eq_of_fields (cfg : AsmCore.Process.ElfArchConfig)
    {img₁ img₂ : AsmCore.Process.ElfImage} (inputs : AsmCore.Process.ProcessInputs)
    (hentry : img₁.entry = img₂.entry)
    (hphdr : img₁.phdrVaddr = img₂.phdrVaddr)
    (hphent : img₁.phent = img₂.phent)
    (hphnum : img₁.phnum = img₂.phnum)
    (hbrk : img₁.brkStart = img₂.brkStart) :
    AsmCore.Process.buildInitialStackFor cfg img₁ inputs =
      AsmCore.Process.buildInitialStackFor cfg img₂ inputs := by
  unfold AsmCore.Process.buildInitialStackFor
  simp only [hentry, hphdr, hphent, hphnum, hbrk]

private theorem loadCellAt_none_of_end_le {rs : List AsmCore.Snapshot.Region}
    {lo : Nat} {a : BitVec 64}
    (hall : ∀ r ∈ rs, r.start.toNat + r.bytes.length ≤ lo)
    (hlo : lo ≤ a.toNat) :
    AsmCore.Snapshot.loadCellAt rs a = none := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    have hr := hall r List.mem_cons_self
    have hge : r.start.toNat ≤ a.toNat := by omega
    have hnot_lt : ¬ ((a - r.start).toNat < r.bytes.length) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)]
      omega
    simp only [AsmCore.Snapshot.loadCellAt, List.findSome?_cons, hnot_lt, ↓reduceDIte]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem loadCellAt_stack_none_of_lt {stackRegion : AsmCore.Snapshot.Region}
    {stackBaseNat top : Nat} {a : BitVec 64}
    (htop : top ≤ Arm64.USER_VA_LIMIT)
    (hlo : stackBaseNat ≤ stackRegion.start.toNat)
    (hhi : stackRegion.start.toNat + stackRegion.bytes.length ≤ top)
    (ha : a.toNat < stackBaseNat) :
    AsmCore.Snapshot.loadCellAt [stackRegion] a = none := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hlt : a.toNat < stackRegion.start.toNat := by omega
  have hsub : (a - stackRegion.start).toNat = 2 ^ 64 - stackRegion.start.toNat + a.toNat := by
    rw [BitVec.toNat_sub]
    have ha_lt : a.toNat < 2 ^ 64 := a.isLt
    have hs_lt : stackRegion.start.toNat < 2 ^ 64 := stackRegion.start.isLt
    omega
  have hnot_lt : ¬ ((a - stackRegion.start).toNat < stackRegion.bytes.length) := by
    rw [hsub]
    unfold Arm64.USER_VA_LIMIT at htop
    omega
  simp only [AsmCore.Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, hnot_lt,
    ↓reduceDIte]

private theorem mapZero_cells_none_of_lt {m : AsmCore.Memory}
    {stackBaseNat stackSize top : Nat} {a : BitVec 64}
    (htop : top ≤ Arm64.USER_VA_LIMIT)
    (hsz : stackSize ≤ top)
    (hsb : stackBaseNat = top - stackSize)
    (hm : m.cells a = none)
    (ha : a.toNat < stackBaseNat) :
    (m.mapZero (BitVec.ofNat 64 stackBaseNat) stackSize).cells a = none := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hsb_toNat : (BitVec.ofNat 64 stackBaseNat).toNat = stackBaseNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (a - BitVec.ofNat 64 stackBaseNat).toNat = 2 ^ 64 - stackBaseNat + a.toNat := by
    rw [BitVec.toNat_sub, hsb_toNat]
    have ha_lt : a.toNat < 2 ^ 64 := a.isLt
    omega
  have hnot_lt : ¬ ((a - BitVec.ofNat 64 stackBaseNat).toNat < stackSize) := by
    rw [hsub]
    unfold Arm64.USER_VA_LIMIT at htop
    omega
  unfold AsmCore.Mem.mapZero
  have hperm : (m.perm a).mapped = false := by simp [AsmCore.Mem.perm, hm, Option.mapped]
  simp only [hperm, hnot_lt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hm]

private theorem initElfPartialState_unpack
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 : Arm64PartialFastState}
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    let top := inputs.init.stackTop.toNat
    let stackSize := inputs.init.stackSize
    let stackBaseNat := top - stackSize
    checkLoadInputsPaths inputs = true ∧
    top ≤ Arm64.USER_VA_LIMIT ∧
    stackSize ≤ top ∧
    AsmCore.MMAP_MIN_ADDR ≤ staticLoEnd ∧
    desc.brkStart.toNat ≤ staticLoEnd ∧
    staticLoEnd ≤ stackBaseNat ∧
    (∀ d ∈ desc.segments, d.start.toNat + d.regionSize ≤ staticLoEnd) ∧
    ∃ sp stackRegion,
      AsmCore.Process.buildInitialStackFor Arm64.Process.arm64ElfCfg desc.shellImg inputs =
        .ok (sp, stackRegion) ∧
      stackBaseNat ≤ stackRegion.start.toNat ∧
      stackRegion.start.toNat + stackRegion.bytes.length ≤ top ∧
      ps0 = Arm64PartialFastState.ofConcrete
        { regs         := R32.const 0#64
          vregs        := R32.const 0#128
          sp           := sp
          pc           := desc.entry
          pstate       := Arm64.PState.zero
          fpsr         := 0#32
          tpidrEl0     := 0#64
          dit          := false
          exclFails    := inputs.init.exclFails
          status       := .Running
          mem          := initElfStackFastMem (desc.toFastRegions elfBytes) stackRegion
                            (BitVec.ofNat 64 stackBaseNat) stackSize
          fs           := FastFs.init inputs
          decCache     := DecCache.empty
          brkStart     := desc.brkStart
          brk          := desc.brkStart
          physMemAvail := inputs.init.physMemAvail
          trace        := []
          sigActions   := []
          sigAltStack  := {}
          sigMask      := 0#64
          sigPending   := 0#64
          trackCt      := false
          ctTrace?     := some [] }
        staticLoEnd stackBaseNat := by
  unfold initElfPartialState initElfPartialStateFromRegs at hinit
  simp only [forceFastRegions_eq] at hinit
  by_cases hc1 : (!checkLoadInputsPaths inputs ||
      !decide (inputs.init.stackTop.toNat ≤ Arm64.USER_VA_LIMIT) ||
      !decide (inputs.init.stackSize ≤ inputs.init.stackTop.toNat)) = true
  · simp only [hc1, ↓reduceIte] at hinit; cases hinit
  have hc1F := Bool.eq_false_iff.mpr hc1
  simp only [hc1F, Bool.false_eq_true, ↓reduceIte] at hinit
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hc1F
  obtain ⟨⟨hpaths, htop⟩, hsz⟩ := hc1F
  by_cases hc2 : (!decide (AsmCore.MMAP_MIN_ADDR ≤ staticLoEnd) ||
      !decide (desc.brkStart.toNat ≤ staticLoEnd) ||
      !decide (staticLoEnd ≤ inputs.init.stackTop.toNat - inputs.init.stackSize) ||
      !(desc.segments.all fun d => decide (d.start.toNat + d.regionSize ≤ staticLoEnd))) = true
  · simp only [hc2, ↓reduceIte] at hinit; cases hinit
  have hc2F := Bool.eq_false_iff.mpr hc2
  simp only [hc2F, Bool.false_eq_true, ↓reduceIte] at hinit
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, List.all_eq_true] at hc2F
  obtain ⟨⟨⟨hmin, hbrk⟩, hlo⟩, hsegs⟩ := hc2F
  cases hb : AsmCore.Process.buildInitialStackFor Arm64.Process.arm64ElfCfg desc.shellImg inputs with
  | error _ => rw [hb] at hinit; cases hinit
  | ok pair =>
    rcases pair with ⟨sp, stackRegion⟩
    rw [hb] at hinit
    dsimp only at hinit
    by_cases hc3 : (!decide (inputs.init.stackTop.toNat - inputs.init.stackSize ≤ stackRegion.start.toNat) ||
        !decide (stackRegion.start.toNat + stackRegion.bytes.length ≤ inputs.init.stackTop.toNat)) = true
    · simp only [hc3, ↓reduceIte] at hinit; cases hinit
    have hc3F := Bool.eq_false_iff.mpr hc3
    simp only [hc3F, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hinit
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hc3F
    obtain ⟨hsr_lo, hsr_hi⟩ := hc3F
    exact ⟨hpaths, htop, hsz, hmin, hbrk, hlo, hsegs, sp, stackRegion, rfl, hsr_lo, hsr_hi, hinit.symm⟩

/-- Soundness of `initElfPartialState` against `Arm64.Process.ElfImage.loadState` for any
    relocation map `ρ`. -/
theorem initElfPartialState_agrees_any {ρ : Nat → BitVec 64}
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {staticLoEnd : Nat} {s0 : Arm64.State} {ps0 : Arm64PartialFastState}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hparse : Arm64.Process.ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    ps0.Agrees ρ s0 := by
  obtain ⟨hpaths, htop, hsz, hmin, hbrk, hlo, hsegs, sp, stackRegion, hb_desc, hsr_lo, hsr_hi, hps0⟩ :=
    initElfPartialState_unpack hinit
  have hfields := desc.fields_eq_of_parseFor hc hparse
  obtain ⟨hentry, hphdr, hphent, hphnum, hbrkStart, hseg_eq⟩ := hfields
  have hb_img : Arm64.Process.buildInitialStack img inputs = .ok (sp, stackRegion) := by
    unfold Arm64.Process.buildInitialStack
    rw [buildInitialStackFor_eq_of_fields Arm64.Process.arm64ElfCfg (img₂ := desc.shellImg) inputs
      hentry hphdr hphent hphnum hbrkStart]
    exact hb_desc
  have hload_copy := hload
  unfold AsmCore.Process.ElfImage.loadState at hload_copy
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload_copy
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload_copy
  simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload_copy
  by_cases hdirs : (inputs.dirs.any fun d => AsmCore.hasLeadingSlash d || AsmCore.hasDotDot d) = true
  · simp [hdirs] at hload_copy
  simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload_copy
  by_cases hfiles : (inputs.files.any fun (p, bs) =>
      AsmCore.hasLeadingSlash p || AsmCore.hasDotDot p ||
        !decide (bs.length ≤ AsmCore.MAX_LFS_FILESIZE)) = true
  · simp [hfiles] at hload_copy
  have hrlim : inputs.init.rlimits = {} := by
    unfold checkLoadInputsPaths at hpaths
    simp only [Bool.and_eq_true] at hpaths
    cases hrl : inputs.init.rlimits with
    | mk a d f =>
      have h1 := hpaths.2.1.1; have h2 := hpaths.2.1.2; have h3 := hpaths.2.2
      rw [hrl] at h1 h2 h3
      cases a <;> cases d <;> cases f <;> simp at h1 h2 h3
      rfl
  simp only [hfiles, Bool.false_eq_true, ↓reduceIte, hb_img, hrlim,
    Option.isSome_none, Except.ok.injEq] at hload_copy
  subst hload_copy
  rw [hps0]
  have hbounds := FastElfDesc.boundsOk_of_fastCheckElfDescFor hc
  have hseg_end : ∀ r ∈ img.segments, r.start.toNat + r.bytes.length ≤ staticLoEnd := by
    intro r hr
    rw [hseg_eq] at hr
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
    change d.start.toNat + (d.toBytes elfBytes).length ≤ staticLoEnd
    rw [FastSegDesc.toBytes_length_of_boundsOk (hbounds d hd)]
    exact hsegs d hd
  have hgap : ∀ a : BitVec 64,
      staticLoEnd ≤ a.toNat →
      a.toNat < inputs.init.stackTop.toNat - inputs.init.stackSize →
      ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
        inputs.init.stackSize).cells a = none := by
    intro a ha_lo ha_hi
    refine mapZero_cells_none_of_lt htop hsz rfl ?_ ha_hi
    change AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion]) a = none
    rw [Snapshot.loadCellAt_append, loadCellAt_none_of_end_le hseg_end ha_lo,
      loadCellAt_stack_none_of_lt htop hsr_lo hsr_hi ha_hi]
  have hva : AtomSep.UserVaMappedMem
      ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
        inputs.init.stackSize) :=
    AtomSep.elf_loadState_userVaMapped htop hload
  have hmem_ag :
      (initElfStackFastMem (desc.toFastRegions elfBytes) stackRegion
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
        inputs.init.stackSize).Agrees
      ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
        inputs.init.stackSize) :=
    initElfStackFastMem_agrees_of_fastCheck hc hparse stackRegion
      (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
      inputs.init.stackSize
  refine Arm64PartialFastState.agrees_ofConcrete
    (hstatus := rfl)
    (hpc := hentry)
    (hsp := rfl)
    (htp := rfl)
    (hdit := rfl)
    (hexcl := rfl)
    (hpstate := rfl)
    (hfpsr := rfl)
    (hgprs := fun i _ => by simp [Arm64.RegFile.read, Arm64.RegFile.empty, R32.get_const])
    (hvregs := fun i => by simp [Arm64.VRegFile.read, Arm64.VRegFile.empty, R32.get_const])
    (hfs := FastFs.init_agrees inputs)
    (hbrkStart := hbrkStart)
    (hbrk := hbrkStart)
    (hphys := rfl)
    (htrace := rfl)
    (hsigAct := fun _ => rfl)
    (hsigAlt := rfl)
    (hsigMask := rfl)
    (hsigPend := rfl)
    (hsigInv := ⟨by change (0#64 &&& ~~~0#64) = 0#64; decide,
                 by change (0#64 &&& ~~~Arm64.SIGABRT_BIT) = 0#64; decide,
                 rfl⟩)
    (hva := hva)
    (hmem := hmem_ag)
    (hmin := hmin)
    (hlo := hlo)
    (hhi := Nat.le_trans (Nat.sub_le _ _) htop)
    (hgap := hgap)
    (hpermSound := initElfStackFastMem_permSound _ _ _ _)
    (hnoLazy := initElfStackFastMem_noLazyFree _ _ _ _)
    (hdc := DecCache.inv_empty _)
    (hbrkBounds := ⟨Nat.le_refl _, hbrk⟩)

/-- Soundness of `initElfPartialState` against `Arm64.Process.ElfImage.loadState` at the initial
    zero placement map `fun _ => 0#64`. -/
theorem initElfPartialState_agrees
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {staticLoEnd : Nat} {s0 : Arm64.State} {ps0 : Arm64PartialFastState}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hparse : Arm64.Process.ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    ps0.Agrees (fun _ => 0#64) s0 :=
  initElfPartialState_agrees_any hc hparse hload hinit

/-- Every state produced by `initElfPartialState` starts with empty `guardedStatic = []`. -/
theorem initElfPartialState_guardedStatic
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 : Arm64PartialFastState}
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    ps0.guardedStatic = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hps0⟩ := initElfPartialState_unpack hinit
  rw [hps0]; rfl

/-- Every state produced by `initElfPartialState` trivially satisfies `GuardedStaticMapped`. -/
theorem initElfPartialState_guardedStaticMapped
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 : Arm64PartialFastState}
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    GuardedStaticMapped ps0 := by
  intro p hp
  rw [initElfPartialState_guardedStatic hinit] at hp
  cases hp

/-- Whenever `fastCheckElfDescFor` and `initElfPartialState` succeed, `img.loadState inputs`
    automatically succeeds with an initial architectural state `s0` satisfying
    `ps0.Agrees (fun _ => 0#64) s0`. -/
theorem initElfPartialState_exists_loadState
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {staticLoEnd : Nat} {ps0 : Arm64PartialFastState}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hparse : Arm64.Process.ElfImage.parse elfBytes = .ok img)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    ∃ s0 : Arm64.State, img.loadState inputs = .ok s0 ∧ ps0.Agrees (fun _ => 0#64) s0 := by
  obtain ⟨img', hparse', _, _, _, _, _, hwf', _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  have himg_eq : img = img' := by
    have h1 : AsmCore.Process.ElfImage.parseFor Arm64.Process.arm64ElfCfg elfBytes = .ok img := hparse
    rw [hparse'] at h1
    injection h1 with h
    exact h.symm
  subst himg_eq
  obtain ⟨hpaths, _, _, _, _, _, _, sp, stackRegion, hb_desc, _, _, _⟩ :=
    initElfPartialState_unpack hinit
  have hfields := desc.fields_eq_of_parseFor hc hparse
  obtain ⟨hentry, hphdr, hphent, hphnum, hbrkStart, _⟩ := hfields
  have hb_img : Arm64.Process.buildInitialStack img inputs = .ok (sp, stackRegion) := by
    unfold Arm64.Process.buildInitialStack
    rw [buildInitialStackFor_eq_of_fields Arm64.Process.arm64ElfCfg (img₂ := desc.shellImg) inputs
      hentry hphdr hphent hphnum hbrkStart]
    exact hb_desc
  unfold checkLoadInputsPaths at hpaths
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpaths
  obtain ⟨⟨hdirs_f, hfiles_f⟩, ⟨hAs, hData⟩, hFsize⟩ := hpaths
  have hrlim : inputs.init.rlimits = {} := by
    cases hrl : inputs.init.rlimits with
    | mk a d f =>
      rw [hrl] at hAs hData hFsize
      cases a <;> cases d <;> cases f <;> simp at hAs hData hFsize
      rfl
  have hwf_img : img.WellFormed = true := hwf'
  let ptLoadBytes := img.segments.foldl (fun acc r => acc + r.bytes.length) 0
  let ptLoadDataBytes := img.segments.foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0
  let initStackMapped := AsmCore.Process.initialMappedStackBytes inputs sp.toNat
  let stackLo := inputs.init.stackTop.toNat - inputs.init.stackSize
  let s0 : Arm64.State :=
    let stackBase := BitVec.ofNat 64 stackLo
    let baseMem : AsmCore.Memory := ⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩
    let mem := baseMem.mapZero stackBase inputs.init.stackSize
    { regs         := Arm64.RegFile.empty
      vregs        := Arm64.VRegFile.empty
      sp           := sp
      pc           := img.entry
      pstate       := Arm64.PState.zero
      mem          := mem
      tpidrEl0     := 0#64
      exclFails    := inputs.init.exclFails
      sve          := Arm64.SveState.ofVlLen inputs.init.sveVl.toVlLen
      status       := .Running
      os           := {
        brkStart     := img.brkStart
        brk          := img.brkStart
        physMemAvail := inputs.init.physMemAvail
        rlimits      := {}
        totalVm      := ptLoadBytes + initStackMapped
        dataVm       := ptLoadDataBytes
        dataSegBytes := ptLoadDataBytes
        isStackByte  := fun a => decide (stackLo ≤ a.toNat ∧ a.toNat < inputs.init.stackTop.toNat)
        fs           := AsmCore.Process.initFsState inputs
        trace        := []
        sigMask      := 0#64
        sigPending   := 0#64
      } }
  have hload : img.loadState inputs = .ok s0 := by
    unfold AsmCore.Process.ElfImage.loadState
    simp only [Bind.bind, Pure.pure, Except.bind, Except.pure, hwf_img, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hdirs_f, hfiles_f, hb_img, hrlim, Option.isSome_none]
    rfl
  exact ⟨s0, hload, initElfPartialState_agrees hc hparse hload hinit⟩

/-! ## 5. Observable Outcome Bridge, Hook Composition, & Whole-Binary `ElfRunsTo` Theorems -/

/-- Decidable check that `st` is a normal or signal-terminated `ExecStatus` (`.Exited` or
    `.Signaled`). -/
@[expose] def isTerminatedStatus : AsmCore.ExecStatus → Bool
  | .Exited _ => true
  | .Signaled _ => true
  | _ => false

/-- Observable `ProcessOutcome` characterization guaranteed by `ps.Agrees ρ sf` whenever `ps` has
    terminated (`.Exited` or `.Signaled`), connecting `FastFs` checkers (`stdoutBytes`,
    `stderrBytes`, `checkFile`, `matchesFiles`) directly to `out`. -/
@[expose] def FastOutcomeAgrees (ps : Arm64PartialFastState)
    (out : AsmCore.Process.ProcessOutcome) : Prop :=
  out.stdout = FastFs.stdoutBytes ps.fs.trace ∧
  out.stderr = FastFs.stderrBytes ps.fs.trace ∧
  ps.fs.fs.Agrees out.fs ∧
  (∀ code, ps.fs.status = .Exited code → out.exitCode = code ∧ out.signal = none) ∧
  (∀ sig, ps.fs.status = .Signaled sig →
    out.exitCode = BitVec.ofNat 64 (128 + sig.toNat) ∧ out.signal = some sig.toNat)

namespace FastOutcomeAgrees

theorem stdout_eq {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    (h : FastOutcomeAgrees ps out) :
    out.stdout = FastFs.stdoutBytes ps.fs.trace := h.1

theorem stderr_eq {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    (h : FastOutcomeAgrees ps out) :
    out.stderr = FastFs.stderrBytes ps.fs.trace := h.2.1

theorem fs_agrees {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    (h : FastOutcomeAgrees ps out) :
    ps.fs.fs.Agrees out.fs := h.2.2.1

theorem exitCode_of_exited {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {code : BitVec 64} (h : FastOutcomeAgrees ps out) (he : ps.fs.status = .Exited code) :
    out.exitCode = code ∧ out.signal = none := h.2.2.2.1 code he

theorem exitCode_of_signaled {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {sig : BitVec 7} (h : FastOutcomeAgrees ps out) (hs : ps.fs.status = .Signaled sig) :
    out.exitCode = BitVec.ofNat 64 (128 + sig.toNat) ∧ out.signal = some sig.toNat :=
  h.2.2.2.2 sig hs

theorem checkStdout_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {expected : List (BitVec 8)} (h : FastOutcomeAgrees ps out)
    (hchk : FastFs.checkStdout ps.fs.trace expected = true) :
    out.stdout = expected := by
  rw [h.1]
  exact eq_of_beq hchk

theorem checkStderr_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {expected : List (BitVec 8)} (h : FastOutcomeAgrees ps out)
    (hchk : FastFs.checkStderr ps.fs.trace expected = true) :
    out.stderr = expected := by
  rw [h.2.1]
  exact eq_of_beq hchk

theorem checkStderrIn_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {allowed : List (List (BitVec 8))} (h : FastOutcomeAgrees ps out)
    (hchk : FastFs.checkStderrIn ps.fs.trace allowed = true) :
    out.stderr ∈ allowed := by
  rw [h.2.1]
  exact List.contains_iff_mem.mp hchk

theorem checkFile_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {path : String} {expected : Option (List (BitVec 8))} (h : FastOutcomeAgrees ps out)
    (hchk : ps.fs.fs.checkFile path expected = true) :
    out.fileBytes? path = expected :=
  FastFs.checkFile_outcome_sound h.2.2.1 hchk

theorem matchesFiles_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {expected : List (String × List (BitVec 8))} (h : FastOutcomeAgrees ps out)
    (hm : ps.fs.fs.matchesFiles expected = true) (path : String) :
    out.fileBytes? path =
      FastFs.optEntryBytes? ((AsmCore.Process.initFsState { files := expected }).files path) :=
  FastFs.matchesFiles_outcome_sound h.2.2.1 hm path

theorem matchesFilesExcluding_sound {ps : Arm64PartialFastState}
    {out : AsmCore.Process.ProcessOutcome}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : FastOutcomeAgrees ps out)
    (hm : ps.fs.fs.matchesFilesExcluding excluded expected = true) (path : String) :
    (if (excluded.map AsmCore.normalizePath).contains (AsmCore.normalizePath path) then none
     else out.fileBytes? path) =
      (if (excluded.map AsmCore.normalizePath).contains (AsmCore.normalizePath path) then none
       else FastFs.optEntryBytes?
         ((AsmCore.Process.initFsState { files := expected }).files path)) :=
  FastFs.matchesFilesExcluding_outcome_sound h.2.2.1 hm path

theorem matchesFilesExcluding_of_not_excluded {ps : Arm64PartialFastState}
    {out : AsmCore.Process.ProcessOutcome}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : FastOutcomeAgrees ps out)
    (hm : ps.fs.fs.matchesFilesExcluding excluded expected = true)
    {path : String}
    (hnot : (excluded.map AsmCore.normalizePath).contains (AsmCore.normalizePath path) = false) :
    out.fileBytes? path =
      FastFs.optEntryBytes? ((AsmCore.Process.initFsState { files := expected }).files path) :=
  FastFs.matchesFilesExcluding_outcome_of_not_excluded h.2.2.1 hm hnot

end FastOutcomeAgrees

private theorem exists_terminatedOutcome_of_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {sf : Arm64.State}
    (hag : ps.Agrees ρ sf)
    (hterm : isTerminatedStatus ps.fs.status = true) :
    ∃ out : AsmCore.Process.ProcessOutcome,
      Arm64.Process.ProcessTerminatedOutcome sf out ∧ FastOutcomeAgrees ps out := by
  cases hst : ps.fs.status with
  | Exited code =>
    refine ⟨AsmCore.Process.ProcessOutcome.ofOsState code sf.os,
      Or.inl ⟨code, hag.status.trans hst, rfl⟩, ?_⟩
    refine ⟨?_, ?_, hag.fs, ?_, ?_⟩
    · simp [AsmCore.Process.ProcessOutcome.ofOsState, hag.trace, FastFs.stdoutBytes_eq_traceStreamBytes]
    · simp [AsmCore.Process.ProcessOutcome.ofOsState, hag.trace, FastFs.stderrBytes_eq_traceStreamBytes]
    · intro c hc
      rw [hst] at hc; injection hc with hc; subst hc
      exact ⟨rfl, rfl⟩
    · intro sig hs; rw [hst] at hs; cases hs
  | Signaled sig =>
    refine ⟨AsmCore.Process.ProcessOutcome.ofOsSignal sig sf.os,
      Or.inr ⟨sig, hag.status.trans hst, rfl⟩, ?_⟩
    refine ⟨?_, ?_, hag.fs, ?_, ?_⟩
    · simp [AsmCore.Process.ProcessOutcome.ofOsSignal, hag.trace, FastFs.stdoutBytes_eq_traceStreamBytes]
    · simp [AsmCore.Process.ProcessOutcome.ofOsSignal, hag.trace, FastFs.stderrBytes_eq_traceStreamBytes]
    · intro c hc; rw [hst] at hc; cases hc
    · intro s' hs
      rw [hst] at hs; injection hs with hs; subst hs
      exact ⟨rfl, rfl⟩
  | _ => rw [hst] at hterm; cases hterm

/-- Lift `fastRunUntilExitPartial` directly to `Arm64.Process.ProcessRunsTo`, handling both normal
    or signaled termination (`isTerminatedStatus`) and `.OutOfMemory` stops. -/
theorem processRunsTo_of_fastRunUntilExit
    {maxLog2 : Nat} {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState}
    {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hrun : fastRunUntilExitPartial maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → s0.mem.KeepsFrozen sf.mem → oom sf)) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom := by
  refine processRunsTo_of_stepReaches_terminated ?_
  refine stepReaches_mono ?_ (fastRunUntilExitPartial_sound hag0 hrun)
  intro sf ⟨ρ', hag', _, hkf⟩
  rcases hdone with ⟨hterm, hpost⟩ | ⟨hoom_st, hoom⟩
  · obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
    exact Or.inl ⟨out, hto, hpost out hoag⟩
  · exact Or.inr ⟨hag'.status.trans hoom_st, hoom ρ' sf hag' hkf⟩

/-- Convenience specialization of `processRunsTo_of_fastRunUntilExit` for cleanly terminated runs
    (`.Exited` or `.Signaled`, arbitrary `oom`). -/
theorem processRunsTo_of_fastRunUntilExit_terminated
    {maxLog2 : Nat} {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState}
    {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hrun : fastRunUntilExitPartial maxLog2 ps0 = some psFinal)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → post out) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom :=
  processRunsTo_of_fastRunUntilExit hag0 hrun (Or.inl ⟨hterm, hpost⟩)

/-- Lift `fastRunUntilExitPartialCt` directly to `Arm64.Process.ProcessRunsTo` with constant-time
    trace postcondition `(AsmCore.ctTrace? tr).isSome = true`. -/
theorem processRunsTo_of_fastRunUntilExitCt
    {maxLog2 : Nat} {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState}
    {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → s0.mem.KeepsFrozen sf.mem → oom sf)) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom
      (fun _ tr => (AsmCore.ctTrace? tr).isSome = true) := by
  refine stepReachesTrace_mono ?_ (fastRunUntilExitPartialCt_sound hag0 rfl hrun)
  intro sf tr ⟨ρ', hag', _, hkf, hct⟩
  rcases hdone with ⟨hterm, hpost⟩ | ⟨hoom_st, hoom⟩
  · obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
    exact Or.inl ⟨out, hto, hpost out hoag, hct⟩
  · exact Or.inr ⟨hag'.status.trans hoom_st, hoom ρ' sf hag' hkf⟩

/-- Turnkey whole-binary theorem proving `Arm64.Process.ElfRunsTo` for concrete `inputs` directly
    from `fastCheckElfDescFor`, `initElfPartialState`, and `fastRunUntilExitPartial`. -/
theorem elfRunsTo_of_fastRunUntilExit
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd maxLog2 : Nat}
    {ps0 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : AsmCore.Process.ProcessInputs → Arm64.State → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hrun : fastRunUntilExitPartial maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → oom inputs sf)) :
    Arm64.Process.ElfRunsTo elfBytes (· = inputs) (fun _ out => post out) oom
      Arm64.Program.pureMem := by
  obtain ⟨img, hparse, _, _, _, _, _, _, _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  refine ⟨img, hparse, fun inp hinp => ?_⟩
  subst hinp
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hc hparse hinit
  refine ⟨s0, hload, processRunsTo_of_fastRunUntilExit hag0 hrun ?_⟩
  rcases hdone with h1 | ⟨hoom_st, hoom_fn⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hoom_st, fun ρ' sf hag' _ => hoom_fn ρ' sf hag'⟩

/-- Turnkey whole-binary constant-time theorem proving `Arm64.Process.ElfRunsTo` with
    `tracePost := fun _ _ tr => (AsmCore.ctTrace? tr).isSome = true` from
    `fastCheckElfDescFor`, `initElfPartialState`, and `fastRunUntilExitPartialCt`. -/
theorem elfRunsTo_of_fastRunUntilExitCt
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd maxLog2 : Nat}
    {ps0 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : AsmCore.Process.ProcessInputs → Arm64.State → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → oom inputs sf)) :
    Arm64.Process.ElfRunsTo elfBytes (· = inputs) (fun _ out => post out) oom
      Arm64.Program.pureMem (fun _ _ tr => (AsmCore.ctTrace? tr).isSome = true) := by
  obtain ⟨img, hparse, _, _, _, _, _, _, _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  refine ⟨img, hparse, fun inp hinp => ?_⟩
  subst hinp
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hc hparse hinit
  refine ⟨s0, hload, processRunsTo_of_fastRunUntilExitCt hag0 hrun ?_⟩
  rcases hdone with h1 | ⟨hoom_st, hoom_fn⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hoom_st, fun ρ' sf hag' _ => hoom_fn ρ' sf hag'⟩

/-- Compose a verified Hoare-hook transition (`StepReaches` from pre-hook state `s1` satisfying
    `ps1.Agrees ρ1 s1` to post-hook states `sf` establishing `ps2.Agrees ρ2 sf` and
    `s1.mem.KeepsFrozen sf.mem`, e.g. via `stepReaches_lift_masked_nosvc_split` and
    `applyHookReturn_agrees_of_maskedPostRel`) with a post-hook `StepReaches` continuation from
    `ps2`. -/
theorem composePartialHookStep
    {ρ1 : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s1 : Arm64.State}
    {Q_hook Q_final : Arm64.State → Prop}
    (_hag1 : ps1.Agrees ρ1 s1)
    (hhook : Arm64.StepReaches Arm64.Program.pureMem Q_hook s1)
    (hbridge : ∀ sf, Q_hook sf →
      ∃ ρ2, ps2.Agrees ρ2 sf ∧ s1.mem.KeepsFrozen sf.mem)
    (hcont : ∀ ρ2 sf, ps2.Agrees ρ2 sf → s1.mem.KeepsFrozen sf.mem →
      Arm64.StepReaches Arm64.Program.pureMem Q_final sf) :
    Arm64.StepReaches Arm64.Program.pureMem Q_final s1 :=
  stepReaches_bind hhook fun sf hq => by
    obtain ⟨ρ2, hag2, hkf⟩ := hbridge sf hq
    exact hcont ρ2 sf hag2 hkf

/-- Compose a verified Hoare-hook transition with a post-hook `Arm64.Process.ProcessRunsTo`
    continuation. -/
theorem composePartialHookProcessRunsTo
    {ρ1 : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s1 : Arm64.State}
    {Q_hook : Arm64.State → Prop}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (_hag1 : ps1.Agrees ρ1 s1)
    (hhook : Arm64.StepReaches Arm64.Program.pureMem Q_hook s1)
    (hbridge : ∀ sf, Q_hook sf →
      ∃ ρ2, ps2.Agrees ρ2 sf ∧ s1.mem.KeepsFrozen sf.mem)
    (hcont : ∀ ρ2 sf, ps2.Agrees ρ2 sf → s1.mem.KeepsFrozen sf.mem →
      Arm64.Process.ProcessRunsTo Arm64.Program.pureMem sf post oom) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s1 post oom :=
  processRunsTo_bind_stepReaches hhook fun sf hq => by
    obtain ⟨ρ2, hag2, hkf⟩ := hbridge sf hq
    exact hcont ρ2 sf hag2 hkf

/-- Composable breakpoint combinator: runs `fastRunUntilPcPartial targetPc maxLog2 ps0 = some ps1`
    and hands the reached state `s1` (with `ps1.Agrees ρ1 s1`, `s1.status = .Running`,
    `s1.pc = targetPc`, and `s0.mem.KeepsFrozen s1.mem`) to any `ProcessRunsTo` continuation
    (enabling arbitrary multi-hook chains). -/
theorem processRunsTo_of_fastRunUntilPc_then
    {targetPc : BitVec 64} {maxLog2 : Nat} {ρ0 : Nat → BitVec 64}
    {ps0 ps1 : Arm64PartialFastState} {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ0 s0)
    (hpre : fastRunUntilPcPartial targetPc maxLog2 ps0 = some ps1)
    (hcont : ∀ ρ1 s1,
      ps1.Agrees ρ1 s1 → s1.status = .Running → s1.pc = targetPc →
      s0.mem.KeepsFrozen s1.mem →
      Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s1 post oom) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom :=
  processRunsTo_bind_stepReaches (fastRunUntilPcPartial_sound hag0 hpre)
    fun s1 ⟨ρ1, hag1, hrun1, hpc1, hkf1⟩ => hcont ρ1 s1 hag1 hrun1 hpc1 hkf1

/-- Turnkey 3-phase whole-binary theorem (**`initElfPartialState` → `fastRunUntilPcPartial` →
    verified Hoare hook transition → `fastRunUntilExitPartial`**) proving
    `Arm64.Process.ElfRunsTo` in one shot. -/
theorem elfRunsTo_of_fastRunWithHook
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs}
    {staticLoEnd : Nat} {hookPc : BitVec 64} {preLog2 postLog2 : Nat}
    {ps0 ps1 ps2 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : AsmCore.Process.ProcessInputs → Arm64.State → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hpre : fastRunUntilPcPartial hookPc preLog2 ps0 = some ps1)
    (hhook : ∀ img s0 ρ1 s1,
      Arm64.Process.ElfImage.parse elfBytes = .ok img →
      img.loadState inputs = .ok s0 →
      ps1.Agrees ρ1 s1 →
      s1.status = .Running →
      s1.pc = hookPc →
      s0.mem.KeepsFrozen s1.mem →
      Arm64.StepReaches Arm64.Program.pureMem
        (fun s2 => ∃ ρ2, ps2.Agrees ρ2 s2 ∧ s1.mem.KeepsFrozen s2.mem) s1)
    (hpostRun : fastRunUntilExitPartial postLog2 ps2 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → oom inputs sf)) :
    Arm64.Process.ElfRunsTo elfBytes (· = inputs) (fun _ out => post out) oom
      Arm64.Program.pureMem := by
  obtain ⟨img, hparse, _, _, _, _, _, _, _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  refine ⟨img, hparse, fun inp hinp => ?_⟩
  subst hinp
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hc hparse hinit
  refine ⟨s0, hload, ?_⟩
  refine processRunsTo_of_fastRunUntilPc_then hag0 hpre fun ρ1 s1 hag1 hrun1 hpc1 hkf01 => ?_
  refine composePartialHookProcessRunsTo hag1 (hhook img s0 ρ1 s1 hparse hload hag1 hrun1 hpc1 hkf01)
    (fun _ h => h) fun ρ2 s2 hag2 _ => ?_
  refine processRunsTo_of_fastRunUntilExit hag2 hpostRun ?_
  rcases hdone with h1 | ⟨hoom_st, hoom_fn⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hoom_st, fun ρ' sf hag' _ => hoom_fn ρ' sf hag'⟩

end ProofLib.Arm64.FastExec

end
