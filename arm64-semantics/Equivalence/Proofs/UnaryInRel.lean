/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Proofs.HybridSim
public import ProofLib.Logic

/-!
# `Equivalence.Proofs.UnaryInRel`: Semantic Sandwich (Modes 1 & 2 + Ghost `peakA` Memory Sync)

- **Layer / Role**: `Equivalence` untrusted proof theory (`Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - `SandwichInv`: couples two completely independent unary `AtomSep.GroundHoldsAt` worlds
    (`sA`, `sB`) at the `Prop` level via a pure relation `R`, `ObsLag`, and `MemCoupling`.
  - `stepReaches_to_angelic` / `stepReaches_to_angelic_plus`: 5-line bridge turning demonic
    unary `StepReaches` on reference `A` directly into existential `Steps` / `StepsPlus` (zero
    angelic rewrite of ProofLib V4 or `VerifiedLibraries`).
  - Mode 1 (`bigStep_stepB_reaches`, `bigStep_stepB_reaches_plus`): advances candidate `B` across
    any unary `AtomSep.Reaches` theorem while `A` stays parked (zero frame tax on `A`).
  - Mode 2a (`bigStep_stepA_reaches`, `bigStep_stepA_reaches_plus`): advances reference `A` across
    any unary `AtomSep.Reaches` theorem, automatically updating `MemCoupling`.
  - Mode 2b (`bigStep_stepA_angelicSvc`, `angelic_getrandom_step`, `angelic_clockGettime_step`):
    supplies an explicit angelic witness at a single non-deterministic `SVC #0` choice point on `A`.
  - Ghost `peakA` credit sync (`physMem_unlock_entails`, `bigStep_memSync`): unlocks
    `ms.mult * (peakA' - peakA)` `AtomSep.physMem` credits in `B`'s unary heap whenever `A`'s
    running memory peak rises.
  - `traceMonotone_pureMem` / `traceMonotone_stdioCli` / `traceMonotone_noSyscalls`: proves
    `TraceMonotone` for the standard Linux AArch64 `Program` bundles.
-/

set_option autoImplicit false

namespace Equivalence.Proofs

open Arm64 Arm64.Process AtomSep Equivalence

/-! ## 1. Five-Line Angelic Soundness Bridge (`StepReaches → ∃ Steps`) -/

/-- Demonic reachability (`StepReaches`) immediately implies existential reachability (`Steps`).
    Lifts 100% of unary ProofLib V4 and `VerifiedLibraries` theorems into Mode 2 for free. -/
public theorem stepReaches_to_angelic {prog : Program} {done : State → Prop} {s : State}
    (h : StepReaches prog done s) : ∃ s', Steps prog s s' ∧ done s' := by
  induction h with
  | @here s hdone => exact ⟨s, .refl s, hdone⟩
  | @step s _ hprog _ ih =>
      rcases hprog with ⟨s1, hs1⟩
      rcases ih s1 hs1 with ⟨sf, hrest, hdone⟩
      exact ⟨sf, .step hs1 hrest, hdone⟩

/-- Non-empty variant: if `StepReaches prog done s` holds and `¬ done s`, then `s` takes at least
    one step (`StepsPlus`) to a state satisfying `done`. -/
public theorem stepReaches_to_angelic_plus {prog : Program} {done : State → Prop} {s : State}
    (h : StepReaches prog done s) (hNot : ¬ done s) :
    ∃ s', StepsPlus prog s s' ∧ done s' := by
  cases h with
  | here hdone => exact absurd hdone hNot
  | step _ hprog hnext =>
      rcases hprog with ⟨s1, hs1⟩
      rcases stepReaches_to_angelic (hnext s1 hs1) with ⟨sf, hrest, hdone⟩
      exact ⟨sf, StepsPlus.of_step_steps hs1 hrest, hdone⟩

/-- Extract `BigStepHybridSim`'s `≥ 1`-step `StepReaches` premise from `StepReaches prog done s`
    whenever `¬ done s`. -/
public theorem stepReaches_split_first {prog : Program} {done : State → Prop} {s : State}
    (h : StepReaches prog done s) (hNot : ¬ done s) :
    (∃ s', Step prog s s') ∧ ∀ s', Step prog s s' → StepReaches prog done s' := by
  cases h with
  | here hdone => exact absurd hdone hNot
  | step _ hprog hnext => exact ⟨hprog, hnext⟩

/-! ## 2. The Semantic Sandwich Invariant (`SandwichInv`) -/

/-- The Semantic Sandwich invariant: two completely independent unary `AtomSep` / ProofLib V4
    worlds (`GroundHoldsAt sA hA (PA xA)` and `GroundHoldsAt sB hB (PB xB)`) coupled at the `Prop`
    level by a pure relation `R`, buffered observation lag `ObsLag`, and ghost peak-memory witness
    `MemCoupling`. -/
@[expose] public def SandwichInv {Ev Out αA αB : Type}
    (obs : Observer Ev Out) (ms : MemScale) (mA0 : Nat)
    (PA : αA → SepProp) (PB : αB → SepProp)
    (R : αA → αB → ObsLag Ev → State → State → Prop)
    (sA sB : State) : Prop :=
  ∃ (xA : αA) (xB : αB) (hA hB : GroundHeap) (lag : ObsLag Ev)
    (_mc : MemCoupling ms mA0 sA sB),
    LagHolds obs lag sA sB ∧
    GroundHoldsAt sA hA (PA xA) ∧
    GroundHoldsAt sB hB (PB xB) ∧
    R xA xB lag sA sB

/-! ## 3. Mode 1: Unary `B` Stutter via `AtomSep.Reaches` -/

/-- **Mode 1 (`bigStep_stepB_reaches`)**: lift any unary `AtomSep.Reaches` theorem on candidate
    binary `B` into a demonic `StepReaches Program.pureMem` block while reference `A` stays
    completely untouched (`0` frame tax on `A`). -/
public theorem bigStep_stepB_reaches {s0B : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0B.status = .Running) (hpc : s0B.pc = entryPc)
    (hva : UserVaMappedMem s0B.mem) (hsig : SigStateInvState s0B)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0B.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0B.mem.perm a = some Perm.rx ∨ s0B.mem.perm a = some Perm.ro) ∧
      s0B.mem.isLazyFree a = false)
    (hctx : memPool s0B.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0B h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0B) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    StepReaches Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        P_reg sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s0B :=
  Reaches.ground_adequacy_stepReaches hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches

/-- Non-empty Mode 1 variant when `P_reg` does not hold at the entry registers (e.g. `pc' ≠ entryPc`),
    discharging `BigStepHybridSim`'s `≥ 1`-step block obligation directly. -/
public theorem bigStep_stepB_reaches_plus {s0B : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hNotEntry : ¬ P_reg s0B.pc (MachineRegs.ofState s0B))
    (hrun : s0B.status = .Running) (hpc : s0B.pc = entryPc)
    (hva : UserVaMappedMem s0B.mem) (hsig : SigStateInvState s0B)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0B.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0B.mem.perm a = some Perm.rx ∨ s0B.mem.perm a = some Perm.ro) ∧
      s0B.mem.isLazyFree a = false)
    (hctx : memPool s0B.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0B h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0B) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    (∃ sB', Step Program.pureMem s0B sB') ∧
    ∀ sB', Step Program.pureMem s0B sB' →
      StepReaches Program.pureMem (fun sf =>
        ∃ h_post : GroundHeap,
          sf.status = .Running ∧
          P_reg sf.pc (MachineRegs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) sB' := by
  have hSR := bigStep_stepB_reaches hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches
  exact stepReaches_split_first hSR (fun ⟨_, _, hP, _, _, _⟩ => hNotEntry hP)

/-! ## 4. Mode 2a & 2b: Unary `A` + Targeted Angelic `SVC #0` Witnesses -/

/-- **Mode 2a (`bigStep_stepA_reaches`)**: lift any unary `AtomSep.Reaches` theorem on reference
    binary `A` directly into existential `Steps` (with updated `MemCoupling`), requiring zero
    angelic rewrite of ProofLib V4 or `VerifiedLibraries`. -/
public theorem bigStep_stepA_reaches {ms : MemScale} {mA0 : Nat} {s0A sB : State}
    {entryPc : BitVec 64} {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (mc : MemCoupling ms mA0 s0A sB)
    (hrun : s0A.status = .Running) (hpc : s0A.pc = entryPc)
    (hva : UserVaMappedMem s0A.mem) (hsig : SigStateInvState s0A)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0A.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0A.mem.perm a = some Perm.rx ∨ s0A.mem.perm a = some Perm.ro) ∧
      s0A.mem.isLazyFree a = false)
    (hctx : memPool s0A.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0A h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0A) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    ∃ (sfA : State) (h_post : GroundHeap) (_mc' : MemCoupling ms mA0 sfA sB),
      Steps Program.pureMem s0A sfA ∧
      sfA.status = .Running ∧
      P_reg sfA.pc (MachineRegs.ofState sfA) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sfA.mem ∧
      GroundHoldsAt sfA h_post (R_post sfA.pc (MachineRegs.ofState sfA)) := by
  rcases Reaches.ground_adequacy hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches with
    ⟨sfA, h_post, hSteps, hRun', hPreg, hd', hm', hPost⟩
  exact ⟨sfA, h_post, mc.stepA, hSteps, hRun', hPreg, hd', hm', hPost⟩

/-- Non-empty Mode 2a variant producing `StepsPlus` on `A` whenever `¬ P_reg s0A.pc (ofState s0A)`. -/
public theorem bigStep_stepA_reaches_plus {ms : MemScale} {mA0 : Nat} {s0A sB : State}
    {entryPc : BitVec 64} {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (mc : MemCoupling ms mA0 s0A sB)
    (hNotEntry : ¬ P_reg s0A.pc (MachineRegs.ofState s0A))
    (hrun : s0A.status = .Running) (hpc : s0A.pc = entryPc)
    (hva : UserVaMappedMem s0A.mem) (hsig : SigStateInvState s0A)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0A.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0A.mem.perm a = some Perm.rx ∨ s0A.mem.perm a = some Perm.ro) ∧
      s0A.mem.isLazyFree a = false)
    (hctx : memPool s0A.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0A h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0A) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    ∃ (sfA : State) (h_post : GroundHeap) (_mc' : MemCoupling ms mA0 sfA sB),
      StepsPlus Program.pureMem s0A sfA ∧
      sfA.status = .Running ∧
      P_reg sfA.pc (MachineRegs.ofState sfA) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sfA.mem ∧
      GroundHoldsAt sfA h_post (R_post sfA.pc (MachineRegs.ofState sfA)) := by
  have hSR := Reaches.ground_adequacy_stepReaches hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches
  rcases stepReaches_to_angelic_plus hSR (fun ⟨_, _, hP, _, _, _⟩ => hNotEntry hP) with
    ⟨sfA, hPlus, h_post, hRun', hPreg, hd', hm', hPost⟩
  exact ⟨sfA, h_post, mc.stepA, hPlus, hRun', hPreg, hd', hm', hPost⟩

/-- **Mode 2b (`bigStep_stepA_angelicSvc`)**: advance reference `A` across a single non-deterministic
    `SVC #0` instruction by supplying an explicit witness `sRaw` satisfying `prog.svc sA sRaw`. -/
public theorem bigStep_stepA_angelicSvc {prog : Program} {sA sRaw : State}
    (hrun : sA.status = .Running)
    (hfetch : prog.fetchMem sA.mem sA.pc = some (.system false 0#16))
    (hsvc : prog.svc sA sRaw)
    (hvl : sRaw.sve.vlLen = sA.sve.vlLen := by rfl) :
    StepsPlus prog sA (wrapSvcState sA sRaw) :=
  StepsPlus.single (Step.exec_svc hrun hfetch ⟨sRaw, sRaw.sve, hsvc, hvl, rfl⟩)

/-- Targeted angelic witness for Linux `getrandom(buf, count, flags)` (`SYS_GETRANDOM = 278`):
    chooses an arbitrary `chosenBytes` of length `count.toNat` on reference `A` so `A`'s branch
    matches `B`'s canonical choice. -/
public theorem angelic_getrandom_step {sA : State} (chosenBytes : List (BitVec 8))
    (hrun : sA.status = .Running)
    (hfetch : Program.pureMem.fetchMem sA.mem sA.pc = some (.system false 0#16))
    (hnr : sA.readReg64 Reg.x8 = SYS_GETRANDOM)
    (hflagsOk :
      let flags := (sA.readReg64 Reg.x2).truncate 32
      (flags &&& ~~~GRND_KNOWN_MASK) = 0#32 ∧
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcountPos : sA.readReg64 Reg.x1 ≠ 0#64)
    (hcountLe : (sA.readReg64 Reg.x1).toNat ≤ MAX_RW_COUNT)
    (hcanW : sA.mem.canWrite (sA.readReg64 Reg.x0) (sA.readReg64 Reg.x1).toNat = true)
    (hlen : chosenBytes.length = (sA.readReg64 Reg.x1).toNat) :
    let sRaw := applySyscallResult sA
      (AsmCore.SyscallResult.retVal (sA.mem.writeBytes (sA.readReg64 Reg.x0) chosenBytes) sA.os
        (sA.readReg64 Reg.x1))
    StepsPlus Program.pureMem sA (wrapSvcState sA sRaw) := by
  intro sRaw
  apply bigStep_stepA_angelicSvc hrun hfetch
  have hFind : Syscall.standardTable.find? (·.1 == SYS_GETRANDOM) =
      some (SYS_GETRANDOM, execGetrandomRel) := rfl
  change Syscall.dispatch Syscall.standardTable sA sRaw
  unfold Syscall.dispatch
  rw [hnr, hFind]
  dsimp only [execGetrandomRel, AsmCore.execGetrandomRel, arm64Args]
  have hF1 : (((sA.readReg64 Reg.x2).truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32) = false := by
    simp [hflagsOk.1]
  have hF2 : (((sA.readReg64 Reg.x2).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) ==
      (GRND_RANDOM ||| GRND_INSECURE)) = false := by
    simp [hflagsOk.2]
  have hGt : ¬ (sA.readReg64 Reg.x1).toNat > MAX_RW_COUNT := Nat.not_lt.mpr hcountLe
  have hNe0 : (sA.readReg64 Reg.x1 == 0#64) = false := by simp [hcountPos]
  simp only [hF1, hF2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hGt, hNe0, hcanW, Bool.not_true]
  exact ⟨chosenBytes, hlen, rfl⟩

/-- Targeted angelic witness for Linux `clock_gettime(clk_id, tp)` (`SYS_CLOCK_GETTIME = 113`):
    chooses an arbitrary normalized `ts : Timespec` on reference `A`. -/
public theorem angelic_clockGettime_step {sA : State} (ts : Timespec)
    (hrun : sA.status = .Running)
    (hfetch : Program.pureMem.fetchMem sA.mem sA.pc = some (.system false 0#16))
    (hnr : sA.readReg64 Reg.x8 = SYS_CLOCK_GETTIME)
    (hclk : ((sA.readReg64 Reg.x0).truncate 32).toNat ≤ 7)
    (hcanW : sA.mem.canWrite (sA.readReg64 Reg.x1) 16 = true) :
    let sRaw := applySyscallResult sA
      (AsmCore.SyscallResult.retVal (sA.mem.writeBytes (sA.readReg64 Reg.x1) (AsmCore.encodeTimespec ts))
        sA.os 0#64)
    StepsPlus Program.pureMem sA (wrapSvcState sA sRaw) := by
  intro sRaw
  apply bigStep_stepA_angelicSvc hrun hfetch
  have hFind : Syscall.standardTable.find? (·.1 == SYS_CLOCK_GETTIME) =
      some (SYS_CLOCK_GETTIME, execClockGettimeRel) := rfl
  change Syscall.dispatch Syscall.standardTable sA sRaw
  unfold Syscall.dispatch
  rw [hnr, hFind]
  dsimp only [execClockGettimeRel, AsmCore.execClockGettimeRel, arm64Args]
  have hNotGt : ¬ ((sA.readReg64 Reg.x0).truncate 32).toNat > 7 := Nat.not_lt.mpr hclk
  simp only [hNotGt, ↓reduceIte, hcanW, Bool.not_true, Bool.false_eq_true]
  exact ⟨ts, rfl⟩

/-! ## 5. Ghost `peakA` Credit Sync (`AtomSep.physMem` Unlock) -/

/-- Pure separation-logic credit transfer: whenever `A`'s running dynamic peak rises from `p` to
    `p' ≤ mA0`, `B` unlocks `ms.mult * (p' - p)` `AtomSep.physMem` credits out of its untouched
    `physMem (ms.mult * (mA0 - p))` reserve without needing any analytic lower bound on `A`. -/
public theorem physMem_unlock_entails (ms : MemScale) (mA0 p p' creditB : Nat)
    (hge : p ≤ p') (hle : p' ≤ mA0) :
    (physMem creditB ∗ physMem (ms.mult * (mA0 - p))) ⊢
      (physMem (creditB + ms.mult * (p' - p)) ∗ physMem (ms.mult * (mA0 - p'))) := by
  have hSplit : ms.mult * (mA0 - p) = ms.mult * (p' - p) + ms.mult * (mA0 - p') := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [hSplit, physMem_add (ms.mult * (p' - p)) (ms.mult * (mA0 - p')),
      physMem_add creditB (ms.mult * (p' - p))]
  rw [← sepConj_assoc]
  exact Entails.refl _

/-- **Ghost `peakA` Memory Sync (`bigStep_memSync`)**: lifts `physMem_unlock_entails` directly
    onto `GroundHoldsAt` for candidate `B`'s unary heap whenever `A` advances to `sA'`. -/
public theorem bigStep_memSync {ms : MemScale} {mA0 : Nat} {sA sA' sB : State}
    {hB : GroundHeap} {creditB : Nat} {R : SepProp}
    (mc : MemCoupling ms mA0 sA sB)
    (hHold : GroundHoldsAt sB hB
      (physMem creditB ∗ physMem (ms.mult * (mA0 - mc.peakA)) ∗ R)) :
    let mc' := mc.stepA (sA' := sA')
    GroundHoldsAt sB hB
      (physMem (creditB + ms.mult * (mc'.peakA - mc.peakA)) ∗
       physMem (ms.mult * (mA0 - mc'.peakA)) ∗ R) := by
  intro mc'
  have hge : mc.peakA ≤ mc'.peakA := Nat.le_max_left _ _
  have hle : mc'.peakA ≤ mA0 := mc'.peakA_le
  have hent :
      (physMem creditB ∗ physMem (ms.mult * (mA0 - mc.peakA)) ∗ R) ⊢
      (physMem (creditB + ms.mult * (mc'.peakA - mc.peakA)) ∗
       physMem (ms.mult * (mA0 - mc'.peakA)) ∗ R) := by
    rw [← sepConj_assoc, ← sepConj_assoc]
    exact sepConj_mono_left R (physMem_unlock_entails ms mA0 mc.peakA mc'.peakA creditB hge hle)
  exact GroundHoldsAt.entails hent hHold

/-! ## 6. Trace Monotonicity of `Program.pureMem` & Standard Syscall Bundles -/

private theorem os_advancePC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) :
    s.advancePC.os = s.os := rfl
private theorem os_setPC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) :
    (s.setPC p).os = s.os := rfl
private theorem os_setStatus {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (st : ExecStatus) :
    (s.setStatus st).os = s.os := rfl
private theorem os_setDit {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (d : Bool) :
    (s.setDit d).os = s.os := rfl
private theorem os_setFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (f : BitVec 32) :
    (s.setFpsr f).os = s.os := rfl
private theorem os_orFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (f : BitVec 32) :
    (s.orFpsr f).os = s.os := rfl
private theorem os_setMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) :
    (s.setMem m).os = s.os := rfl
private theorem os_setPState {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : PState) :
    (s.setPState p).os = s.os := rfl
private theorem os_stepExclOracle {OsExt VmExt : Type} (s : CpuState OsExt VmExt) :
    s.stepExclOracle.os = s.os := rfl
private theorem os_writeReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).os = s.os := by
  unfold CpuState.writeReg64; cases r <;> rfl
private theorem os_writeReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).os = s.os := by
  unfold CpuState.writeReg32; exact os_writeReg64 _ _ _
private theorem os_writeReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).os = s.os := by
  unfold CpuState.writeReg
  cases w
  · exact os_writeReg32 _ _ _
  · exact os_writeReg64 _ _ _
private theorem os_writeVReg128 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 r v).os = s.os := rfl
private theorem os_writeVReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : BitVec 5) (v : BitVec 64) :
    (s.writeVReg64 r v).os = s.os := rfl
private theorem os_writeVReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : BitVec 5) (v : BitVec 32) :
    (s.writeVReg32 r v).os = s.os := rfl
private theorem os_simdLoadRegs {OsExt VmExt : Type} [VmMeta VmExt]
    (sz : SimdMemSize) (m : Mem VmExt) (k : Nat) (vt : BitVec 5) (ea : BitVec 64)
    (s : CpuState OsExt VmExt) :
    (simdLoadRegs sz m k vt ea s).os = s.os := by
  induction k generalizing vt ea s with
  | zero => rfl
  | succ n ih => exact ih _ _ _
private theorem os_applySimdResult {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).os = s.os := by
  cases r <;> rfl
private theorem os_applySimdSatResult {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd : BitVec 5) (r : Except String (BitVec 128)) (sat : Option (BitVec 32)) :
    (applySimdSatResult s rd r sat).os = s.os := by
  cases r <;> cases sat <;> rfl

private theorem os_ite {OsExt VmExt : Type} (c : Prop) [Decidable c]
    (a b : CpuState OsExt VmExt) :
    (if c then a else b).os = if c then a.os else b.os := by
  split <;> rfl

private theorem os_writeVReg16 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : BitVec 5) (v : BitVec 16) : (s.writeVReg16 r v).os = s.os := rfl
private theorem os_writeZReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : BitVec 5) (v : BitVec 2048) : (s.writeZReg r v).os = s.os := rfl
private theorem os_writePReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : BitVec 4) (v : BitVec 256) : (s.writePReg r v).os = s.os := rfl
private theorem os_writeFfr {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (v : BitVec 256) : (s.writeFfr v).os = s.os := rfl

private theorem os_execLdN_goRegs {OsExt VmExt : Type} [VmMeta VmExt]
    (zt : BitVec 5) (loadReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (st st' : CpuState OsExt VmExt),
      Sve.execLdN.goRegs zt loadReg rem r st = some st' →
      st'.os = st.os
  | 0, _, _, _, h => by cases h; rfl
  | rem + 1, r, st, st', h => by
    unfold Sve.execLdN.goRegs at h
    split at h
    · cases h
    · exact (os_execLdN_goRegs zt loadReg rem (r + 1) _ st' h).trans rfl

private theorem os_execLd1 {OsExt VmExt : Type} [VmMeta VmExt]
    (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1 kind es msz signed pg zt addr s).os = s.os := by
  cases kind with
  | normal | nonTemporal =>
    unfold Sve.execLd1 Sve.execLd1Normal; dsimp only; repeat (first | rfl | split)
  | firstFault | nonFault => rfl

private theorem os_execSt1 {OsExt VmExt : Type} [VmMeta VmExt]
    (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execSt1 es msz pg zt addr s).os = s.os := by
  unfold Sve.execSt1; dsimp only; split <;> rfl

private theorem os_execLd1rq {OsExt VmExt : Type} [VmMeta VmExt]
    (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1rq es pg zt addr s).os = s.os := by
  unfold Sve.execLd1rq; dsimp only; split <;> rfl

private theorem os_execLdN {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLdN nreg es pg zt addr s).os = s.os := by
  unfold Sve.execLdN; dsimp only
  cases hg : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => rfl
  | some st => exact os_execLdN_goRegs zt _ nreg 0 s st hg

private theorem os_execStN {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execStN nreg es pg zt addr s).os = s.os := by
  unfold Sve.execStN; dsimp only; split <;> rfl

private theorem os_execSveMemOrCtrl? {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s s' : CpuState OsExt VmExt)
    (h : Sve.execMemOrCtrl? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execMemOrCtrl?] at h
    repeat (first
      | (cases h <;> first
          | rfl
          | exact os_execLd1 _ _ _ _ _ _ _ _
          | exact os_execSt1 _ _ _ _ _ _
          | exact os_execLd1rq _ _ _ _ _
          | exact os_execLdN _ _ _ _ _ _
          | exact os_execStN _ _ _ _ _ _
          | (rw [os_advancePC, os_writeZReg])
          | (rw [os_advancePC, os_writeFfr])
          | (simp only [os_advancePC, os_setPState, os_writePReg, os_ite, ite_self]))
      | split at h))

private theorem os_execSveArith? {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s s' : CpuState OsExt VmExt)
    (h : Sve.execArith? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execArith?] at h
    repeat (first
      | (cases h <;> first | rfl | (simp only [os_advancePC, os_writeReg64, os_writeVReg128,
          os_writeZReg, os_writePReg, os_setPState, os_ite, ite_self]))
      | split at h))

private theorem os_execSveFp? {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s s' : CpuState OsExt VmExt)
    (h : Sve.execFp? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execFp?] at h
    repeat (first
      | (cases h <;> first | rfl | (simp only [os_advancePC, os_orFpsr, os_writeVReg16,
          os_writeVReg32, os_writeVReg64, os_writeZReg, os_writePReg]))
      | split at h))

private theorem os_execSveInst {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s : CpuState OsExt VmExt) :
    (execSveInst op s).os = s.os := by
  unfold execSveInst
  cases h1 : Sve.execMemOrCtrl? op s with
  | some s' => exact os_execSveMemOrCtrl? op s s' h1
  | none =>
    cases h2 : Sve.execArith? op s with
    | some s' => exact os_execSveArith? op s s' h2
    | none =>
      cases h3 : Sve.execFp? op s with
      | some s' => exact os_execSveFp? op s s' h3
      | none => rfl

/-- Every non-`SVC #0` AArch64 instruction leaves `s.os` (and thus `s.trace`) completely unchanged. -/
public theorem execInstPure_os {OsExt VmExt : Type} [VmMeta VmExt]
    (inst : Instr) (s : CpuState OsExt VmExt) :
    (execInstPure inst s).os = s.os := by
  cases inst <;>
    simp only [execInstPure, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield,
      execCondCompare, execCondSelect, execDataProc1, execDataProc2, execDataProc3,
      os_advancePC, os_setPC, os_setStatus, os_setDit, os_setFpsr, os_orFpsr,
      os_setMem, os_setPState, os_stepExclOracle, os_writeReg, os_writeReg64,
      os_writeReg32, os_writeVReg128, os_writeVReg64, os_writeVReg32,
      os_simdLoadRegs, os_applySimdResult, os_applySimdSatResult, os_execSveInst, os_ite, ite_self] <;>
    repeat (first | rfl | exact os_applySimdSatResult _ _ _ _ | exact os_applySimdResult _ _ _ | split)

/-- Trace monotonicity for any `Program.pureWithSvc svc` whose `svc` relation extends `s.trace`. -/
public theorem traceMonotone_pureWithSvc {svc : Syscall.SyscallRel}
    (hSvc : ∀ s s', svc s s' → s.trace <+: s'.trace) :
    TraceMonotone (Program.pureWithSvc svc) := by
  intro s s' hStep
  cases hStep with
  | @exec inst _ _ _ =>
      have hos : (execInstPure inst s).os = s.os := execInstPure_os inst s
      show s.os.trace <+: (execInstPure inst s).os.trace
      rw [hos]
      exact List.prefix_refl _
  | exec_svc _ _ hRel =>
      rcases hRel with ⟨sRaw, _, hS, _, rfl⟩
      exact hSvc s sRaw hS
  | halt_unmapped _ _ =>
      exact List.prefix_refl _

/-- `Program.noSyscalls` is trace-monotone. -/
public theorem traceMonotone_noSyscalls : TraceMonotone Program.noSyscalls := by
  apply traceMonotone_pureWithSvc
  intro s s' h
  dsimp only [Syscall.none, Syscall.dispatch, List.find?] at h
  rw [h]
  exact List.prefix_refl _

private theorem traceMonotone_dispatch {table : List (BitVec 64 × Syscall.SyscallRel)}
    (hAll : ∀ p ∈ table, ∀ s s', p.2 s s' → s.trace <+: s'.trace) :
    ∀ s s', Syscall.dispatch table s s' → s.trace <+: s'.trace := by
  intro s s' h
  unfold Syscall.dispatch at h
  cases hFind : table.find? (·.1 == s.readReg64 Reg.x8) with
  | none =>
      rw [hFind] at h; rw [h]; exact List.prefix_refl _
  | some p =>
      rw [hFind] at h; exact hAll p (List.mem_of_find?_eq_some hFind) s s' h

private theorem tracePrefix_ite {os : LinuxOsState} {c : Prop} [Decidable c]
    {a b : AsmCore.SyscallResult}
    (ha : os.trace <+: a.os.trace) (hb : os.trace <+: b.os.trace) :
    os.trace <+: (if c then a else b).os.trace := by
  split <;> assumption

private theorem fsizeExceededResult_trace_eq (mem : Memory) (os : LinuxOsState) :
    (AsmCore.fsizeExceededResult mem os).os.trace = os.trace := by
  unfold AsmCore.fsizeExceededResult; dsimp only
  split
  · rfl
  · split <;> rfl

private theorem execReadCommon_trace_prefix (useOffset : Bool)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execReadCommon abi args mem os useOffset).os.trace := by
  dsimp only [AsmCore.execReadCommon]
  repeat (first
    | exact List.prefix_refl _
    | exact ⟨_, rfl⟩
    | apply tracePrefix_ite
    | (cases os.fs.fds _; dsimp only)
    | (cases os.fs.stdinQueue; dsimp only)
    | (dsimp only [AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap,
        AsmCore.LinuxOsState.setFs, AsmCore.LinuxOsState.appendTrace]; split))

private theorem execRead_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execRead abi args mem os).os.trace :=
  execReadCommon_trace_prefix false abi args mem os

private theorem execWrite_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execWrite abi args mem os).os.trace := by
  unfold AsmCore.execWrite
  dsimp only
  repeat (first
    | exact List.prefix_refl _
    | exact ⟨_, rfl⟩
    | apply tracePrefix_ite
    | (cases os.fs.fds _; dsimp only))
  cases os.rlimits.rlimFsize with
  | none =>
      dsimp only
      repeat (first | exact List.prefix_refl _ | exact ⟨_, rfl⟩ | apply tracePrefix_ite)
  | some lim =>
      dsimp only
      split
      · rename_i res hres
        split at hres
        · cases hres; rw [fsizeExceededResult_trace_eq]; exact List.prefix_refl _
        · cases hres
      · repeat (first | exact List.prefix_refl _ | exact ⟨_, rfl⟩ | apply tracePrefix_ite)

private theorem execIovLoop_trace_prefix
    (step : AsmCore.SyscallHandler)
    (hStep : ∀ abi args mem os, os.trace <+: (step abi args mem os).os.trace)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (acc : Nat) (segs : List (BitVec 64 × BitVec 64)) :
    os.trace <+: (AsmCore.execIovLoop step abi args mem os acc segs).os.trace := by
  induction segs generalizing mem os acc with
  | nil =>
      simp only [AsmCore.execIovLoop, AsmCore.SyscallResult.retVal]
      exact List.prefix_refl _
  | cons seg rest ih =>
      unfold AsmCore.execIovLoop
      have h1 := hStep abi { args with a1 := seg.1, a2 := seg.2 } mem os
      cases hst : (step abi { args with a1 := seg.1, a2 := seg.2 } mem os).status <;>
        simp only [hst]
      · repeat (first | split |
          (simp only [AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap]; exact h1) |
          exact h1.trans (ih _ _ _))
      all_goals exact h1

private theorem readIovecs_error_trace_eq (mem : Memory) (os : LinuxOsState)
    (vec : BitVec 64) (n : Nat) {r : AsmCore.SyscallResult}
    (h : AsmCore.readIovecs mem os vec n = .error r) :
    r.os.trace = os.trace := by
  induction n generalizing vec with
  | zero => simp [AsmCore.readIovecs] at h
  | succ k ih =>
      unfold AsmCore.readIovecs at h
      split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · dsimp only at h
          split at h
          · cases h; rfl
          · cases hRec : AsmCore.readIovecs mem os (vec + 16#64) k with
            | error r' => rw [hRec] at h; cases h; exact ih _ hRec
            | ok _ => rw [hRec] at h; cases h

private theorem execRwvCommon_trace_prefix
    (step : AsmCore.SyscallHandler)
    (hStep : ∀ abi args mem os, os.trace <+: (step abi args mem os).os.trace)
    (isRead : Bool) (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execRwvCommon step isRead abi args mem os).os.trace := by
  unfold AsmCore.execRwvCommon
  cases hst : (step abi { args with a1 := 0#64, a2 := 0#64 } mem os).status <;>
    simp only [hst]
  · repeat (apply tracePrefix_ite; · exact List.prefix_refl _)
    cases hR : AsmCore.readIovecs mem os args.a1 (BitVec.truncate 32 args.a2).toNat with
    | error r =>
        dsimp only
        rw [readIovecs_error_trace_eq mem os _ _ hR]
        exact List.prefix_refl _
    | ok segs =>
        dsimp only
        repeat (apply tracePrefix_ite; · exact List.prefix_refl _)
        apply tracePrefix_ite
        · cases os.rlimits.rlimFsize <;> cases os.fs.fds _ <;> dsimp only
          all_goals try exact execIovLoop_trace_prefix step hStep abi args mem os 0 _
          apply tracePrefix_ite
          · apply tracePrefix_ite
            · rw [fsizeExceededResult_trace_eq]; exact List.prefix_refl _
            · exact execIovLoop_trace_prefix step hStep abi args mem os 0 _
          · exact execIovLoop_trace_prefix step hStep abi args mem os 0 _
        · exact execIovLoop_trace_prefix step hStep abi args mem os 0 _
  all_goals (simp only [AsmCore.SyscallResult.halt]; exact List.prefix_refl _)

/-- `Program.stdioCli` is trace-monotone (`read`, `write`, `readv`, `writev`, `exit`, `exit_group`). -/
public theorem traceMonotone_stdioCli : TraceMonotone Program.stdioCli := by
  apply traceMonotone_pureWithSvc
  apply traceMonotone_dispatch
  intro p hp s s' h
  simp only [Syscall.stdioTable, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h]; exact execRead_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; exact execWrite_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; exact execRwvCommon_trace_prefix AsmCore.execRead execRead_trace_prefix_raw true _ _ _ _
  · rw [h]; exact execRwvCommon_trace_prefix AsmCore.execWrite execWrite_trace_prefix_raw false _ _ _ _
  · rw [h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _

private theorem traceEq_ite {os : LinuxOsState} {c : Prop} [Decidable c]
    {a b : AsmCore.SyscallResult}
    (ha : a.os.trace = os.trace) (hb : b.os.trace = os.trace) :
    (if c then a else b).os.trace = os.trace := by
  split <;> assumption

private theorem osTrace_ite {c : Prop} [Decidable c] (a b : LinuxOsState) :
    (if c then a else b).trace = if c then a.trace else b.trace := by
  split <;> rfl

private theorem applyOpenVerdict_trace_prefix (mem : Memory) (os : LinuxOsState)
    (v : AsmCore.OpenVerdict) :
    os.trace <+: (AsmCore.applyOpenVerdict mem os v).os.trace := by
  cases v with
  | opened _ _ opt =>
      cases opt with
      | none => exact List.prefix_refl _
      | some _ => exact ⟨_, rfl⟩
  | errno _ => exact List.prefix_refl _
  | trap _ => exact List.prefix_refl _

private theorem execOpenat_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execOpenat abi args mem os).os.trace := by
  unfold AsmCore.execOpenat
  dsimp only
  cases AsmCore.checkOpenFlags abi (args.a2.truncate 32) with
  | some v => exact applyOpenVerdict_trace_prefix mem os v
  | none =>
      apply tracePrefix_ite
      · exact List.prefix_refl _
      · cases AsmCore.readCString mem args.a1 with
        | trap _ => exact List.prefix_refl _
        | errno _ =>
            cases os.fs.allocFd <;> exact List.prefix_refl _
        | ok rawPath => exact applyOpenVerdict_trace_prefix mem os _

private theorem execFcntl_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFcntl abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execFcntl; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execIoctl_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execIoctl abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execIoctl; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execClose_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execClose abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execClose; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execLseek_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execLseek abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execLseek; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execPread64_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execPread64 abi args mem os).os.trace :=
  execReadCommon_trace_prefix true abi args mem os

private theorem execFstat_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFstat abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execFstat; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execPpoll_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execPpoll abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execPpoll; dsimp only
  repeat (first | rfl | apply traceEq_ite | (split; try dsimp only))

private theorem execBrk_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execBrk abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execBrk; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execMunmap_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execMunmap abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execMunmap; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execMprotect_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execMprotect abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execMprotect; dsimp only
  repeat (first | rfl | apply traceEq_ite | (split; try dsimp only))

private theorem execMadvise_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execMadvise abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execMadvise; dsimp only
  repeat (first | rfl | apply traceEq_ite | (split; try dsimp only))

private theorem execMmapAt_trace_eq (mem : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (baseMem : Memory)
    (reclaimed oldMapped oldData : Nat) :
    (AsmCore.execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData).os.trace = os.trace := by
  unfold AsmCore.execMmapAt; dsimp only
  repeat (first
    | rfl
    | apply traceEq_ite
    | (simp only [AsmCore.SyscallResult.retVal, AsmCore.LinuxOsState.setPhysMemAvail,
        AsmCore.LinuxOsState.setVmAccounting, AsmCore.LinuxOsState.clearStackRange,
        osTrace_ite, ite_self]))

private theorem rel_ite {c : Prop} [Decidable c] {P Q R : Prop}
    (hp : P → R) (hq : Q → R) : (if c then P else Q) → R := by
  intro h; split at h <;> first | exact hp h | exact hq h

private theorem execMmapRel_trace_eq {s s' : State} (h : execMmapRel s s') :
    s'.trace = s.trace := by
  dsimp only [execMmapRel, AsmCore.execMmapRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; exact execMmapAt_trace_eq _ _ _ _ _ _ _ _ _)
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h))

private theorem applySyscallResult_trace_of_eq {s : State} {r : AsmCore.SyscallResult}
    (h : r.os.trace = s.os.trace) :
    (applySyscallResult s r).os.trace = s.os.trace := by
  cases r <;> exact h

private theorem applySyscallResult_ite_trace {s : State} {c : Bool} {a b : AsmCore.SyscallResult}
    (ha : a.os.trace = s.os.trace) (hb : b.os.trace = s.os.trace) :
    (applySyscallResult s (if c then a else b)).os.trace = s.os.trace := by
  cases c
  · exact applySyscallResult_trace_of_eq hb
  · exact applySyscallResult_trace_of_eq ha

private theorem execMremapRel_trace_eq {s s' : State} (h : execMremapRel s s') :
    s'.trace = s.trace := by
  dsimp only [execMremapRel, AsmCore.execMremapRel] at h
  revert h
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine fun h => Or.elim h (fun h => by rw [h]; rfl) ?_
  refine rel_ite
    (rel_ite (fun h => by rw [h]; rfl)
      (rel_ite (fun h => by rw [h]; rfl)
        (rel_ite (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)))) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine fun h => Or.elim h (fun h => by rw [h]; rfl) ?_
  refine rel_ite
    (rel_ite (fun h => by rw [h]; rfl)
      (rel_ite (fun h => by rw [h]; rfl)
        (rel_ite (fun h => by rw [h]; rfl)
          (rel_ite (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl))))) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  intro h
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩
  · rw [h]
    exact applySyscallResult_ite_trace rfl rfl
  · rw [h]; rfl

private theorem execClockGettimeRel_trace_eq {s s' : State} (h : execClockGettimeRel s s') :
    s'.trace = s.trace := by
  dsimp only [execClockGettimeRel, AsmCore.execClockGettimeRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h))

private theorem execGetrandomRel_trace_eq {s s' : State} (h : execGetrandomRel s s') :
    s'.trace = s.trace := by
  dsimp only [execGetrandomRel, AsmCore.execGetrandomRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h))

private theorem execSchedGetaffinityRel_trace_eq {s s' : State} (h : execSchedGetaffinityRel s s') :
    s'.trace = s.trace := by
  dsimp only [execSchedGetaffinityRel, AsmCore.execSchedGetaffinityRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h))

/-- `Program.pureMem` (the full 32-syscall Linux AArch64 `Syscall.standard` table) is
    trace-monotone. -/
public theorem traceMonotone_pureMem : TraceMonotone Program.pureMem := by
  apply traceMonotone_pureWithSvc
  apply traceMonotone_dispatch
  intro p hp s s' h
  simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
    Syscall.randomTable, Syscall.miscTable, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl |
    rfl |
    rfl | rfl | rfl | rfl | rfl
  -- stdioTable (6)
  · rw [h]; exact execRead_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; exact execWrite_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; exact execRwvCommon_trace_prefix AsmCore.execRead execRead_trace_prefix_raw true _ _ _ _
  · rw [h]; exact execRwvCommon_trace_prefix AsmCore.execWrite execWrite_trace_prefix_raw false _ _ _ _
  · rw [h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _
  -- fileIoOnlyTable (7)
  · rw [h]; change s.os.trace <+: (AsmCore.execFcntl _ _ _ _).os.trace
    rw [execFcntl_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execIoctl _ _ _ _).os.trace
    rw [execIoctl_trace_eq]; exact List.prefix_refl _
  · rw [h]; exact execOpenat_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; change s.os.trace <+: (AsmCore.execClose _ _ _ _).os.trace
    rw [execClose_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execLseek _ _ _ _).os.trace
    rw [execLseek_trace_eq]; exact List.prefix_refl _
  · rw [h]; exact execPread64_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; change s.os.trace <+: (AsmCore.execFstat _ _ _ _).os.trace
    rw [execFstat_trace_eq]; exact List.prefix_refl _
  -- pollTable (1)
  · rw [h]; change s.os.trace <+: (AsmCore.execPpoll _ _ _ _).os.trace
    rw [execPpoll_trace_eq]; exact List.prefix_refl _
  -- allocTable (6)
  · rw [h]; change s.os.trace <+: (AsmCore.execBrk _ _ _ _).os.trace
    rw [execBrk_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execMunmap _ _ _ _).os.trace
    rw [execMunmap_trace_eq]; exact List.prefix_refl _
  · rw [execMremapRel_trace_eq h]; exact List.prefix_refl _
  · rw [execMmapRel_trace_eq h]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execMprotect _ _ _ _).os.trace
    rw [execMprotect_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execMadvise _ _ _ _).os.trace
    rw [execMadvise_trace_eq]; exact List.prefix_refl _
  -- signalsTable (5)
  · rw [h]; unfold execTkill AsmCore.execTkill; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite)
  · rw [h]; unfold execTgkill AsmCore.execTgkill; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite)
  · rw [h]; unfold execSigaltstack AsmCore.execSigaltstack; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite |
      (simp only [AsmCore.SyscallResult.retVal, AsmCore.LinuxOsState.setSigAltStack, osTrace_ite, ite_self];
       exact List.prefix_refl _))
  · rw [h]; unfold execRtSigaction AsmCore.execRtSigaction; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite |
      (simp only [AsmCore.SyscallResult.retVal, AsmCore.LinuxOsState.setSigAction,
        AsmCore.LinuxOsState.setSigPending, osTrace_ite, ite_self];
       exact List.prefix_refl _))
  · rw [h]; unfold execRtSigprocmask AsmCore.execRtSigprocmask; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite |
      (simp only [AsmCore.SyscallResult.retVal,
        AsmCore.LinuxOsState.setSigMask, AsmCore.LinuxOsState.setSigPending, osTrace_ite, ite_self];
       exact List.prefix_refl _))
  -- timeTable (1)
  · rw [execClockGettimeRel_trace_eq h]; exact List.prefix_refl _
  -- randomTable (1)
  · rw [execGetrandomRel_trace_eq h]; exact List.prefix_refl _
  -- miscTable (5)
  · rw [h]; exact List.prefix_refl _
  · rw [h]; unfold execFutex AsmCore.execFutex; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite)
  · rw [execSchedGetaffinityRel_trace_eq h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _

end Equivalence.Proofs
