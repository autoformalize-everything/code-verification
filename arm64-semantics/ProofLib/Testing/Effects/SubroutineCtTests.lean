/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Effects.Theory

/-!
# Metatheory & Concrete Examples for `Specs.Dsl.Ct` (`ProofLib.Testing.Effects.SubroutineCtTests`)

Verifies the subroutine-level constant-time specification vocabulary in `Specs.Dsl.Ct`:
1. **Conditional-branch & real-run soundness**: `condBranchInfo?` and `forcedBranchEffects` agree
   with `execInstPure` and `LeakageModel.stepEffects`, so every `DeclassReaches ... false`
   derivation yields a genuine `ModelStepReaches` derivation with the exact same trace.
2. **Equivalence at empty leakage**: `subroutine_ct_with` is equivalent to
   `subroutine_ct_declass_with` with `leak := fun _ _ => []`.
3. **Functional-correctness projection**: both `subroutine_ct_with` and `subroutine_ct_declass_with`
   (under `EnvModel.ofProgram prog`) imply `subroutine_ok_with`.
4. **Leakage-model & `DitPolicy` monotonicity**: `armFeatDit .selfEnabled` implies
   `armFeatDit .callerEnabled` (composable `DIT` exit obligation) and `classicCt`.
5. **Two-run relational noninterference & self-simulation**: `subroutine_ct_with` and
   `subroutine_ct_declass_with` force equal projected traces on equal `(oracle, cenv, envPub, loc, p)`
   (and equal `leak`), and every real run's trace equals the spliced run on any dummy secret `s₀`.
6. **Disjoint negative-witness soundness**: both `HasTraceDivergence` and `HitsVarTime`
   unconditionally refute `subroutine_ct_with` (and `HitsVarTime` refutes `subroutine_ct_declass_with`).
7. **`EnvModel.linuxAlloc` soundness & non-vacuity**: every `linuxAlloc` step refines
   `Step Program.pureMem`, and `∃ o, AllocOracle.Valid o`.
8. **Full-domain realizability guard**: `FnEncoding.TotalOnSecrets` rejects encodings that hide a
   secret-pinning constraint inside `pre`.
9. **Concrete AArch64 assembly examples**:
   - `ADD X0, X0, X1; RET`: satisfies `ComputesCT (.armFeatDit .callerEnabled) .noSyscalls` and
     `TotalOnSecrets`.
   - `FMOV D0, X1; RET`: satisfies `HasTraceDivergence` under `.armFeatDit .callerEnabled`, and
     satisfies `ComputesCT` under `.armFeatDitPlusFmov .callerEnabled` and `.classicCt`.
   - `SCVTF D0, X1; RET`: satisfies `HitsVarTime` under `.classicCt` (hence fails `ComputesCT`).
   - `CBZ X1, .+4; RET`: satisfies `HasTraceDivergence` (fails strict `ComputesCT`), satisfies
     `ComputesCTDeclass` with a `.branch` cut for `leak _ s := [.bit (s == 0#64)]`, and satisfies
     `ComputesCTDeclass` with a `.value` cut for `leak _ s := [.bytes (bvToLeBytes s 8)]`.
   - `CBNZ X1, .+8; TBZ X1, #0, .+4; RET` (singleton-fiber post-check leak): *fails*
     `ComputesCTDeclass` for `leak _ s := [.bit (s == 0#64)]` across *all* possible `CutMap`s,
     even though the `s == 0` fiber contains only a single secret.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.SubroutineCt

open Arm64 Arm64.Process Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. `EnvModel` Refinement & `AllocOracle` Non-Vacuity -/

/-- An `EnvModel` agrees with `Step envM.prog` on all non-`SVC #0` transitions (including
    `halt_unmapped` and conditional branches). Holds for both `ofProgram` and `linuxAlloc`. -/
def _root_.Specs.Dsl.EnvModel.StandardNonSvc (envM : EnvModel) : Prop :=
  ∀ oracle tr s s',
    envM.prog.fetchMem s.mem s.pc ≠ some (.system false 0#16) →
    (envM.step oracle tr s s' ↔ Step envM.prog s s')

theorem ofProgram_standardNonSvc (prog : Program) :
    (EnvModel.ofProgram prog).StandardNonSvc := by
  intro _ _ _ _ _; rfl

theorem noSyscalls_standardNonSvc : EnvModel.noSyscalls.StandardNonSvc :=
  ofProgram_standardNonSvc Program.noSyscalls

theorem linuxAlloc_standardNonSvc : EnvModel.linuxAlloc.StandardNonSvc := by
  intro oracle tr s s' hnsvc
  simp only [EnvModel.linuxAlloc]
  have hnotAlloc : isAllocSvc Program.pureMem s = false := by
    unfold isAllocSvc
    cases hf : Program.pureMem.fetchMem s.mem s.pc with
    | none => rfl
    | some inst =>
      cases inst with
      | system isBrk imm =>
        cases isBrk with
        | true => rfl
        | false =>
          by_cases himm : imm = 0#16
          · subst himm; exact absurd hf hnsvc
          · simp [himm]
      | _ => rfl
  simp [hnotAlloc]

/-- Every `EnvModel.linuxAlloc` transition is a genuine `Step Program.pureMem` transition. -/
theorem linuxAlloc_step_refines {oracle : AllocOracle} {tr : List Effect} {s s' : State}
    (h : EnvModel.linuxAlloc.step oracle tr s s') :
    Step Program.pureMem s s' :=
  h.1

private theorem allPerm_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.allPerm f addr n = m₂.allPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [Mem.allPerm, hp addr, allPerm_of_perm_eq hp f (addr + 1#64) n]

private theorem countPerm_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countPerm f addr n = m₂.countPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [Mem.countPerm, hp addr, countPerm_of_perm_eq hp f (addr + 1#64) n]

private theorem countDataRw_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (isStack : BitVec 64 → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countDataRw isStack addr n = m₂.countDataRw isStack addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.countDataRw, hp addr, countDataRw_of_perm_eq hp isStack (addr + 1#64) n]

private theorem validMmapAddr_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (vaLim : Nat) (base : BitVec 64) (size : Nat) :
    AsmCore.ValidMmapAddr vaLim m₁ base size ↔ AsmCore.ValidMmapAddr vaLim m₂ base size := by
  simp only [AsmCore.ValidMmapAddr, Mem.canMap, allPerm_of_perm_eq hp]

private def queryMem (q : AllocQuery) : Memory :=
  ⟨fun a => (q.perm a).map fun p => (some (p, { anon := q.isAnon a, lazyFree := false }), 0#8)⟩

private def queryOs (q : AllocQuery) : LinuxOsState :=
  { physMemAvail := q.physMemAvail
    rlimits      := q.rlimits
    totalVm      := q.totalVm
    dataVm       := q.dataVm
    isStackByte  := q.isStackByte }

private theorem queryMem_perm (q : AllocQuery) (a : BitVec 64) :
    (queryMem q).perm a = q.perm a := by
  simp only [queryMem, Mem.perm]
  cases q.perm a <;> rfl

private theorem matches_wrap_apply_ret {s : State} (hrun : s.status = .Running)
    (m : Memory) (os : LinuxOsState) (v : BitVec 64) :
    (AllocOutcome.ret v).Matches (wrapSvcState s (applySyscallResult s (.retVal m os v))) := by
  simp [AllocOutcome.Matches, wrapSvcState, AsmCore.SyscallResult.retVal, CpuState.readReg64,
    RegFile.write, RegFile.read, hrun]

private theorem matches_wrap_apply_oom (s : State) (m : Memory) (os : LinuxOsState) :
    AllocOutcome.oom.Matches (wrapSvcState s (applySyscallResult s (.oom m os))) := by
  simp [AllocOutcome.Matches, wrapSvcState, AsmCore.SyscallResult.oom]

private theorem matches_wrap_apply_trap (s : State) (m : Memory) (os : LinuxOsState) (msg : String) :
    AllocOutcome.trap.Matches (wrapSvcState s (applySyscallResult s (.trap m os msg))) := by
  exact ⟨msg, by simp [wrapSvcState, AsmCore.SyscallResult.trap]⟩

private def pickMmapAtOutcome (os : LinuxOsState) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (reclaimed : Nat := 0) (oldMapped : Nat := 0) (oldData : Nat := 0) : AllocOutcome :=
  if prot == AsmCore.MMAP_PROT_NONE then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
      (decide (oldData < size) && os.rlimitDataExceeded (size - oldData)) then .ret (-AsmCore.ENOMEM)
  else if !decide (size ≤ os.physMemAvail + reclaimed) then .oom
  else .ret base

private theorem matches_execMmapAt {s : State} (hrun : s.status = .Running)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory) (reclaimed oldMapped oldData : Nat) :
    (pickMmapAtOutcome s.os base size prot reclaimed oldMapped oldData).Matches
      (wrapSvcState s (applySyscallResult s
        (AsmCore.execMmapAt s.mem s.os base size prot baseMem reclaimed oldMapped oldData))) := by
  dsimp only [pickMmapAtOutcome, AsmCore.execMmapAt]
  split
  · split <;> exact matches_wrap_apply_ret hrun ..
  · split
    · exact matches_wrap_apply_ret hrun ..
    · split
      · exact matches_wrap_apply_oom ..
      · exact matches_wrap_apply_ret hrun ..

/-- `AllocOracle.Valid` is inhabited (so `EnvModel.linuxAlloc` quantification is never vacuous). -/
theorem linuxAlloc_valid_nonempty : ∃ oracle : AllocOracle, AllocOracle.Valid oracle := by
  let pick : AllocOracle := fun q =>
    if q.nr == SYS_MMAP then
      let m := queryMem q
      let len := q.a1.toNat
      let prot := q.a2
      let flags := q.a3
      let vaLim := arm64Abi.userVaLimit.toNat
      if (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE) ||
          (flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON &&
            flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
            flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
          q.a5 != 0#64 then .trap
      else if len == 0 then .ret (-AsmCore.EINVAL)
      else if flags == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED then
        let addr := q.a0
        let size := AsmCore.pageAlignUp len
        if addr.toNat % AsmCore.PAGE_SIZE != 0 || addr.toNat < AsmCore.MMAP_MIN_ADDR ||
            !decide (addr.toNat + size ≤ vaLim) then .trap
        else if !m.allPerm (fun p => !p.frozen) addr size then .trap
        else
          let oldMapped := m.countPerm (·.mapped) addr size
          let oldData := m.countDataRw q.isStackByte addr size
          let reclaimed := m.countRw addr size
          pickMmapAtOutcome (queryOs q) addr size prot reclaimed oldMapped oldData
      else
        let size := AsmCore.pageAlignUp len
        @dite _ (∃ base, AsmCore.ValidMmapAddr vaLim m base size) (Classical.propDecidable _)
          (fun h =>
            let base := Classical.choose h
            pickMmapAtOutcome (queryOs q) base size prot)
          (fun _ => .oom)
    else
      let oldAddr := arm64Abi.untagAddr q.a0
      let oldLen := q.a1.toNat
      let newLen := q.a2.toNat
      let flags := q.a3
      let vaLim := arm64Abi.userVaLimit.toNat
      if flags != 0#64 && flags != AsmCore.MREMAP_MAYMOVE then .trap
      else if oldAddr.toNat % AsmCore.PAGE_SIZE != 0 || newLen == 0 ||
          !decide (newLen ≤ vaLim) then .ret (-AsmCore.EINVAL)
      else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then .trap
      else .ret (-AsmCore.ENOMEM)
  refine ⟨pick, fun tr s hrun halloc => ?_⟩
  unfold isAllocSvc at halloc
  cases hf : Program.pureMem.fetchMem s.mem s.pc with
  | none => rw [hf] at halloc; cases halloc
  | some inst =>
    rw [hf] at halloc
    cases inst with
    | system isBrk imm =>
      cases isBrk with
      | true => cases halloc
      | false =>
        by_cases himm : imm = 0#16
        · subst himm
          simp only [Bool.or_eq_true, beq_iff_eq] at halloc
          have hperm : ∀ a, (queryMem (AllocQuery.ofState tr s)).perm a = s.mem.perm a :=
            fun a => queryMem_perm _ a
          rcases halloc with hnr | hnr
          · -- SYS_MMAP
            have hdisp : Syscall.standard s = execMmapRel s := by
              funext s'
              simp only [Syscall.standard, Syscall.dispatch, hnr]
              rfl
            suffices ∃ r, AsmCore.execMmapRel arm64Abi (arm64Args s) s.mem s.os
                  (fun x => applySyscallResult s r = applySyscallResult s x) ∧
                (pick (AllocQuery.ofState tr s)).Matches (wrapSvcState s (applySyscallResult s r)) by
              rcases this with ⟨r, hr, hm⟩
              refine ⟨_, .exec_svc hrun hf ⟨applySyscallResult s r, s.sve, ?_, rfl, rfl⟩, hm⟩
              change Syscall.standard s _
              rw [hdisp]
              exact hr
            dsimp only [pick, AsmCore.execMmapRel, arm64Args]
            rw [ite_eq_left (by simp [AllocQuery.ofState, hnr])]
            have hallEq : (queryMem (AllocQuery.ofState tr s)).allPerm (fun p => !p.frozen)
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              allPerm_of_perm_eq hperm _ _ _
            have hcntEq : (queryMem (AllocQuery.ofState tr s)).countRw
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countRw (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countPerm_of_perm_eq hperm _ _ _
            have hmapEq : (queryMem (AllocQuery.ofState tr s)).countPerm (·.mapped)
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countPerm (·.mapped) (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countPerm_of_perm_eq hperm _ _ _
            have hdataEq : (queryMem (AllocQuery.ofState tr s)).countDataRw s.os.isStackByte
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countDataRw s.os.isStackByte (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countDataRw_of_perm_eq hperm _ _ _
            dsimp only [AllocQuery.ofState] at hallEq hcntEq hmapEq hdataEq ⊢
            simp only [hnr, beq_self_eq_true, ↓reduceIte] at hallEq hcntEq hmapEq hdataEq ⊢
            by_cases h1 : ((s.readReg64 Reg.x2 != AsmCore.MMAP_PROT_RW &&
                s.readReg64 Reg.x2 != AsmCore.MMAP_PROT_NONE) ||
                (s.readReg64 Reg.x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON &&
                  s.readReg64 Reg.x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
                  s.readReg64 Reg.x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
                s.readReg64 Reg.x5 != 0#64) = true
            · simp only [h1, ↓reduceIte]
              exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
            · have h1f := Bool.eq_false_iff.mpr h1
              simp only [h1f, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : ((s.readReg64 Reg.x1).toNat == 0) = true
              · simp only [h2, ↓reduceIte]
                exact ⟨_, rfl, matches_wrap_apply_ret hrun ..⟩
              · have h2f := Bool.eq_false_iff.mpr h2
                simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : (s.readReg64 Reg.x3 == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
                · simp only [h3, ↓reduceIte]
                  by_cases h4 : ((s.readReg64 Reg.x0).toNat % AsmCore.PAGE_SIZE != 0 ||
                      (s.readReg64 Reg.x0).toNat < AsmCore.MMAP_MIN_ADDR ||
                      !decide ((s.readReg64 Reg.x0).toNat +
                        AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat ≤
                        (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = true
                  · simp only [h4, ↓reduceIte]
                    refine ⟨_, rfl, ?_⟩
                    have htrap : ∀ {c : Prop} [Decidable c] {e : AllocOutcome} {st : State},
                        c → AllocOutcome.trap.Matches st →
                        (if c then AllocOutcome.trap else e).Matches st := by
                      intro _ _ _ _ hc hm; rwa [ite_eq_left hc]
                    apply htrap
                    · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at h4 ⊢
                      rcases h4 with (h | h) | h
                      · exact .inl (.inl h)
                      · exact .inl (.inr (decide_eq_true (of_decide_eq_true h)))
                      · exact .inr (decide_eq_false (of_decide_eq_false h))
                    · exact matches_wrap_apply_trap ..
                  · have h4f := Bool.eq_false_iff.mpr h4
                    simp only [h4f, Bool.false_eq_true, ↓reduceIte, hallEq, hcntEq, hmapEq, hdataEq]
                    by_cases h5 : (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
                        (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
                    · simp only [h5, ↓reduceIte]
                      refine ⟨_, rfl, ?_⟩
                      split <;> exact matches_wrap_apply_trap ..
                    · have h5f := Bool.eq_false_iff.mpr h5
                      simp only [h5f, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨_, rfl, ?_⟩
                      split
                      · rename_i hc
                        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                          decide_eq_false_iff_not, bne_iff_ne] at h4 hc
                        exfalso; apply h4
                        rcases hc with (h | h) | h
                        · exact .inl (.inl h)
                        · exact .inl (.inr (of_decide_eq_true h))
                        · exact .inr (of_decide_eq_false h)
                      · exact matches_execMmapAt hrun ..
                · have h3f := Bool.eq_false_iff.mpr h3
                  simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                  by_cases hex : ∃ base, AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat
                      (queryMem (AllocQuery.ofState tr s)) base
                      (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)
                  · have hbase := (validMmapAddr_of_perm_eq hperm _ _ _).mp (Classical.choose_spec hex)
                    dsimp only [AllocQuery.ofState] at hex
                    simp only [hex, ↓reduceDIte]
                    exact ⟨_, .inl ⟨_, hbase, rfl⟩, matches_execMmapAt hrun ..⟩
                  · have hnex' : ¬ ∃ base, AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat s.mem
                        base (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) := by
                      rintro ⟨b, hb⟩
                      exact hex ⟨b, (validMmapAddr_of_perm_eq hperm _ _ _).mpr hb⟩
                    dsimp only [AllocQuery.ofState] at hex
                    simp only [hex, ↓reduceDIte]
                    exact ⟨_, .inr ⟨hnex', rfl⟩, matches_wrap_apply_oom ..⟩
          · -- SYS_MREMAP
            have hdisp : Syscall.standard s = execMremapRel s := by
              funext s'
              simp only [Syscall.standard, Syscall.dispatch, hnr]
              rfl
            dsimp only [pick, AllocQuery.ofState]
            rw [ite_eq_right (by simp [hnr, SYS_MREMAP, SYS_MMAP])]
            by_cases h1 : (s.readReg64 Reg.x3 != 0#64 &&
                s.readReg64 Reg.x3 != AsmCore.MREMAP_MAYMOVE) = true
            · simp only [h1, ↓reduceIte]
              refine ⟨_, .exec_svc hrun hf
                ⟨applySyscallResult s (.trap s.mem s.os "unmodeled mremap flags"), s.sve, ?_, rfl, rfl⟩,
                matches_wrap_apply_trap s s.mem s.os _⟩
              change Syscall.standard s _
              rw [hdisp]
              simp only [execMremapRel, AsmCore.execMremapRel, h1, ↓reduceIte]
            · have h1f := Bool.eq_false_iff.mpr h1
              simp only [h1f, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : ((arm64Abi.untagAddr (s.readReg64 Reg.x0)).toNat % AsmCore.PAGE_SIZE != 0 ||
                  (s.readReg64 Reg.x2).toNat == 0 ||
                  !decide ((s.readReg64 Reg.x2).toNat ≤ arm64Abi.userVaLimit.toNat)) = true
              · simp only [h2, ↓reduceIte]
                refine ⟨_, .exec_svc hrun hf
                  ⟨applySyscallResult s (.retVal s.mem s.os (-AsmCore.EINVAL)), s.sve, ?_, rfl, rfl⟩,
                  matches_wrap_apply_ret hrun s.mem s.os _⟩
                change Syscall.standard s _
                rw [hdisp]
                simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2, Bool.false_eq_true,
                  ↓reduceIte]
              · have h2f := Bool.eq_false_iff.mpr h2
                simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : ((s.readReg64 Reg.x1).toNat == 0 ||
                    !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE)) = true
                · simp only [h3, ↓reduceIte]
                  refine ⟨_, .exec_svc hrun hf
                    ⟨applySyscallResult s (.trap s.mem s.os "unmodeled mremap (old_size == 0)"), s.sve, ?_, rfl, rfl⟩,
                    matches_wrap_apply_trap s s.mem s.os _⟩
                  change Syscall.standard s _
                  rw [hdisp]
                  simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2f, h3, Bool.false_eq_true,
                    ↓reduceIte]
                · have h3f := Bool.eq_false_iff.mpr h3
                  simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨_, .exec_svc hrun hf
                    ⟨applySyscallResult s (.retVal s.mem s.os (-AsmCore.ENOMEM)), s.sve, ?_, rfl, rfl⟩,
                    matches_wrap_apply_ret hrun s.mem s.os _⟩
                  change Syscall.standard s _
                  rw [hdisp]
                  simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2f, h3f,
                    Bool.false_eq_true, ↓reduceIte]
                  exact .inl trivial
        · simp [himm] at halloc
    | _ => cases halloc

/-! ## 2. Conditional-Branch Consistency & `DeclassReaches` Soundness -/

/-- `condBranchInfo?` matches `execInstPure` and never matches `SVC #0`. -/
theorem condBranchInfo?_spec {s : State} {inst : Instr} {actual : Bool} {offset : BitVec 64}
    (h : condBranchInfo? s inst = some (actual, offset)) :
    inst ≠ .system false 0#16 ∧
    execInstPure inst s = (if actual then s.setPC (s.pc + offset) else s.advancePC) := by
  cases inst with
  | bCond _ _ | cbz _ _ _ _ | tbz _ _ _ _ _ =>
    simp only [condBranchInfo?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(by intro hc; cases hc), by simp [execInstPure]⟩
  | _ => simp [condBranchInfo?] at h

/-- When `taken` equals the actual branch condition, `forcedBranchEffects` equals
    `LeakageModel.stepEffects` across every `LeakageModel` and every `PSTATE.DIT` value. -/
theorem forcedBranchEffects_eq_stepEffects {model : LeakageModel} {prog : Program}
    {s s' : State} {inst : Instr} {actual : Bool} {offset : BitVec 64}
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hbr : condBranchInfo? s inst = some (actual, offset)) :
    forcedBranchEffects model s s' inst actual = model.stepEffects prog s s' := by
  have hbase : instEffectsBase s s' inst = [Effect.branch actual] ∧
      isDitCovered inst = true ∧ isBitwiseFmovAt prog s = false := by
    cases inst with
    | bCond _ _ | cbz _ _ _ _ | tbz _ _ _ _ _ =>
      simp only [condBranchInfo?, Option.some.injEq, Prod.mk.injEq] at hbr
      rcases hbr with ⟨rfl, rfl⟩
      simp [instEffectsBase, isDitCovered, isBitwiseFmovAt, hfetch]
    | _ => simp [condBranchInfo?] at hbr
  rcases hbase with ⟨hib, hditCov, hnoFmov⟩
  cases model with
  | armFeatDit _ =>
    simp only [forcedBranchEffects, LeakageModel.stepEffects, Arm64.stepEffects, hfetch,
      instEffects, hib, hditCov, Bool.and_true]
    cases s.dit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst [Effect.branch actual] <;> rfl
  | armFeatDitPlusFmov _ =>
    simp only [forcedBranchEffects, LeakageModel.stepEffects, hnoFmov, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Arm64.stepEffects, hfetch, instEffects, hib, hditCov,
      Bool.and_true]
    cases s.dit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst [Effect.branch actual] <;> rfl
  | classicCt =>
    simp only [forcedBranchEffects, LeakageModel.stepEffects, Arm64.stepEffects, hfetch,
      instEffects, hib, hditCov, Bool.and_true]
    cases s.dit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s s' inst [Effect.branch actual] <;>
        simp [List.filter, isNotNonDit, Effect.pc, Effect.branch, Effect.nonDit]
    · simp [List.filter, isNotNonDit, Effect.pc, Effect.branch]

private theorem step_det_of_fetch {prog : Program} {s : State} {inst : Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    {s' : State} (hs : Step prog s s') :
    s' = execInstPure inst s := by
  cases hs with
  | exec _ hf _ => rw [hfetch] at hf; cases hf; rfl
  | exec_svc _ hf _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

/-- Every real (`splice = false`) `DeclassReaches` derivation is a genuine `ModelStepReaches`
    derivation with the exact same accumulated effect trace. -/
theorem modelStepReaches_of_declassReaches_false {model : LeakageModel} {envM : EnvModel}
    (hstd : envM.StandardNonSvc) {oracle : envM.Oracle} {sites : CutMap}
    {done : State → List Effect → Prop} {leaks : List Declass} {s : State} {tr : List Effect}
    (h : DeclassReaches model envM oracle sites false done leaks s tr) :
    ModelStepReaches model envM oracle done s tr := by
  induction h with
  | here hdone => exact .here hdone
  | stepNormal hrun _ hprog _ ih => exact .step hrun hprog ih
  | stepValue hrun _ hact hprog _ ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hact
    rcases hact with ⟨_, rfl⟩
    exact .step hrun hprog ih
  | @stepBranch b rest s tr invert actual inst offset hrun _ hfetch hbr hchk _ ih =>
    have hact : actual = (b != invert) := hchk rfl
    rcases condBranchInfo?_spec hbr with ⟨hnsvc, hexec⟩
    have hfne : envM.prog.fetchMem s.mem s.pc ≠ some (.system false 0#16) := by
      rw [hfetch]; intro hc; cases hc; exact hnsvc rfl
    refine .step hrun ⟨_, (hstd _ _ _ _ hfne).mpr (.exec hrun hfetch hnsvc)⟩ fun s' hs' => ?_
    have hs'_eq := step_det_of_fetch hfetch hnsvc ((hstd _ _ _ _ hfne).mp hs')
    subst hs'_eq
    have heff := forcedBranchEffects_eq_stepEffects (model := model)
      (s' := execInstPure inst s) hfetch hbr
    rw [← hact, ← hexec, heff] at ih
    exact ih

/-- Any `ModelStepReaches` derivation lifts to `DeclassReaches` with empty `sites` and `[]` leaks. -/
theorem declassReaches_nil_of_modelStepReaches {model : LeakageModel} {envM : EnvModel}
    {oracle : envM.Oracle} {splice : Bool} {done : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (h : ModelStepReaches model envM oracle done s tr) :
    DeclassReaches model envM oracle [] splice done [] s tr := by
  induction h with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih => exact .stepNormal hrun rfl hprog ih

/-- `ModelStepReaches` is monotone in its postcondition. -/
theorem modelStepReaches_mono {model : LeakageModel} {envM : EnvModel} {oracle : envM.Oracle}
    {done₁ done₂ : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : ModelStepReaches model envM oracle done₁ s tr)
    (himp : ∀ sf tr', done₁ sf tr' → done₂ sf tr') :
    ModelStepReaches model envM oracle done₂ s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- `SubroutineOutcomeWith` always implies `SubroutineStop`. -/
theorem subroutineStop_of_outcome {α : Type} {abi : AbiPolicy} {spec : Spec α}
    {x : α} {R : SepProp} {s0 sf : State}
    (h : SubroutineOutcomeWith abi spec x R s0 sf) :
    SubroutineStop s0 sf := by
  rcases h with ⟨hret, _, _⟩ | ⟨hpan, _⟩ | ⟨code, hex, _⟩ | ⟨hoom, _⟩
  · exact .inl hret
  · exact .inr (.inl hpan)
  · exact .inr (.inr (.inl ⟨code, hex⟩))
  · exact .inr (.inr (.inr hoom))

/-- Strict `subroutine_ct_with` is equivalent to `subroutine_ct_declass_with` with empty leakage
    `fun _ _ => []`. -/
theorem subroutine_ct_iff_declass_nil {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop} :
    subroutine_ct_with model envM abi codeLoaded entry_pc validLayout spec entryInv ↔
    subroutine_ct_declass_with model envM abi codeLoaded entry_pc validLayout spec
      (fun _ _ => []) entryInv := by
  constructor
  · intro hct
    refine ⟨[], fun oracle hval cenv envPub loc p hloc vs hvs => ?_⟩
    rcases hvs with ⟨_, rfl⟩
    obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := hct oracle hval cenv envPub loc p hloc
    refine ⟨trace, exitEnv, exitStatus, ?_, ?_⟩
    · intro s R st _ hOk hpub hPre
      exact declassReaches_nil_of_modelStepReaches (hrun s R st hOk hpub hPre)
    · intro s₀ R₀ st₀ hOk hpub hPre
      exact declassReaches_nil_of_modelStepReaches
        (modelStepReaches_mono (hrun s₀ R₀ st₀ hOk hpub hPre)
          fun _ _ hd => ⟨subroutineStop_of_outcome hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩)
  · rintro ⟨sites, hdec⟩ oracle hval cenv envPub loc p hloc
    by_cases hne : Nonempty (Sec p)
    · rcases hne with ⟨sWit⟩
      obtain ⟨trace, exitEnv, exitStatus, hreal, _⟩ :=
        hdec oracle hval cenv envPub loc p hloc [] ⟨sWit, rfl⟩
      refine ⟨trace, exitEnv, exitStatus, fun s R s0 hOk hpub hPre => ?_⟩
      exact modelStepReaches_of_declassReaches_false hstd (hreal s R s0 rfl hOk hpub hPre)
    · refine ⟨[], ⟨0#64, false, []⟩, .Running, fun s => (hne ⟨s⟩).elim⟩

/-! ## 3. Functional-Correctness Projection & Model Monotonicity -/

/-- Erase the accumulated trace from `ModelStepReaches` under `EnvModel.ofProgram prog`. -/
theorem stepReaches_of_modelStepReaches {model : LeakageModel} {prog : Program}
    {doneTr : State → List Effect → Prop} {done : State → Prop}
    {s : State} {tr : List Effect}
    (h : ModelStepReaches model (.ofProgram prog) () doneTr s tr)
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    StepReaches prog done s := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Every `subroutine_ct_declass_with` contract under `EnvModel.ofProgram prog` implies the
    functional-correctness Hoare triple `subroutine_ok_with` (when `validLayout` holds). -/
theorem subroutine_ok_with_of_declass {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {prog : Program} {abi : AbiPolicy}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : Spec (Layout × Sigma Sec)} {leak : (p : Pub) → Sec p → List Declass}
    {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model (.ofProgram prog) abi codeLoaded entry_pc
      validLayout spec leak entryInv)
    (hlayout : ∀ sp loc p, validLayout sp loc p) :
    subroutine_ok_with abi prog codeLoaded entry_pc spec
      (fun s0 => entryInv s0 ∧ model.Entry s0) := by
  rcases hct with ⟨_sites, hdec⟩
  intro ⟨loc, ⟨p, s⟩⟩ R s0 haapcs ⟨hinv, hmod⟩ hcode hpre
  obtain ⟨_trace, _exit, _status, hreal, _⟩ :=
    hdec () trivial (CallEnv.ofState s0) () loc p (hlayout _ _ _) (leak p s) ⟨s, rfl⟩
  exact stepReaches_of_modelStepReaches
    (modelStepReaches_of_declassReaches_false (ofProgram_standardNonSvc prog)
      (hreal s R s0 rfl ⟨haapcs, rfl, hmod, hinv, hcode⟩ rfl hpre))
    (fun _ _ hd => hd.1)

/-- `ComputesCT` always bundles `FnEncoding.TotalOnSecrets`. -/
theorem computesCT_implies_totalOnSecrets {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : ComputesCT model envM codeLoaded entry_pc f enc abi entryInv) :
    enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv :=
  hct.1

/-- `ComputesCTDeclass` always bundles `FnEncoding.TotalOnSecrets`. -/
theorem computesCTDeclass_implies_totalOnSecrets {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {leak : (p : Pub) → Sec p → List Declass}
    {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : ComputesCTDeclass model envM codeLoaded entry_pc f leak enc abi entryInv) :
    enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv :=
  hct.1

/-- `ComputesCT` under `EnvModel.ofProgram prog` implies `subroutine_ok_with`. -/
theorem computesCT_implies_subroutine_ok_with {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {prog : Program}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : ComputesCT model (.ofProgram prog) codeLoaded entry_pc f enc abi entryInv)
    (hlayout : ∀ sp loc p, enc.validLayout sp loc p) :
    subroutine_ok_with abi prog codeLoaded entry_pc (enc.toSpec f)
      (fun s0 => entryInv s0 ∧ model.Entry s0) :=
  subroutine_ok_with_of_declass
    ((subroutine_ct_iff_declass_nil (ofProgram_standardNonSvc prog)).mp hct.2) hlayout

private theorem modelStepReaches_armFeatDit_cast {d₁ d₂ : DitPolicy} {envM : EnvModel}
    {oracle : envM.Oracle} {done : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : ModelStepReaches (.armFeatDit d₁) envM oracle done s tr) :
    ModelStepReaches (.armFeatDit d₂) envM oracle done s tr := by
  induction h with
  | here hd => exact .here hd
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- `selfEnabled` subsumes `callerEnabled` (because `DitPolicy.Exit .selfEnabled` preserves an
    active caller `PSTATE.DIT = 1`). -/
theorem subroutine_ct_callerEnabled_of_selfEnabled {Layout Pub : Type} {Sec : Pub → Type}
    {envM : EnvModel} {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (h : subroutine_ct_with (.armFeatDit .selfEnabled) envM abi codeLoaded entry_pc
      validLayout spec entryInv) :
    subroutine_ct_with (.armFeatDit .callerEnabled) envM abi codeLoaded entry_pc
      validLayout spec entryInv := by
  intro oracle hval cenv envPub loc p hloc
  obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := h oracle hval cenv envPub loc p hloc
  refine ⟨trace, exitEnv, exitStatus, fun s R s0 ⟨haapcs, hcenv, hdit, hinv, hcode⟩ hpub hpre => ?_⟩
  exact modelStepReaches_mono
    (modelStepReaches_armFeatDit_cast (hrun s R s0 ⟨haapcs, hcenv, trivial, hinv, hcode⟩ hpub hpre))
    fun sf _ ⟨hout, hst, hexit, htr⟩ =>
      ⟨hout, hst, fun hret => ⟨(hexit hret).1 hdit, (hexit hret).2⟩, htr⟩

private theorem ctTrace?_filter_isNotNonDit :
    ∀ {tr t : List Effect}, ctTrace? tr = some t →
      ctTrace? (tr.filter isNotNonDit) = some (t.filter isNotNonDit)
  | [], t, h => by
    change some [] = some t at h
    cases h; rfl
  | e :: es, t, h => by
    simp only [ctTrace?, List.mapM_cons] at h
    cases he : ctEffect? e with
    | none => rw [he] at h; cases h
    | some e' =>
      cases hes : es.mapM ctEffect? with
      | none => rw [he, hes] at h; cases h
      | some t' =>
        rw [he, hes] at h
        change some (e' :: t') = some t at h
        cases h
        have ih := ctTrace?_filter_isNotNonDit (tr := es) (t := t') hes
        have hkeep : isNotNonDit e' = isNotNonDit e := by
          cases e with
          | varTime => simp [ctEffect?] at he
          | nonDit _ => simp [ctEffect?] at he; subst he; rfl
          | syscall ev =>
            cases ev with
            | write fd data ret =>
              cases data <;> simp [ctEffect?] at he <;> subst he <;> rfl
            | _ => simp [ctEffect?] at he; subst he; rfl
          | _ => simp [ctEffect?] at he; subst he; rfl
        cases hk : isNotNonDit e
        · simp only [List.filter_cons, hk, hkeep, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · simp only [List.filter_cons, hk, hkeep, ↓reduceIte, ctTrace?, List.mapM_cons, he]
          change (do let ys ← ctTrace? (es.filter isNotNonDit); pure (e' :: ys)) =
            some (e' :: t'.filter isNotNonDit)
          rw [ih]; rfl

private theorem modelStepReaches_to_classicCt {dit : DitPolicy} {prog : Program}
    {done : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : ModelStepReaches (.armFeatDit dit) (.ofProgram prog) () done s tr) :
    ModelStepReaches .classicCt (.ofProgram prog) ()
      (fun sf tr' => ∃ trFull, done sf trFull ∧ tr' = trFull.filter isNotNonDit)
      s (tr.filter isNotNonDit) := by
  induction h with
  | here hd => exact .here ⟨_, hd, rfl⟩
  | @step s tr hrun hprog _ ih =>
    refine .step hrun hprog fun s' hs' => ?_
    have hstep : (tr ++ LeakageModel.stepEffects (.armFeatDit dit)
          (EnvModel.ofProgram prog).prog s s').filter isNotNonDit =
        tr.filter isNotNonDit ++
          LeakageModel.stepEffects .classicCt (EnvModel.ofProgram prog).prog s s' := by
      simp [LeakageModel.stepEffects, List.filter_append]
    exact hstep ▸ ih s' hs'

/-- `armFeatDit .selfEnabled` is strictly stronger than `classicCt` (for any `ofProgram`). -/
theorem subroutine_ct_classicCt_of_armFeatDit {Layout Pub : Type} {Sec : Pub → Type}
    {prog : Program} {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (h : subroutine_ct_with (.armFeatDit .selfEnabled) (.ofProgram prog) abi codeLoaded entry_pc
      validLayout spec entryInv) :
    subroutine_ct_with .classicCt (.ofProgram prog) abi codeLoaded entry_pc
      validLayout spec entryInv := by
  intro () _ cenv () loc p hloc
  obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := h () trivial cenv () loc p hloc
  refine ⟨trace.filter isNotNonDit, exitEnv, exitStatus,
    fun s R s0 ⟨haapcs, hcenv, _, hinv, hcode⟩ _ hpre => ?_⟩
  have hcl := modelStepReaches_to_classicCt (hrun s R s0 ⟨haapcs, hcenv, trivial, hinv, hcode⟩ rfl hpre)
  exact modelStepReaches_mono hcl fun sf tr' ⟨trFull, ⟨hout, hst, hexit, htr⟩, hflt⟩ =>
    ⟨hout, hst, fun hret => ⟨trivial, (hexit hret).2⟩, hflt ▸ ctTrace?_filter_isNotNonDit htr⟩

/-! ## 4. First-Stop Agreement, Relational Noninterference, Self-Simulation & Negative Witnesses -/

/-- A `ModelStepReaches` derivation whose postcondition implies `SubroutineStop s0` agrees with any
    first-stop `StepsUntilTrace` ending at a non-executable return address (or non-running stop). -/
theorem modelStepReaches_stepsUntilTrace_done {model : LeakageModel} {envM : EnvModel}
    (hstd : envM.StandardNonSvc) {oracle : envM.Oracle} {s0 s sf : State}
    {done : State → List Effect → Prop} {acc tr : List Effect}
    (hdoneStop : ∀ s' t', done s' t' → SubroutineStop s0 s')
    (huntil : StepsUntilTrace model envM oracle (SubroutineStop s0) acc s sf tr)
    (hnoFetch : Returned s0 sf → envM.prog.fetchMem sf.mem sf.pc = none)
    (hreach : ModelStepReaches model envM oracle done s acc) :
    done sf (acc ++ tr) := by
  induction huntil with
  | @done hist s hstop =>
    rw [List.append_nil]
    cases hreach with
    | here hd => exact hd
    | step hrun _ hnext =>
      rcases hstop with hret | hpan | ⟨code, hex⟩ | hoom
      · have hf := hnoFetch hret
        have hfne : envM.prog.fetchMem s.mem s.pc ≠ some (.system false 0#16) := by
          rw [hf]; intro hc; cases hc
        have hhalt := hnext _ ((hstd _ _ _ _ hfne).mpr (Step.halt_unmapped hrun hf))
        cases hhalt with
        | here hd =>
          have hs := hdoneStop _ _ hd
          rcases hs with ⟨_, _, h⟩ | h | ⟨_, h⟩ | h <;> cases h
        | step hrun' _ _ => simp at hrun'
      · rw [hpan] at hrun; cases hrun
      · rw [hex] at hrun; cases hrun
      · rw [hoom] at hrun; cases hrun
  | step hnot h1 _ ih =>
    cases hreach with
    | here hd => exact absurd (hdoneStop _ _ hd) hnot
    | step _ _ hnext =>
      simpa [List.append_assoc] using ih hnoFetch (hnext _ h1)

/-- Two-run relational noninterference for `subroutine_ct_declass_with`: any two valid first-stop
    runs sharing `(oracle, cenv, envPub, loc, p)` and `leak p s₁ = leak p s₂` emit `ctTraceEquiv`
    traces. -/
theorem subroutine_ct_declass_relational {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {leak : (p : Pub) → Sec p → List Declass} {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model envM abi codeLoaded entry_pc
      validLayout spec leak entryInv)
    {oracle : envM.Oracle} {cenv : CallEnv} {envPub : envM.PubState} {loc : Layout} {p : Pub}
    {s₁ s₂ : Sec p} {R₁ R₂ : SepProp} {st₁ st₂ sf₁ sf₂ : State} {tr₁ tr₂ : List Effect}
    (hval : envM.Valid oracle) (hloc : validLayout cenv.sp loc p)
    (hleak : leak p s₁ = leak p s₂)
    (hOk₁ : CtEntryOk model codeLoaded entry_pc entryInv cenv st₁)
    (hPub₁ : envM.pubState st₁ = envPub)
    (hPre₁ : st₁.mem ⊨ spec.pre (loc, ⟨p, s₁⟩) st₁ ∗ R₁)
    (hOk₂ : CtEntryOk model codeLoaded entry_pc entryInv cenv st₂)
    (hPub₂ : envM.pubState st₂ = envPub)
    (hPre₂ : st₂.mem ⊨ spec.pre (loc, ⟨p, s₂⟩) st₂ ∗ R₂)
    (hU₁ : StepsUntilTrace model envM oracle (SubroutineStop st₁) [] st₁ sf₁ tr₁)
    (hU₂ : StepsUntilTrace model envM oracle (SubroutineStop st₂) [] st₂ sf₂ tr₂)
    (hNF₁ : Returned st₁ sf₁ → envM.prog.fetchMem sf₁.mem sf₁.pc = none)
    (hNF₂ : Returned st₂ sf₂ → envM.prog.fetchMem sf₂.mem sf₂.pc = none) :
    ctTraceEquiv tr₁ tr₂ := by
  rcases hct with ⟨_sites, hdec⟩
  obtain ⟨trace, _exit, _status, hreal, _⟩ :=
    hdec oracle hval cenv envPub loc p hloc (leak p s₁) ⟨s₁, rfl⟩
  have hd₁ := modelStepReaches_stepsUntilTrace_done hstd
    (fun _ _ hd => subroutineStop_of_outcome hd.1) hU₁ hNF₁
    (modelStepReaches_of_declassReaches_false hstd (hreal s₁ R₁ st₁ rfl hOk₁ hPub₁ hPre₁))
  have hd₂ := modelStepReaches_stepsUntilTrace_done hstd
    (fun _ _ hd => subroutineStop_of_outcome hd.1) hU₂ hNF₂
    (modelStepReaches_of_declassReaches_false hstd (hreal s₂ R₂ st₂ hleak.symm hOk₂ hPub₂ hPre₂))
  simp only [List.nil_append] at hd₁ hd₂
  exact ⟨trace, hd₁.2.2.2, hd₂.2.2.2⟩

/-- Self-simulation theorem: `subroutine_ct_declass_with` yields a single static `sites : CutMap`
    such that the projected trace, terminal status, and normal-return `ExitEnv` of any real
    first-stop run on secret `s` are reproduced identically by running the *same* binary from
    *any* dummy secret state `st₀` with `leak p s` spliced in at `sites`. -/
theorem subroutine_ct_declass_self_sim {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {leak : (p : Pub) → Sec p → List Declass} {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model envM abi codeLoaded entry_pc
      validLayout spec leak entryInv) :
    ∃ (sites : CutMap),
      ∀ {oracle cenv envPub loc p} (s s₀ : Sec p) {R R₀ st st₀ sf tr},
        envM.Valid oracle → validLayout cenv.sp loc p →
        CtEntryOk model codeLoaded entry_pc entryInv cenv st →
        envM.pubState st = envPub → (st.mem ⊨ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
        StepsUntilTrace model envM oracle (SubroutineStop st) [] st sf tr →
        (Returned st sf → envM.prog.fetchMem sf.mem sf.pc = none) →
        CtEntryOk model codeLoaded entry_pc entryInv cenv st₀ →
        envM.pubState st₀ = envPub → (st₀.mem ⊨ spec.pre (loc, ⟨p, s₀⟩) st₀ ∗ R₀) →
        ∃ (exitEnv : ExitEnv),
          (Returned st sf → model.Exit st sf ∧ ExitEnv.ofState sf = exitEnv) ∧
          DeclassReaches model envM oracle sites true
            (fun sf₀ tr₀ =>
              SubroutineStop st₀ sf₀ ∧
              sf₀.status = sf.status ∧
              (Returned st₀ sf₀ → model.Exit st₀ sf₀ ∧ ExitEnv.ofState sf₀ = exitEnv) ∧
              ctTrace? tr₀ = ctTrace? tr)
            (leak p s) st₀ [] := by
  rcases hct with ⟨sites, hdec⟩
  refine ⟨sites, fun {oracle cenv envPub loc p} s s₀ {R R₀ st st₀ sf tr}
      hval hloc hOk hPub hPre hU hNF hOk₀ hPub₀ hPre₀ => ?_⟩
  obtain ⟨trace, exitEnv, exitStatus, hreal, hsim⟩ :=
    hdec oracle hval cenv envPub loc p hloc (leak p s) ⟨s, rfl⟩
  have hd := modelStepReaches_stepsUntilTrace_done hstd
    (fun _ _ hd => subroutineStop_of_outcome hd.1) hU hNF
    (modelStepReaches_of_declassReaches_false hstd (hreal s R st rfl hOk hPub hPre))
  simp only [List.nil_append] at hd
  refine ⟨exitEnv, hd.2.2.1, ?_⟩
  rw [hd.2.1, hd.2.2.2]
  exact hsim s₀ R₀ st₀ hOk₀ hPub₀ hPre₀

/-- `HasTraceDivergence` refutes `subroutine_ct_with` (for every `abi` and postcondition). -/
theorem not_subroutine_ct_of_traceDivergence {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (hdiv : HasTraceDivergence model envM codeLoaded entry_pc validLayout
      (fun loc p s => spec.pre (loc, ⟨p, s⟩)) entryInv) :
    ¬ subroutine_ct_with model envM abi codeLoaded entry_pc validLayout spec entryInv := by
  intro hct
  rcases hdiv with ⟨oracle, cenv, envPub, loc, p, s₁, s₂, R₁, R₂, st₁, st₂, sf₁, sf₂,
    tr₁, tr₂, t₁, t₂, hval, hloc, hOk₁, hPub₁, hPre₁, hOk₂, hPub₂, hPre₂,
    hU₁, hU₂, hNF₁, hNF₂, ht₁, ht₂, hne⟩
  have heq := subroutine_ct_declass_relational hstd
    ((subroutine_ct_iff_declass_nil hstd).mp hct)
    hval hloc rfl hOk₁ hPub₁ hPre₁ hOk₂ hPub₂ hPre₂ hU₁ hU₂ hNF₁ hNF₂
  rcases heq with ⟨t, h1, h2⟩
  rw [ht₁, Option.some.injEq] at h1
  rw [ht₂, Option.some.injEq] at h2
  exact hne (h1.trans h2.symm)

/-- `HitsVarTime` refutes `subroutine_ct_declass_with` (and therefore `subroutine_ct_with`) for
    every declassification policy `leak`. -/
theorem not_subroutine_ct_declass_of_hitsVarTime {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {leak : (p : Pub) → Sec p → List Declass} {entryInv : State → Prop}
    (hvt : HitsVarTime model envM codeLoaded entry_pc validLayout
      (fun loc p s => spec.pre (loc, ⟨p, s⟩)) entryInv) :
    ¬ subroutine_ct_declass_with model envM abi codeLoaded entry_pc
        validLayout spec leak entryInv := by
  rintro ⟨_sites, hdec⟩
  rcases hvt with ⟨oracle, cenv, loc, p, s, R, st, sf, tr,
    hval, hloc, hOk, hPre, hU, hNF, hnone⟩
  obtain ⟨trace, _exit, _status, hreal, _⟩ :=
    hdec oracle hval cenv (envM.pubState st) loc p hloc (leak p s) ⟨s, rfl⟩
  have hd := modelStepReaches_stepsUntilTrace_done hstd
    (fun _ _ hd => subroutineStop_of_outcome hd.1) hU hNF
    (modelStepReaches_of_declassReaches_false hstd (hreal s R st rfl hOk rfl hPre))
  simp only [List.nil_append, hnone] at hd
  cases hd.2.2.2

theorem not_subroutine_ct_of_hitsVarTime {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (hvt : HitsVarTime model envM codeLoaded entry_pc validLayout
      (fun loc p s => spec.pre (loc, ⟨p, s⟩)) entryInv) :
    ¬ subroutine_ct_with model envM abi codeLoaded entry_pc validLayout spec entryInv :=
  fun hct => not_subroutine_ct_declass_of_hitsVarTime hstd hvt
    ((subroutine_ct_iff_declass_nil hstd).mp hct)

/-- `FnEncoding.TotalOnSecrets` rejects any encoding whose `pre` excludes even one `s : Sec p`. -/
theorem not_totalOnSecrets_of_excluded_secret {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out} {entryInv : State → Prop}
    (p : Pub) (s : Sec p)
    (hexcl : ∀ loc s0 R, ¬ (s0.mem ⊨ enc.pre loc p s s0 ∗ R)) :
    ¬ enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv := by
  rintro ⟨hex, hall, _⟩
  obtain ⟨sp, loc, hsp, hloc⟩ := hex p
  obtain ⟨_tpidr, _envPub, hs⟩ := hall sp loc p hsp hloc
  have hdit : model.entryDit true := by
    cases model with
    | armFeatDit d | armFeatDitPlusFmov d => cases d <;> trivial
    | classicCt => trivial
  obtain ⟨s0, R, _, _, hpre⟩ := hs 0#64 true [] hdit s
  exact hexcl loc s0 R hpre

/-! ## 5. Little-Endian Byte-Slice Round-Trip -/

theorem bvToLeBytes_length {w : Nat} (v : BitVec w) (n : Nat) :
    (bvToLeBytes v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [bvToLeBytes, ih]

private theorem bvWriteLeBytes_bvToLeBytes_getLsbD {w : Nat} (n : Nat) (old v : BitVec w) (i : Nat)
    (hi : i < w) (hn : i < 8 * n) :
    (bvWriteLeBytes old (bvToLeBytes v n)).getLsbD i = v.getLsbD i := by
  induction n generalizing old v i with
  | zero => omega
  | succ n ih =>
    simp only [bvToLeBytes, bvWriteLeBytes, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · simp only [h8, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
      rw [ih (old >>> 8) (v >>> 8) (i - 8) (by omega) (by omega), BitVec.getLsbD_ushiftRight]
      congr 1; omega

theorem bvWriteLeBytes_bvToLeBytes_64 (old v : BitVec 64) :
    bvWriteLeBytes old (bvToLeBytes v 8) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact bvWriteLeBytes_bvToLeBytes_getLsbD 8 old v i hi hi

/-! ## 6. Helpers for Concrete Raw-Assembly Examples -/

private def mkRxMem (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  ⟨fun a =>
    let off := (a - base).toNat
    match bs[off]? with
    | some b => some (some (Perm.rx, VmMeta.defaultMeta), b)
    | none => none⟩

private theorem mkRxMem_loaded (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length < 2 ^ 64) :
    CodeBytesLoaded base bs (mkRxMem base bs) := by
  intro i hi
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have : base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hget : bs[(base + BitVec.ofNat 64 i - base).toNat]? = some (bs[i]'hi) := by
    rw [hsub, List.getElem?_eq_getElem hi]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mkRxMem, Mem.perm, hget]
  · simp only [mkRxMem, AsmCore.Mem.isLazyFree, hget, VmMeta.defaultMeta]
  · simp only [mkRxMem, Mem.read8, hget]

private theorem mkRxMem_userVa (base : BitVec 64) (bs : List (BitVec 8))
    (hbound : base.toNat + bs.length ≤ USER_VA_LIMIT) :
    UserVaMapped (mkRxMem base bs) := by
  intro a hmap
  simp only [mkRxMem, Mem.perm] at hmap
  cases hget : bs[(a - base).toNat]? with
  | none => rw [hget] at hmap; cases hmap
  | some _ =>
    have hlt : (a - base).toNat < bs.length := by
      by_cases h : (a - base).toNat < bs.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hsub : (a - base).toNat = (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 := by
      simp [BitVec.toNat_sub]
    have hbase : base.toNat < 2 ^ 64 := base.isLt
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega

private theorem sat_pure_sep_emp (m : Memory) {φ : Prop} (hφ : φ) :
    m ⊨ (⌜φ⌝ : SepProp) ∗ emp := by
  refine ⟨Heap.empty, ⟨Heap.empty, Heap.empty, ?_, ?_, ⟨rfl, hφ⟩, rfl⟩, ?_⟩
  · simp [Heap.Disjoint, Heap.empty]
  · simp [Heap.union, Heap.empty]
  · simp [Heap.Matches, Heap.GhostValid, Heap.empty]

private theorem sat_pure_sep_elim {m : Memory} {φ ψ : Prop} {R : SepProp}
    (h : m ⊨ (⌜φ⌝ : SepProp) ∗ R) (hψ : ψ) :
    φ ∧ (m ⊨ (⌜ψ⌝ : SepProp) ∗ R) := by
  rcases h with ⟨hp, ⟨h1, h2, hdisj, heq, ⟨hh1, hφ⟩, hR⟩, hmat⟩
  exact ⟨hφ, hp, ⟨h1, h2, hdisj, heq, ⟨hh1, hψ⟩, hR⟩, hmat⟩

private theorem fetchMem_of_codeBytesLoaded_word {prog : Program} {m : Memory}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hcode : CodeBytesLoaded base bs m)
    (halign : (base + BitVec.ofNat 64 off).toNat % 4 = 0)
    (h0 : off + 3 < bs.length)
    (hw : bs[off + 3]'(by omega) ++ bs[off + 2]'(by omega) ++
          bs[off + 1]'(by omega) ++ bs[off]'(by omega) = w) :
    prog.fetchMem m (base + BitVec.ofNat 64 off) = decode w := by
  have hc0 := hcode off (by omega)
  have hc1 := hcode (off + 1) (by omega)
  have hc2 := hcode (off + 2) (by omega)
  have hc3 := hcode (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha0 : base + BitVec.ofNat 64 off + 0#64 = base + BitVec.ofNat 64 off := BitVec.add_zero _
  have hcan : m.canExec (base + BitVec.ofNat 64 off) 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, ha1,
      show base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hc0.1, hc1.1, hc2.1, hc3.1]
    rfl
  have hread : m.read32 (base + BitVec.ofNat 64 off) = w := by
    simp only [Mem.read32, ha0, ha1, ha2, ha3, hc0.2.2, hc1.2.2, hc2.2.2, hc3.2.2, hw]
  simp only [CpuProgram.fetchMem, halign, ne_eq, not_true_eq_false, ↓reduceIte, hcan,
    Bool.not_true, Bool.false_eq_true, hread]

private theorem calleeSaved_write_x0 (s : State) (v : BitVec 64) :
    CalleeSavedPreserved s (s.writeReg64 .x0 v) := by
  simp [CalleeSavedPreserved, calleeSavedVRegs, CpuState.writeReg64, CpuState.readReg64,
    RegFile.write, RegFile.read]

private theorem calleeSaved_write_v0 (s : State) (v : BitVec 64) :
    CalleeSavedPreserved s (s.writeVReg64 0#5 v) := by
  simp [CalleeSavedPreserved, calleeSavedVRegs, CpuState.writeVReg64, CpuState.writeVReg128,
    CpuState.readReg64, VRegFile.write, VRegFile.read]

private def mkRegState (m : Memory) (cenv : CallEnv) (p s : BitVec 64) : State :=
  ({ pc := 0x1000#64, sp := cenv.sp, tpidrEl0 := cenv.tpidrEl0, dit := cenv.dit,
     exclFails := cenv.exclFails, mem := m, os := {} } : State)
    |>.writeReg64 .x0 p |>.writeReg64 .x1 s |>.writeReg64 Reg.lr cenv.lr

private def defaultCenv : CallEnv :=
  { sp := 0x2000#64, lr := 0xdead0000#64, tpidrEl0 := 0#64, dit := true, exclFails := [] }

private theorem mkRegState_cenv (m : Memory) (cenv : CallEnv) (p s : BitVec 64) :
    CallEnv.ofState (mkRegState m cenv p s) = cenv := by
  cases cenv
  simp [CallEnv.ofState, mkRegState, CpuState.writeReg64, CpuState.readReg64,
    RegFile.write, RegFile.read]

private theorem mkRegState_x0 (m : Memory) (cenv : CallEnv) (p s : BitVec 64) :
    (mkRegState m cenv p s).readReg64 .x0 = p := by
  simp [mkRegState, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]

private theorem mkRegState_x1 (m : Memory) (cenv : CallEnv) (p s : BitVec 64) :
    (mkRegState m cenv p s).readReg64 .x1 = s := by
  simp [mkRegState, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]

/-! ## 7. Concrete Positive & Negative Assembly Examples -/

/-- Register encoding with trivial `Layout := Unit`: public `p` in `X0`, secret `s` in `X1`,
    output `y` in `X0`. -/
def regPairEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  pre  _ p s   s0   := ⌜s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = s⌝
  post _ _ _ y _ sf := ⌜sf.readReg64 .x0 = y⌝

/-- `ADD X0, X0, X1` (`0x8b010000`); `RET` (`0xd65f03c0`). -/
def addRetBytes : List (BitVec 8) :=
  leBytes32 0x8b010000#32 ++ leBytes32 0xd65f03c0#32

/-- Reusable full-domain realizability witness for `regPairEnc` on any code snippet at `0x1000`. -/
private theorem regPairEnc_totalOnSecrets (model : LeakageModel) (bs : List (BitVec 8))
    (hlen : bs.length < 2 ^ 64) (hbound : (0x1000#64 : BitVec 64).toNat + bs.length ≤ USER_VA_LIMIT) :
    regPairEnc.TotalOnSecrets model .noSyscalls (CodeBytesLoaded 0x1000#64 bs) 0x1000#64 := by
  let m := mkRxMem 0x1000#64 bs
  refine ⟨fun _ => ⟨0x2000#64, (), by decide, trivial⟩, ?_, ?_⟩
  · intro sp () p hsp _
    refine ⟨0#64, (), fun lr dit exclFails hdit s =>
      ⟨mkRegState m ⟨sp, lr, 0#64, dit, exclFails⟩ p s, emp, ?_, rfl, ?_⟩⟩
    · refine ⟨⟨rfl, rfl, ?_⟩, mkRegState_cenv m _ p s, hdit,
        ⟨mkRxMem_userVa _ _ hbound, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩⟩,
        mkRxMem_loaded _ _ hlen⟩
      simp [CpuState.spAligned, mkRegState, CpuState.writeReg64, hsp]
    · exact sat_pure_sep_emp _ ⟨mkRegState_x0 m _ p s, mkRegState_x1 m _ p s⟩
  · intro cenv () () p _ _ s0₁ _ ⟨⟨_, _, hsp⟩, hcenv, hdit, _, _⟩ _ _ s₂
    have hsp' : (cenv.sp &&& 0b1111#64) = 0#64 := by
      have : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv
      simpa [CpuState.spAligned, this] using hsp
    have hdit' : model.entryDit cenv.dit := by
      have : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv
      rwa [← this]
    refine ⟨mkRegState m cenv p s₂, emp, ?_, rfl, ?_⟩
    · refine ⟨⟨rfl, rfl, ?_⟩, mkRegState_cenv m cenv p s₂, hdit',
        ⟨mkRxMem_userVa _ _ hbound, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩⟩,
        mkRxMem_loaded _ _ hlen⟩
      simp [CpuState.spAligned, mkRegState, CpuState.writeReg64, hsp']
    · exact sat_pure_sep_emp _ ⟨mkRegState_x0 m cenv p s₂, mkRegState_x1 m cenv p s₂⟩

/-- Full-domain realizability: `regPairEnc` encodes *every* 64-bit secret `s` at every `p`. -/
theorem add_ret_totalOnSecrets :
    regPairEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 addRetBytes) 0x1000#64 :=
  regPairEnc_totalOnSecrets (.armFeatDit .callerEnabled) addRetBytes (by decide) (by decide)

/-- `ADD X0, X0, X1; RET` computes `fun p s => p + s` in strict constant time under
    `LeakageModel.armFeatDit .callerEnabled` and `EnvModel.noSyscalls`. -/
theorem add_ret_computesCT :
    ComputesCT (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 addRetBytes) 0x1000#64
      (fun p s => p + s) regPairEnc := by
  refine ⟨add_ret_totalOnSecrets, ?_⟩
  intro () _ cenv () () p _
  refine ⟨[.pc 0x1000#64, .pc 0x1004#64], ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails⟩, .Running,
    fun s R s0 hOk _ hPre => ?_⟩
  rcases hOk with ⟨⟨hpc, hrun, _hsp⟩, hcenv, hdit, _hinv, hcode⟩
  rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
  have hf0 : Program.noSyscalls.fetchMem s0.mem 0x1000#64 =
      some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0x8b010000#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem s0.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hns0 : Instr.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 ≠
      .system false 0#16 := by intro h; cases h
  have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
  refine .step hrun ⟨_, .exec hrun (hpc ▸ hf0) hns0⟩ fun s1 hs1 => ?_
  have hs1_eq := step_det_of_fetch (hpc ▸ hf0) hns0 hs1; subst hs1_eq
  have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s0
      (execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) s0) =
      [.pc 0x1000#64] := by
    simp [LeakageModel.stepEffects, stepEffects, hpc, hf0, instEffects, instEffectsBase,
      isDitCovered, show s0.dit = true from hdit]
  change ModelStepReaches _ _ _ _ _ ([] ++ _)
  rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff0]
  have hs1_simp :
      execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) s0 =
        (s0.writeReg64 .x0 (p + s)).advancePC := by
    have hadd : (AddWithCarry64 p (shift64 s .LSL 0) false).1 = p + s := by
      simp only [AddWithCarry64, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
        Bool.false_eq_true, ↓reduceIte]
      bv_omega
    simp only [execInstPure, execAddSubShift, shiftVal, evalAddSub, CpuState.readReg,
      CpuState.writeReg, show s0.readReg64 (.gpr 0#5) = p from hx0,
      show s0.readReg64 (.gpr 1#5) = s from hx1, Bool.false_eq_true, ↓reduceIte, hadd]
  rw [hs1_simp]
  have hpc1 : (s0.writeReg64 .x0 (p + s)).advancePC.pc = 0x1004#64 := by
    simp [CpuState.advancePC, CpuState.writeReg64, hpc]
  have hf1' : Program.noSyscalls.fetchMem (s0.writeReg64 .x0 (p + s)).advancePC.mem
      (s0.writeReg64 .x0 (p + s)).advancePC.pc = some (.ret (.gpr 30#5)) := by
    rw [hpc1]; exact hf1
  refine .step hrun ⟨_, .exec hrun hf1' hns1⟩ fun s2 hs2 => ?_
  have hs2_eq := step_det_of_fetch hf1' hns1 hs2; subst hs2_eq
  have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
      (s0.writeReg64 .x0 (p + s)).advancePC
      (execInstPure (.ret (.gpr 30#5)) (s0.writeReg64 .x0 (p + s)).advancePC) =
      [.pc 0x1004#64] := by
    rw [LeakageModel.stepEffects, stepEffects, hf1', hpc1]
    simp [instEffects, instEffectsBase, isDitCovered, CpuState.advancePC, CpuState.writeReg64,
      show s0.dit = true from hdit]
  rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
  refine .here ⟨.inl ⟨?_, ?_, ?_⟩, hrun, fun _ => ⟨hdit, ?_⟩, rfl⟩
  · refine ⟨?_, rfl, hrun⟩
    simp [execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
      CpuState.readReg64, RegFile.write, RegFile.read]
  · exact ⟨⟨rfl, calleeSaved_write_x0 s0 (p + s)⟩, trivial, trivial⟩
  · have hx0' : (execInstPure (.ret (.gpr 30#5))
        (s0.writeReg64 .x0 (p + s)).advancePC).readReg64 .x0 = p + s := by
      simp [execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
        CpuState.readReg64, RegFile.write, RegFile.read]
    exact (sat_pure_sep_elim hPre hx0').2
  · cases hcenv; rfl

/-- `FMOV D0, X1` (`0x9e670020`); `RET` (`0xd65f03c0`). -/
def fmovRetBytes : List (BitVec 8) :=
  leBytes32 0x9e670020#32 ++ leBytes32 0xd65f03c0#32

/-- Under strict `armFeatDit .callerEnabled`, bitwise `FMOV D0, X1` on a secret `X1` exposes `X1`
    via `.nonDit` and therefore satisfies `HasTraceDivergence`. -/
theorem fmov_secret_diverges_strict :
    HasTraceDivergence (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 fmovRetBytes) 0x1000#64
      regPairEnc.validLayout regPairEnc.pre := by
  let m := mkRxMem 0x1000#64 fmovRetBytes
  let st0 := mkRegState m defaultCenv 0#64 0#64
  let st1 := mkRegState m defaultCenv 0#64 1#64
  let i0 := Instr.fmovGprVec true 0b01#2 0b00#2 0b111#3 1#5 0#5
  let i1 := Instr.ret (.gpr 30#5)
  have hload : CodeBytesLoaded 0x1000#64 fmovRetBytes m := mkRxMem_loaded _ _ (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0x9e670020#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  let mid0 := execInstPure i0 st0
  let sf0 := execInstPure i1 mid0
  let mid1 := execInstPure i0 st1
  let sf1 := execInstPure i1 mid1
  have hmid0 : execInstPure i0 st0 = (st0.writeVReg64 0#5 0#64).advancePC := by
    simp [i0, execInstPure, Reg.fromZRBits, st0, mkRegState_x1]
  have hmid1 : execInstPure i0 st1 = (st1.writeVReg64 0#5 1#64).advancePC := by
    simp [i0, execInstPure, Reg.fromZRBits, st1, mkRegState_x1]
  have hU0 : StepsUntilTrace (.armFeatDit .callerEnabled) .noSyscalls ()
      (SubroutineStop st0) [] st0 sf0 _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (.exec rfl hf0 (by decide))
      (.step (by rw [hmid0]; rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | cases h | exact absurd h (by decide))
        (.exec (by rw [hmid0]; rfl) (by rw [hmid0]; exact hf1) (by decide))
        (.done (.inl ⟨by decide, by decide, by decide⟩)))
  have hU1 : StepsUntilTrace (.armFeatDit .callerEnabled) .noSyscalls ()
      (SubroutineStop st1) [] st1 sf1 _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (.exec rfl hf0 (by decide))
      (.step (by rw [hmid1]; rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | cases h | exact absurd h (by decide))
        (.exec (by rw [hmid1]; rfl) (by rw [hmid1]; exact hf1) (by decide))
        (.done (.inl ⟨by decide, by decide, by decide⟩)))
  refine ⟨(), defaultCenv, (), (), 0#64, 0#64, 1#64, emp, emp, st0, st1, sf0, sf1, _, _,
    [.pc 0x1000#64, .nonDit [0#64], .pc 0x1004#64],
    [.pc 0x1000#64, .nonDit [1#64], .pc 0x1004#64],
    trivial, trivial,
    ⟨⟨rfl, rfl, by decide⟩, mkRegState_cenv .., rfl,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩⟩, hload⟩,
    rfl, sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    ⟨⟨rfl, rfl, by decide⟩, mkRegState_cenv .., rfl,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩⟩, hload⟩,
    rfl, sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    hU0, hU1,
    fun _ => by
      change Program.noSyscalls.fetchMem sf0.mem sf0.pc = none
      have hmem : sf0.mem = m := by simp [sf0, mid0, i1, hmid0, execInstPure, CpuState.setPC,
        CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, st0, mkRegState,
        CpuState.writeReg64]
      rw [hmem, show sf0.pc = 0xdead0000#64 by decide]; exact hnoLr,
    fun _ => by
      change Program.noSyscalls.fetchMem sf1.mem sf1.pc = none
      have hmem : sf1.mem = m := by simp [sf1, mid1, i1, hmid1, execInstPure, CpuState.setPC,
        CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, st1, mkRegState,
        CpuState.writeReg64]
      rw [hmem, show sf1.pc = 0xdead0000#64 by decide]; exact hnoLr,
    by decide +kernel, by decide +kernel, by decide⟩

/-- Under `armFeatDitPlusFmov .callerEnabled`, `FMOV D0, X1; RET` satisfies `ComputesCT`. -/
theorem fmov_secret_computesCT_plusFmov :
    ComputesCT (.armFeatDitPlusFmov .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 fmovRetBytes) 0x1000#64
      (fun p _ => p) regPairEnc := by
  refine ⟨regPairEnc_totalOnSecrets (.armFeatDitPlusFmov .callerEnabled) fmovRetBytes
    (by decide) (by decide), ?_⟩
  intro () _ cenv () () p _
  refine ⟨[.pc 0x1000#64, .pc 0x1004#64], ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails⟩, .Running,
    fun s R s0 hOk _ hPre => ?_⟩
  rcases hOk with ⟨⟨hpc, hrun, _hsp⟩, hcenv, hdit, _hinv, hcode⟩
  rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
  let i0 := Instr.fmovGprVec true 0b01#2 0b00#2 0b111#3 1#5 0#5
  have hf0 : Program.noSyscalls.fetchMem s0.mem 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0x9e670020#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem s0.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hns0 : i0 ≠ .system false 0#16 := by decide
  have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
  refine .step hrun ⟨_, .exec hrun (hpc ▸ hf0) hns0⟩ fun s1 hs1 => ?_
  have hs1_eq := step_det_of_fetch (hpc ▸ hf0) hns0 hs1; subst hs1_eq
  have heff0 : LeakageModel.stepEffects (.armFeatDitPlusFmov .callerEnabled) Program.noSyscalls s0
      (execInstPure i0 s0) = [.pc 0x1000#64] := by
    simp [LeakageModel.stepEffects, isBitwiseFmovAt, stepEffects, hpc, hf0, i0,
      fmovGprVecIsBitwise, instEffects, instEffectsBase, isDitCovered, nonDitDataVals,
      show s0.dit = true from hdit, List.filter, isNotNonDit, Effect.pc, Effect.nonDit]
  rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff0]
  have hs1_simp : execInstPure i0 s0 = (s0.writeVReg64 0#5 s).advancePC := by
    simp [i0, execInstPure, Reg.fromZRBits, show s0.readReg64 (.gpr 1#5) = s from hx1]
  rw [hs1_simp]
  have hpc1 : (s0.writeVReg64 0#5 s).advancePC.pc = 0x1004#64 := by
    simp [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hpc]
  have hf1' : Program.noSyscalls.fetchMem (s0.writeVReg64 0#5 s).advancePC.mem
      (s0.writeVReg64 0#5 s).advancePC.pc = some (.ret (.gpr 30#5)) := by
    rw [hpc1]; exact hf1
  refine .step hrun ⟨_, .exec hrun hf1' hns1⟩ fun s2 hs2 => ?_
  have hs2_eq := step_det_of_fetch hf1' hns1 hs2; subst hs2_eq
  have heff1 : LeakageModel.stepEffects (.armFeatDitPlusFmov .callerEnabled) Program.noSyscalls
      (s0.writeVReg64 0#5 s).advancePC
      (execInstPure (.ret (.gpr 30#5)) (s0.writeVReg64 0#5 s).advancePC) =
      [.pc 0x1004#64] := by
    rw [LeakageModel.stepEffects, isBitwiseFmovAt, stepEffects, hf1', hpc1]
    simp [instEffects, instEffectsBase, isDitCovered, CpuState.advancePC, CpuState.writeVReg64,
      CpuState.writeVReg128, show s0.dit = true from hdit]
  rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
  refine .here ⟨.inl ⟨?_, ?_, ?_⟩, hrun, fun _ => ⟨hdit, ?_⟩, rfl⟩
  · refine ⟨?_, rfl, hrun⟩
    simp [execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeVReg64,
      CpuState.writeVReg128, CpuState.readReg64]
  · exact ⟨⟨rfl, calleeSaved_write_v0 s0 s⟩, trivial, trivial⟩
  · exact (sat_pure_sep_elim hPre hx0).2
  · cases hcenv; rfl

/-- `SCVTF D0, X1` (`0x9e620020`); `RET` (`0xd65f03c0`). -/
def scvtfRetBytes : List (BitVec 8) :=
  leBytes32 0x9e620020#32 ++ leBytes32 0xd65f03c0#32

/-- FP conversion `SCVTF D0, X1; RET` triggers `HitsVarTime` even under `classicCt`. -/
theorem scvtf_hitsVarTime :
    HitsVarTime .classicCt .noSyscalls
      (CodeBytesLoaded 0x1000#64 scvtfRetBytes) 0x1000#64
      regPairEnc.validLayout regPairEnc.pre := by
  let m := mkRxMem 0x1000#64 scvtfRetBytes
  let st := mkRegState m defaultCenv 0#64 0#64
  let i0 := Instr.fmovGprVec true 0b01#2 0b00#2 0b010#3 1#5 0#5
  let i1 := Instr.ret (.gpr 30#5)
  have hload : CodeBytesLoaded 0x1000#64 scvtfRetBytes m := mkRxMem_loaded _ _ (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0x9e620020#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  let mid := execInstPure i0 st
  let sf := execInstPure i1 mid
  have hmid_pc : mid.pc = 0x1004#64 := by decide +kernel
  have hmid_run : mid.status = .Running := by decide +kernel
  have hmid_mem : mid.mem = m := by rfl
  have hU : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop st) [] st sf _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (.exec rfl hf0 (by decide))
      (.step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | (rw [hmid_run] at h; cases h) | (rw [hmid_pc] at h; exact absurd h (by decide)))
        (.exec hmid_run (by rw [hmid_mem, hmid_pc]; exact hf1) (by decide))
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  refine ⟨(), defaultCenv, (), 0#64, 0#64, emp, st, sf, _,
    trivial, trivial,
    ⟨⟨rfl, rfl, by decide⟩, mkRegState_cenv .., trivial,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩⟩, hload⟩,
    sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    hU,
    fun _ => by
      change Program.noSyscalls.fetchMem sf.mem sf.pc = none
      have hsf_mem : sf.mem = m := rfl
      rw [hsf_mem, show sf.pc = 0xdead0000#64 by decide +kernel]; exact hnoLr,
    by decide +kernel⟩

/-- `CBZ X1, .+4` (`0xb4000021`); `RET` (`0xd65f03c0`). Both branches land on `0x1004` (`RET`). -/
def cbzRetBytes : List (BitVec 8) :=
  leBytes32 0xb4000021#32 ++ leBytes32 0xd65f03c0#32

/-- `CBZ X1, .+4; RET` diverges on `s₁ = 0` vs `s₂ = 1` via `Effect.branch` even though both runs
    visit the exact same PCs `[0x1000, 0x1004]`. -/
theorem cbz_fallthrough_hasTraceDivergence :
    HasTraceDivergence (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 cbzRetBytes) 0x1000#64
      regPairEnc.validLayout regPairEnc.pre := by
  let m := mkRxMem 0x1000#64 cbzRetBytes
  let st0 := mkRegState m defaultCenv 0#64 0#64
  let st1 := mkRegState m defaultCenv 0#64 1#64
  let i0 := Instr.cbz .W64 false (.gpr 1#5) 4#64
  let i1 := Instr.ret (.gpr 30#5)
  let mid0 := execInstPure i0 st0
  let sf0 := execInstPure i1 mid0
  let mid1 := execInstPure i0 st1
  let sf1 := execInstPure i1 mid1
  have hload : CodeBytesLoaded 0x1000#64 cbzRetBytes m := mkRxMem_loaded _ _ (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0xb4000021#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  have hmid0 : execInstPure i0 st0 = st0.setPC 0x1004#64 := by
    simp [i0, execInstPure, CpuState.readReg, st0, mkRegState, CpuState.writeReg64,
      CpuState.readReg64, RegFile.write, RegFile.read]
  have hmid1 : execInstPure i0 st1 = st1.advancePC := by
    simp [i0, execInstPure, CpuState.readReg, st1, mkRegState_x1]
  have hU0 : StepsUntilTrace (.armFeatDit .callerEnabled) .noSyscalls ()
      (SubroutineStop st0) [] st0 sf0 _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (.exec rfl hf0 (by decide))
      (.step (by rw [hmid0]; rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | cases h | exact absurd h (by decide))
        (.exec (by rw [hmid0]; rfl) (by rw [hmid0]; exact hf1) (by decide))
        (.done (.inl ⟨by decide, by decide, by decide⟩)))
  have hU1 : StepsUntilTrace (.armFeatDit .callerEnabled) .noSyscalls ()
      (SubroutineStop st1) [] st1 sf1 _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (.exec rfl hf0 (by decide))
      (.step (by rw [hmid1]; rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | cases h | exact absurd h (by decide))
        (.exec (by rw [hmid1]; rfl) (by rw [hmid1]; exact hf1) (by decide))
        (.done (.inl ⟨by decide, by decide, by decide⟩)))
  refine ⟨(), defaultCenv, (), (), 0#64, 0#64, 1#64, emp, emp, st0, st1, sf0, sf1, _, _,
    [.pc 0x1000#64, .branch true, .pc 0x1004#64],
    [.pc 0x1000#64, .branch false, .pc 0x1004#64],
    trivial, trivial,
    ⟨⟨rfl, rfl, by decide⟩, mkRegState_cenv .., rfl,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩⟩, hload⟩,
    rfl, sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    ⟨⟨rfl, rfl, by decide⟩, mkRegState_cenv .., rfl,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩⟩, hload⟩,
    rfl, sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    hU0, hU1,
    fun _ => by
      change Program.noSyscalls.fetchMem sf0.mem sf0.pc = none
      have hmem : sf0.mem = m := by simp [sf0, mid0, i1, hmid0, execInstPure, CpuState.setPC, st0,
        mkRegState, CpuState.writeReg64]
      rw [hmem, show sf0.pc = 0xdead0000#64 by decide]; exact hnoLr,
    fun _ => by
      change Program.noSyscalls.fetchMem sf1.mem sf1.pc = none
      have hmem : sf1.mem = m := by simp [sf1, mid1, i1, hmid1, execInstPure, CpuState.setPC,
        CpuState.advancePC, st1, mkRegState, CpuState.writeReg64]
      rw [hmem, show sf1.pc = 0xdead0000#64 by decide]; exact hnoLr,
    by decide +kernel, by decide +kernel, by decide⟩

theorem cbz_fallthrough_not_computesCT (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCT (.armFeatDit .callerEnabled) .noSyscalls
        (CodeBytesLoaded 0x1000#64 cbzRetBytes) 0x1000#64 f regPairEnc :=
  fun hct => not_subroutine_ct_of_traceDivergence noSyscalls_standardNonSvc
    cbz_fallthrough_hasTraceDivergence hct.2

/-- Positive `.branch` cut: `CBZ X1, .+4; RET` satisfies `ComputesCTDeclass` when declassifying
    the single bit `s == 0#64` at static breakpoint `[(0x1000#64, .branch false)]`. -/
theorem cbz_fallthrough_computesCTDeclass_branch :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 cbzRetBytes) 0x1000#64
      (fun p _ => p) (fun _ s => [.bit (s == 0#64)]) regPairEnc := by
  refine ⟨regPairEnc_totalOnSecrets (.armFeatDit .callerEnabled) cbzRetBytes
    (by decide) (by decide), [(0x1000#64, .branch false)], fun () _ cenv () () p _ vs hvs => ?_⟩
  rcases hvs with ⟨sWit, rfl⟩
  let b := sWit == 0#64
  refine ⟨[.pc 0x1000#64, .branch b, .pc 0x1004#64],
    ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails⟩, .Running, ?_, ?_⟩
  · -- Real run (`splice = false`)
    intro s R st hleak hOk _ hPre
    have hb : (s == 0#64) = b := by simpa [b] using hleak
    rcases hOk with ⟨⟨hpc, hrun, _hsp⟩, hcenv, hdit, _hinv, hcode⟩
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
    have hf0 : Program.noSyscalls.fetchMem st.mem 0x1000#64 =
        some (.cbz .W64 false (.gpr 1#5) 4#64) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xb4000021#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    refine .stepBranch (invert := false) (actual := s == 0#64) (offset := 4#64) hrun
      (by simp [CutMap.lookup, hpc]) (hpc ▸ hf0)
      (by simp [condBranchInfo?, CpuState.readReg, show st.readReg64 (.gpr 1#5) = s from hx1])
      (fun _ => by simp [hb, b]) ?_
    dsimp only []
    have hnext_eq : (if (b != false) = true then st.setPC (st.pc + 4#64) else st.advancePC) =
        st.setPC 0x1004#64 := by
      cases b <;> simp [CpuState.setPC, CpuState.advancePC, hpc]
    have hfe : forcedBranchEffects (.armFeatDit .callerEnabled) st (st.setPC 0x1004#64)
        (.cbz .W64 false (.gpr 1#5) 4#64) (b != false) = [.pc 0x1000#64, .branch b] := by
      simp [forcedBranchEffects, hpc, show st.dit = true from hdit, b]
    rw [hnext_eq, hfe]
    have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
    refine .stepNormal hrun (by simp [CutMap.lookup, CpuState.setPC])
      ⟨_, .exec hrun hf1 hns1⟩ fun s2 hs2 => ?_
    have hs2_eq := step_det_of_fetch hf1 hns1 hs2; subst hs2_eq
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
        (st.setPC 0x1004#64) (execInstPure (.ret (.gpr 30#5)) (st.setPC 0x1004#64)) =
        [.pc 0x1004#64] := by
      simp [LeakageModel.stepEffects, stepEffects, CpuState.setPC, hf1, instEffects,
        instEffectsBase, isDitCovered, show st.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
    refine .here ⟨.inl ⟨⟨rfl, rfl, hrun⟩, ⟨⟨rfl, ?_⟩, trivial, trivial⟩, ?_⟩, hrun,
      fun _ => ⟨hdit, by cases hcenv; rfl⟩, rfl⟩
    · simp [CalleeSavedPreserved, calleeSavedVRegs, execInstPure, CpuState.setPC,
        CpuState.readReg64]
    · exact (sat_pure_sep_elim hPre hx0).2
  · -- Spliced dummy run (`splice = true`) for ANY `s₀ : BitVec 64`
    intro s₀ R₀ st₀ hOk _ _hPre
    rcases hOk with ⟨⟨hpc, hrun, _hsp⟩, hcenv, hdit, _hinv, hcode⟩
    have hf0 : Program.noSyscalls.fetchMem st₀.mem 0x1000#64 =
        some (.cbz .W64 false (.gpr 1#5) 4#64) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xb4000021#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem st₀.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    refine .stepBranch (invert := false) (actual := st₀.readReg64 (.gpr 1#5) == 0#64)
      (offset := 4#64) hrun
      (by simp [CutMap.lookup, hpc]) (hpc ▸ hf0)
      (by simp [condBranchInfo?, CpuState.readReg]) (fun h => by cases h) ?_
    dsimp only []
    have hnext_eq : (if (b != false) = true then st₀.setPC (st₀.pc + 4#64) else st₀.advancePC) =
        st₀.setPC 0x1004#64 := by
      cases b <;> simp [CpuState.setPC, CpuState.advancePC, hpc]
    have hfe : forcedBranchEffects (.armFeatDit .callerEnabled) st₀ (st₀.setPC 0x1004#64)
        (.cbz .W64 false (.gpr 1#5) 4#64) (b != false) = [.pc 0x1000#64, .branch b] := by
      simp [forcedBranchEffects, hpc, show st₀.dit = true from hdit, b]
    rw [hnext_eq, hfe]
    have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
    refine .stepNormal hrun (by simp [CutMap.lookup, CpuState.setPC])
      ⟨_, .exec hrun hf1 hns1⟩ fun s2 hs2 => ?_
    have hs2_eq := step_det_of_fetch hf1 hns1 hs2; subst hs2_eq
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
        (st₀.setPC 0x1004#64) (execInstPure (.ret (.gpr 30#5)) (st₀.setPC 0x1004#64)) =
        [.pc 0x1004#64] := by
      simp [LeakageModel.stepEffects, stepEffects, CpuState.setPC, hf1, instEffects,
        instEffectsBase, isDitCovered, show st₀.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
    exact .here ⟨.inl ⟨rfl, rfl, hrun⟩, hrun, fun _ => ⟨hdit, by cases hcenv; rfl⟩, rfl⟩

/-- Positive `.value` cut: `CBZ X1, .+4; RET` also satisfies `ComputesCTDeclass` when splicing the
    8 little-endian bytes of `X1` directly via `CutTarget.value [⟨0, 8, .gpr 1#5⟩]`. -/
theorem cbz_fallthrough_computesCTDeclass_value :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 cbzRetBytes) 0x1000#64
      (fun p _ => p) (fun _ s => [.bytes (bvToLeBytes s 8)]) regPairEnc := by
  refine ⟨regPairEnc_totalOnSecrets (.armFeatDit .callerEnabled) cbzRetBytes
    (by decide) (by decide), [(0x1000#64, .value [⟨0, 8, .gpr 1#5⟩])],
    fun () _ cenv () () p _ vs hvs => ?_⟩
  rcases hvs with ⟨sWit, rfl⟩
  refine ⟨[.pc 0x1000#64, .branch (sWit == 0#64), .pc 0x1004#64],
    ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails⟩, .Running, ?_, ?_⟩
  · intro s R st hleak hOk _ hPre
    have hbs : bvToLeBytes s 8 = bvToLeBytes sWit 8 := by simpa using hleak
    have hseq : s = sWit := by
      have h1 := bvWriteLeBytes_bvToLeBytes_64 0#64 s
      have h2 := bvWriteLeBytes_bvToLeBytes_64 0#64 sWit
      rw [hbs, h2] at h1; exact h1.symm
    subst hseq
    rcases hOk with ⟨⟨hpc, hrun, _hsp⟩, hcenv, hdit, _hinv, hcode⟩
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
    have hf0 : Program.noSyscalls.fetchMem st.mem 0x1000#64 =
        some (.cbz .W64 false (.gpr 1#5) 4#64) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xb4000021#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hns0 : Instr.cbz .W64 false (.gpr 1#5) 4#64 ≠ .system false 0#16 := by intro h; cases h
    have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
    have hchk : checkCopies st [⟨0, 8, .gpr 1#5⟩] (bvToLeBytes s 8) = true := by
      simp [checkCopies, ByteLoc.read?, bvToLeBytes_length,
        show st.readReg64 (.gpr 1#5) = s from hx1, List.take_of_length_le]
    refine .stepValue hrun (by simp [CutMap.lookup, hpc]) ⟨hchk, rfl⟩
      ⟨_, .exec hrun (hpc ▸ hf0) hns0⟩ fun s1 hs1 => ?_
    have hs1_eq := step_det_of_fetch (hpc ▸ hf0) hns0 hs1; subst hs1_eq
    have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls st
        (execInstPure (.cbz .W64 false (.gpr 1#5) 4#64) st) =
        [.pc 0x1000#64, .branch (s == 0#64)] := by
      simp [LeakageModel.stepEffects, stepEffects, hpc, hf0, instEffects, instEffectsBase,
        isDitCovered, CpuState.readReg, show st.readReg64 (.gpr 1#5) = s from hx1,
        show st.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff0]
    have hs1_simp : execInstPure (.cbz .W64 false (.gpr 1#5) 4#64) st = st.setPC 0x1004#64 := by
      simp only [execInstPure, CpuState.readReg, show st.readReg64 (.gpr 1#5) = s from hx1,
        Bool.false_eq_true, ↓reduceIte]
      cases s == 0#64 <;> simp [CpuState.setPC, CpuState.advancePC, hpc]
    rw [hs1_simp]
    refine .stepNormal hrun (by simp [CutMap.lookup, CpuState.setPC])
      ⟨_, .exec hrun hf1 hns1⟩ fun s2 hs2 => ?_
    have hs2_eq := step_det_of_fetch hf1 hns1 hs2; subst hs2_eq
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
        (st.setPC 0x1004#64) (execInstPure (.ret (.gpr 30#5)) (st.setPC 0x1004#64)) =
        [.pc 0x1004#64] := by
      simp [LeakageModel.stepEffects, stepEffects, CpuState.setPC, hf1, instEffects,
        instEffectsBase, isDitCovered, show st.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
    refine .here ⟨.inl ⟨⟨rfl, rfl, hrun⟩, ⟨⟨rfl, ?_⟩, trivial, trivial⟩, ?_⟩, hrun,
      fun _ => ⟨hdit, by cases hcenv; rfl⟩, rfl⟩
    · simp [CalleeSavedPreserved, calleeSavedVRegs, execInstPure, CpuState.setPC,
        CpuState.readReg64]
    · exact (sat_pure_sep_elim hPre hx0).2
  · intro s₀ R₀ st₀ hOk _ _hPre
    rcases hOk with ⟨⟨hpc, hrun, _hsp⟩, hcenv, hdit, _hinv, hcode⟩
    let sCut := st₀.writeReg64 (.gpr 1#5) sWit
    have hspl : spliceCopies? st₀ [⟨0, 8, .gpr 1#5⟩] (bvToLeBytes sWit 8) = some sCut := by
      simp [spliceCopies?, ByteLoc.writeAt?, bvToLeBytes_length, List.take_of_length_le,
        bvWriteLeBytes_bvToLeBytes_64, sCut]
    have hf0 : Program.noSyscalls.fetchMem sCut.mem 0x1000#64 =
        some (.cbz .W64 false (.gpr 1#5) 4#64) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xb4000021#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem sCut.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hns0 : Instr.cbz .W64 false (.gpr 1#5) 4#64 ≠ .system false 0#16 := by intro h; cases h
    have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
    have hpcCut : sCut.pc = 0x1000#64 := hpc
    have hx1Cut : sCut.readReg64 (.gpr 1#5) = sWit := by
      simp [sCut, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
    refine .stepValue hrun (by simp [CutMap.lookup, hpc]) hspl
      ⟨_, .exec hrun (hpcCut ▸ hf0) hns0⟩ fun s1 hs1 => ?_
    have hs1_eq := step_det_of_fetch (hpcCut ▸ hf0) hns0 hs1; subst hs1_eq
    have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls sCut
        (execInstPure (.cbz .W64 false (.gpr 1#5) 4#64) sCut) =
        [.pc 0x1000#64, .branch (sWit == 0#64)] := by
      simp [LeakageModel.stepEffects, stepEffects, hpcCut, hf0, instEffects, instEffectsBase,
        isDitCovered, CpuState.readReg, hx1Cut,
        show sCut.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff0]
    have hs1_simp : execInstPure (.cbz .W64 false (.gpr 1#5) 4#64) sCut = sCut.setPC 0x1004#64 := by
      simp only [execInstPure, CpuState.readReg, hx1Cut, Bool.false_eq_true, ↓reduceIte]
      cases sWit == 0#64 <;> simp [CpuState.setPC, CpuState.advancePC, hpcCut]
    rw [hs1_simp]
    refine .stepNormal hrun (by simp [CutMap.lookup, CpuState.setPC])
      ⟨_, .exec hrun hf1 hns1⟩ fun s2 hs2 => ?_
    have hs2_eq := step_det_of_fetch hf1 hns1 hs2; subst hs2_eq
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
        (sCut.setPC 0x1004#64) (execInstPure (.ret (.gpr 30#5)) (sCut.setPC 0x1004#64)) =
        [.pc 0x1004#64] := by
      simp [LeakageModel.stepEffects, stepEffects, CpuState.setPC, hf1, instEffects,
        instEffectsBase, isDitCovered, show sCut.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
    refine .here ⟨.inl ⟨?_, rfl, hrun⟩, hrun, fun _ => ⟨hdit, by cases hcenv; rfl⟩, rfl⟩
    simp [execInstPure, CpuState.setPC, sCut, CpuState.writeReg64, CpuState.readReg64,
      RegFile.write, RegFile.read]

/-- Singleton-fiber leak program:
    - `0x1000`: `CBNZ X1, .+8` (`0xb5000041`) — if `s ≠ 0`, skip to `RET`
    - `0x1004`: `TBZ X1, #0, .+4` (`0x36000021`) — on the `s = 0` branch, branch on bit 0 of `X1`!
    - `0x1008`: `RET` (`0xd65f03c0`)

    Under information-theoretic delimited release modulo `s == 0`, this program would pass because
    the `s == 0` fiber is a singleton (`{0}`). Under `ComputesCTDeclass`, it is rejected for *every*
    possible static `CutMap`, because splicing the `s == 0` branch onto dummy secrets `s₀ = 1` and
    `s₀ = 2` exposes the second branch on `X1`. -/
def singletonLeakBytes : List (BitVec 8) :=
  leBytes32 0xb5000041#32 ++ leBytes32 0x36000021#32 ++ leBytes32 0xd65f03c0#32

private theorem declass_nil_at_unmapped_done {model : LeakageModel} {sites : CutMap}
    {splice : Bool} {done : State → List Effect → Prop} {s : State} {tr : List Effect}
    (hnoFetch : Program.noSyscalls.fetchMem s.mem s.pc = none)
    (hnoHalt : ∀ s' tr', s'.status = .Halted → ¬ done s' tr')
    (h : DeclassReaches model .noSyscalls () sites splice done [] s tr) :
    done s tr := by
  cases h with
  | here hd => exact hd
  | stepNormal hrun _ _ hnext =>
    have hh := hnext _ (Step.halt_unmapped hrun hnoFetch)
    cases hh with
    | here hd => exact (hnoHalt _ _ rfl hd).elim
    | stepNormal hr _ _ _ => simp at hr

theorem singleton_fiber_leak_not_computesCTDeclass (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
        (CodeBytesLoaded 0x1000#64 singletonLeakBytes) 0x1000#64
        f (fun _ s => [.bit (s == 0#64)]) regPairEnc := by
  rintro ⟨_htot, sites, hdec⟩
  let m := mkRxMem 0x1000#64 singletonLeakBytes
  have hload : CodeBytesLoaded 0x1000#64 singletonLeakBytes m := mkRxMem_loaded _ _ (by decide)
  have huva : UserVaMapped m := mkRxMem_userVa _ _ (by decide)
  let i0 := Instr.cbz .W64 true (.gpr 1#5) 8#64
  let i1 := Instr.tbz .W32 false (.gpr 1#5) 0 4#64
  let i2 := Instr.ret (.gpr 30#5)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0xb5000041#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0x36000021#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf2 : Program.noSyscalls.fetchMem m 0x1008#64 = some i2 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 8)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  have mkOk : ∀ s, CtEntryOk (.armFeatDit .callerEnabled)
      (CodeBytesLoaded 0x1000#64 singletonLeakBytes) 0x1000#64 WellFormedEntry
      defaultCenv (mkRegState m defaultCenv 0#64 s) := fun s =>
    ⟨⟨rfl, rfl, by simp [CpuState.spAligned, mkRegState, defaultCenv, CpuState.writeReg64]⟩,
      mkRegState_cenv .., rfl, ⟨huva, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩⟩, hload⟩
  have mkPre : ∀ s, (mkRegState m defaultCenv 0#64 s).mem ⊨
      (regPairEnc.toSpec f).pre ((), ⟨0#64, s⟩) (mkRegState m defaultCenv 0#64 s) ∗ emp := fun s =>
    sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩
  -- Inspect the static cut entry at `0x1000`.
  cases hcut0 : sites.lookup 0x1000#64 with
  | none =>
    -- On `s = 1`, the real run jumps straight from `0x1000` to `0x1008` (`RET`) and never
    -- encounters a conditional branch at which to consume `[.bit false]`.
    obtain ⟨_tr, _ex, _st, hreal, _⟩ := hdec () trivial defaultCenv () () 0#64 trivial
      [.bit false] ⟨1#64, by decide⟩
    have hr := hreal 1#64 emp (mkRegState m defaultCenv 0#64 1#64) (by decide) (mkOk 1#64) rfl (mkPre 1#64)
    cases hr with
    | stepBranch _ hc _ _ _ _ =>
      change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
    | stepNormal _ _ _ hnext =>
      have h1 := hnext _ (.exec rfl hf0 (by decide))
      have hmid : execInstPure i0 (mkRegState m defaultCenv 0#64 1#64) =
          (mkRegState m defaultCenv 0#64 1#64).setPC 0x1008#64 := by
        simp [i0, execInstPure, CpuState.readReg, mkRegState, CpuState.writeReg64,
          CpuState.readReg64, RegFile.write, RegFile.read]
      rw [hmid] at h1
      cases h1 with
      | stepBranch _ _ hf hbr _ _ =>
        change Program.noSyscalls.fetchMem m 0x1008#64 = _ at hf
        rw [hf2] at hf; cases hf; simp [condBranchInfo?, i2] at hbr
      | stepNormal _ _ _ hnext2 =>
        have h2 := hnext2 _ (.exec rfl hf2 (by decide))
        have hret : execInstPure i2 ((mkRegState m defaultCenv 0#64 1#64).setPC 0x1008#64) =
            (mkRegState m defaultCenv 0#64 1#64).setPC 0xdead0000#64 := by
          simp [i2, execInstPure, CpuState.setPC, mkRegState, defaultCenv,
            CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
        rw [hret] at h2
        cases h2 with
        | stepBranch _ _ hf _ _ _ =>
          change Program.noSyscalls.fetchMem m 0xdead0000#64 = _ at hf
          rw [hnoLr] at hf; cases hf
        | stepNormal _ _ _ hnext3 =>
          have h3 := hnext3 _ (Step.halt_unmapped rfl hnoLr)
          cases h3 with
          | stepNormal hr _ _ _ => simp at hr
          | stepBranch hr _ _ _ _ _ => simp at hr
  | some target =>
    cases target with
    | value copies =>
      obtain ⟨_tr, _ex, _st, hreal, _⟩ := hdec () trivial defaultCenv () () 0#64 trivial
        [.bit true] ⟨0#64, by decide⟩
      have hr := hreal 0#64 emp (mkRegState m defaultCenv 0#64 0#64) (by decide) (mkOk 0#64) rfl (mkPre 0#64)
      cases hr with
      | stepNormal _ hc _ _ =>
        change sites.lookup 0x1000#64 = none at hc; rw [hcut0] at hc; cases hc
      | stepBranch _ hc _ _ _ _ =>
        change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
    | branch invert =>
      -- On the `s = 0` (`[.bit true]`) fiber, the real run forces `invert = true` (fallthrough to
      -- `0x1004`), then splicing `s₀ = 1` vs `s₀ = 2` diverges on `TBZ X1, #0, .+4` at `0x1004`.
      obtain ⟨trace, _ex, _st, hreal, hsim⟩ := hdec () trivial defaultCenv () () 0#64 trivial
        [.bit true] ⟨0#64, by decide⟩
      have hinv : invert = true := by
        have hr := hreal 0#64 emp (mkRegState m defaultCenv 0#64 0#64) (by decide) (mkOk 0#64) rfl (mkPre 0#64)
        cases hr with
        | stepNormal _ hc _ _ =>
          change sites.lookup 0x1000#64 = none at hc; rw [hcut0] at hc; cases hc
        | stepBranch _ hc hf hbr hchk _ =>
          change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
          change Program.noSyscalls.fetchMem m 0x1000#64 = _ at hf; rw [hf0] at hf; cases hf
          have hact := hchk rfl
          simp [condBranchInfo?, i0, CpuState.readReg, mkRegState, CpuState.writeReg64,
            CpuState.readReg64, RegFile.write, RegFile.read] at hbr
          rcases hbr with ⟨rfl, _⟩
          cases invert <;> simp at hact; rfl
      subst hinv
      -- Helper to extract the forced trace for any dummy secret `s₀`.
      have runDummy (s₀ : BitVec 64) :
          ctTrace? ([.pc 0x1000#64, .branch false, .pc 0x1004#64,
            .branch (s₀.getLsbD 0 == false), .pc 0x1008#64] : List Effect) = some trace := by
        let st₀ := mkRegState m defaultCenv 0#64 s₀
        have hs := hsim s₀ emp st₀ (mkOk s₀) rfl (mkPre s₀)
        cases hs with
        | stepNormal _ hc _ _ =>
          change sites.lookup 0x1000#64 = none at hc; rw [hcut0] at hc; cases hc
        | stepBranch _ hc hf hbr _ hnext =>
          change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
          change Program.noSyscalls.fetchMem m 0x1000#64 = _ at hf; rw [hf0] at hf; cases hf
          simp only [condBranchInfo?, i0, Option.some.injEq, Prod.mk.injEq] at hbr
          rcases hbr with ⟨_, rfl⟩
          dsimp only [] at hnext
          have hfe : forcedBranchEffects (.armFeatDit .callerEnabled) st₀ st₀.advancePC i0 false =
              [.pc 0x1000#64, .branch false] := by
            simp [forcedBranchEffects, st₀, mkRegState, defaultCenv, CpuState.writeReg64]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hnext
          rw [hfe] at hnext
          have hpc1 : st₀.advancePC.pc = 0x1004#64 := rfl
          cases hnext with
          | here hd =>
            rcases hd.1 with ⟨hp, _, _⟩ | h | ⟨_, h⟩ | h
            · change (0x1004#64 : BitVec 64) = _ at hp
              simp [st₀, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
                RegFile.write, RegFile.read] at hp
            · cases h
            · cases h
            · cases h
          | stepNormal _ _ _ hnext1 =>
            have h1 := hnext1 _ (.exec rfl hf1 (by decide))
            have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
                st₀.advancePC (execInstPure i1 st₀.advancePC) =
                [.pc 0x1004#64, .branch (s₀.getLsbD 0 == false)] := by
              simp [LeakageModel.stepEffects, stepEffects, hf1, i1, instEffects,
                instEffectsBase, isDitCovered, CpuState.advancePC, st₀, mkRegState, defaultCenv,
                CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
            have hmid1 : execInstPure i1 st₀.advancePC = st₀.setPC 0x1008#64 := by
              simp only [i1, execInstPure]
              cases (st₀.advancePC.readReg64 (.gpr 1#5)).getLsbD 0 == false <;>
                simp [CpuState.setPC, CpuState.advancePC, st₀, mkRegState, CpuState.writeReg64]
            rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1, hmid1] at h1
            cases h1 with
            | here hd =>
              rcases hd.1 with ⟨hp, _, _⟩ | h | ⟨_, h⟩ | h
              · change (0x1008#64 : BitVec 64) = _ at hp
                simp [st₀, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
                  RegFile.write, RegFile.read] at hp
              · cases h
              · cases h
              · cases h
            | stepNormal _ _ _ hnext2 =>
              have h2 := hnext2 _ (.exec rfl hf2 (by decide))
              have heff2 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
                  (st₀.setPC 0x1008#64) (execInstPure i2 (st₀.setPC 0x1008#64)) =
                  [.pc 0x1008#64] := by
                simp [LeakageModel.stepEffects, stepEffects, CpuState.setPC, hf2, i2, instEffects,
                  instEffectsBase, isDitCovered, st₀, mkRegState, defaultCenv, CpuState.writeReg64]
              have hret : execInstPure i2 (st₀.setPC 0x1008#64) = st₀.setPC 0xdead0000#64 := by
                simp [i2, execInstPure, CpuState.setPC, st₀, mkRegState, defaultCenv,
                  CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
              rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff2, hret] at h2
              have hdone := declass_nil_at_unmapped_done hnoLr
                (fun _ _ hh hd => by
                  rcases hd.1 with ⟨_, _, hr⟩ | hr | ⟨_, hr⟩ | hr <;> rw [hh] at hr <;> cases hr)
                h2
              simpa [List.append_assoc] using hdone.2.2.2
      have h1 := runDummy 1#64
      have h2 := runDummy 2#64
      exact absurd (h1.trans h2.symm) (by decide +kernel)

/-! ## 8. Hardening Regressions (LR/DIT Pinning, `ExitEnv` Smuggling, `ByteLoc` Guards) -/

/-- `TotalOnSecrets` (and therefore `ComputesCT`) rejects any encoding whose `pre` pins `LR` to
    an internal address (or any single fixed value), because `lr` is universally quantified. -/
theorem not_totalOnSecrets_of_pinned_lr {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out} {entryInv : State → Prop}
    (p : Pub) (s : Sec p) (pinnedLr : BitVec 64)
    (hpin : ∀ loc s0 R, (s0.mem ⊨ enc.pre loc p s s0 ∗ R) → s0.readReg64 Reg.lr = pinnedLr) :
    ¬ enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv := by
  rintro ⟨hex, hall, _⟩
  obtain ⟨sp, loc, hsp, hloc⟩ := hex p
  obtain ⟨_tpidr, _envPub, hs⟩ := hall sp loc p hsp hloc
  have hdit : model.entryDit true := by
    cases model with
    | armFeatDit d | armFeatDitPlusFmov d => cases d <;> trivial
    | classicCt => trivial
  obtain ⟨s0, R, hok, _, hpre⟩ := hs (pinnedLr + 4#64) true [] hdit s
  have hlr : s0.readReg64 Reg.lr = pinnedLr + 4#64 := congrArg CallEnv.lr hok.2.1
  have hEq : pinnedLr + 4#64 = pinnedLr := hlr.symm.trans (hpin loc s0 R hpre)
  have hne : pinnedLr + 4#64 ≠ pinnedLr := by bv_omega
  exact hne hEq

/-- `TotalOnSecrets` under `.armFeatDit .selfEnabled` (and therefore `ComputesCT`) rejects any
    encoding whose `pre` pins `s0.dit = true`, because `dit = false` satisfies `entryDit`. -/
theorem not_totalOnSecrets_selfEnabled_of_pinned_dit {Layout Pub : Type} {Sec Out : Pub → Type}
    {envM : EnvModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out} {entryInv : State → Prop}
    (p : Pub) (s : Sec p)
    (hpin : ∀ loc s0 R, (s0.mem ⊨ enc.pre loc p s s0 ∗ R) → s0.dit = true) :
    ¬ enc.TotalOnSecrets (.armFeatDit .selfEnabled) envM codeLoaded entry_pc entryInv := by
  rintro ⟨hex, hall, _⟩
  obtain ⟨sp, loc, hsp, hloc⟩ := hex p
  obtain ⟨_tpidr, _envPub, hs⟩ := hall sp loc p hsp hloc
  obtain ⟨s0, R, hok, _, hpre⟩ := hs 0#64 false [] trivial s
  have hdit0 : s0.dit = false := congrArg CallEnv.dit hok.2.1
  have hdit1 : s0.dit = true := hpin loc s0 R hpre
  rw [hdit0] at hdit1
  cases hdit1

/-- `CMP X0, #42; B.NE +8; MSR TPIDR_EL0, X0; RET`: attempts to smuggle the secret into
    `sf.tpidrEl0` on the singleton `s == 42` fiber under `.classicCt`. -/
def tpidrSmuggleBytes : List (BitVec 8) :=
  leBytes32 0xf100a81f#32 ++ leBytes32 0x54000041#32 ++
  leBytes32 0xd51bd040#32 ++ leBytes32 0xd65f03c0#32

/-- Register encoding with trivial `Layout := Unit`, secret `s` in `X0`, output `y` in `X0`. -/
def x0RegEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  pre  _ _ s   s0   := ⌜s0.readReg64 .x0 = s⌝
  post _ _ _ y _ sf := ⌜sf.readReg64 .x0 = y⌝

/-- `ComputesCTDeclass` rejects `tpidrSmuggleBytes` for ALL `sites : CutMap` even under
    `.classicCt` with singleton-fiber declassification `leak _ s := [.bit (s == 42#64)]`, because
    the spliced dummy run must match `ExitEnv` (`sf₀.tpidrEl0 = exitEnv.tpidrEl0`). -/
theorem tpidr_smuggle_not_computesCTDeclass (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCTDeclass .classicCt .noSyscalls
        (CodeBytesLoaded 0x1000#64 tpidrSmuggleBytes) 0x1000#64
        f (fun _ s => [.bit (s == 42#64)]) x0RegEnc := by
  rintro ⟨_htot, sites, hdec⟩
  let m := mkRxMem 0x1000#64 tpidrSmuggleBytes
  have hload : CodeBytesLoaded 0x1000#64 tpidrSmuggleBytes m := mkRxMem_loaded _ _ (by decide)
  have huva : UserVaMapped m := mkRxMem_userVa _ _ (by decide)
  let i0 := Instr.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 42#12 false
  let i1 := Instr.bCond .NE 8#64
  let i2 := Instr.sysReg false 0x5e82#15 (.gpr 0#5)
  let i3 := Instr.ret (.gpr 30#5)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0xf100a81f#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0x54000041#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf2 : Program.noSyscalls.fetchMem m 0x1008#64 = some i2 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 8)
      (w := 0xd51bd040#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf3 : Program.noSyscalls.fetchMem m 0x100c#64 = some i3 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 12)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  have mkOk : ∀ s, CtEntryOk .classicCt
      (CodeBytesLoaded 0x1000#64 tpidrSmuggleBytes) 0x1000#64 WellFormedEntry
      defaultCenv (mkRegState m defaultCenv s 0#64) := fun s =>
    ⟨⟨rfl, rfl, by simp [CpuState.spAligned, mkRegState, defaultCenv, CpuState.writeReg64]⟩,
      mkRegState_cenv .., trivial, ⟨huva, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩⟩, hload⟩
  have mkPre : ∀ s, (mkRegState m defaultCenv s 0#64).mem ⊨
      (⌜(mkRegState m defaultCenv s 0#64).readReg64 .x0 = s⌝ : SepProp) ∗ emp := fun s =>
    sat_pure_sep_emp _ (mkRegState_x0 ..)
  obtain ⟨_trace, exitEnv, _exitStatus, hreal, hsim⟩ :=
    hdec () trivial defaultCenv () () 0#64 trivial [.bit true] ⟨42#64, by decide⟩
  -- Helper: stepping from any state with `x0 = s` on the `[.bit true]` fiber must consume the bit
  -- at `0x1004` (`B.NE`), then execute `MSR TPIDR_EL0, X0; RET`, yielding `sf.tpidrEl0 = s`.
  have hcut0 : sites.lookup 0x1000#64 = none := by
    have hr := hreal 42#64 emp (mkRegState m defaultCenv 42#64 0#64) (by decide)
      (mkOk 42#64) rfl (mkPre 42#64)
    cases hr with
    | stepNormal _ hc _ _ => exact hc
    | stepBranch _ _ hf hbr _ _ =>
      change Program.noSyscalls.fetchMem m 0x1000#64 = _ at hf
      rw [hf0] at hf; cases hf; simp [condBranchInfo?, i0] at hbr
  have stepFrom0 : ∀ (splice : Bool) (done : State → List Effect → Prop) (s : BitVec 64)
      (h : DeclassReaches .classicCt .noSyscalls () sites splice done [.bit true]
        (mkRegState m defaultCenv s 0#64) [])
      (hnoHalt : ∀ s' tr', s'.status = .Halted → ¬ done s' tr')
      (hnoEarly : ∀ s' tr', s'.pc ≠ 0xdead0000#64 → ¬ done s' tr'),
      (splice = false → s = 42#64) →
      ∃ sf tr, done sf tr ∧ sf.pc = 0xdead0000#64 ∧ sf.sp = 0x2000#64 ∧
        sf.status = .Running ∧
        (sites.lookup 0x1004#64 = some (.branch true) → sf.tpidrEl0 = s) ∧
        (splice = false → sites.lookup 0x1004#64 = some (.branch true)) := by
    intro splice done s h hnoHalt hnoEarly hreal42
    cases h with
    | stepBranch _ hc _ _ _ _ =>
      change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
    | stepNormal _ _ _ hnext0 =>
      have h1 := hnext0 _ (.exec rfl hf0 (by decide))
      have hs1_pc : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).pc = 0x1004#64 := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState]
      have hs1_mem : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).mem = m := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState]
      have hs1_x0 : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).readReg64 (.gpr 0#5) = s := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, CpuState.readReg64, mkRegState,
          RegFile.read, RegFile.write]
      have hs1_lr : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).readReg64 Reg.lr = 0xdead0000#64 := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, CpuState.readReg64, mkRegState, defaultCenv,
          RegFile.read, RegFile.write]
      have hs1_sp : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).sp = 0x2000#64 := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState, defaultCenv]
      have hs1_run : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).status = .Running := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState]
      have hs1_pstate : s = 42#64 →
          ConditionHolds .NE (execInstPure i0 (mkRegState m defaultCenv s 0#64)).pstate = false := by
        intro hs42; subst hs42
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC,
          CpuState.setPState, CpuState.writeReg, CpuState.writeReg64, CpuState.readReg,
          mkRegState_x0]; decide
      revert h1 hs1_pc hs1_mem hs1_x0 hs1_lr hs1_sp hs1_run hs1_pstate
      generalize execInstPure i0 (mkRegState m defaultCenv s 0#64) = s1
      intro h1 hs1_pc hs1_mem hs1_x0 hs1_lr hs1_sp hs1_run hs1_pstate
      cases h1 with
      | stepNormal _ _ _ hnext1 =>
        exfalso
        have hf1' : Program.noSyscalls.fetchMem s1.mem s1.pc = some i1 := by
          rw [hs1_mem, hs1_pc]; exact hf1
        have h2 := hnext1 _ (.exec hs1_run hf1' (by decide))
        let s2 := execInstPure i1 s1
        have hs2_mem : s2.mem = m := by
          dsimp only [s2, i1, execInstPure]; split <;> exact hs1_mem
        have hs2_run : s2.status = .Running := by
          dsimp only [s2, i1, execInstPure]; split <;> exact hs1_run
        have hs2_lr : s2.readReg64 Reg.lr = 0xdead0000#64 := by
          dsimp only [s2, i1, execInstPure]; split <;> exact hs1_lr
        have hs2_pc : s2.pc = 0x100c#64 ∨ s2.pc = 0x1008#64 := by
          dsimp only [s2, i1, execInstPure]
          split
          · left; simp [CpuState.setPC, hs1_pc]
          · right; simp [CpuState.advancePC, hs1_pc]
        have deadAtRet : ∀ (sr : State) (trr : List Effect),
            sr.pc = 0x100c#64 → sr.mem = m → sr.status = .Running → sr.readReg64 Reg.lr = 0xdead0000#64 →
            DeclassReaches .classicCt .noSyscalls () sites splice done [.bit true] sr trr → False := by
          intro sr trr hpcr hmemr hrunr hlrr hr
          cases hr with
          | stepBranch _ _ hf hbr _ _ =>
            change Program.noSyscalls.fetchMem sr.mem sr.pc = _ at hf
            rw [hmemr, hpcr, hf3] at hf; cases hf; simp [condBranchInfo?, i3] at hbr
          | stepNormal _ _ _ hnextr =>
            have hf3' : Program.noSyscalls.fetchMem sr.mem sr.pc = some i3 := by rw [hmemr, hpcr]; exact hf3
            have h3 := hnextr _ (.exec hrunr hf3' (by decide))
            have hpc3 : (execInstPure i3 sr).pc = 0xdead0000#64 := by
              simp [i3, execInstPure, CpuState.setPC, hlrr]
            have hmem3 : (execInstPure i3 sr).mem = m := by
              simp [i3, execInstPure, CpuState.setPC, hmemr]
            have hrun3 : (execInstPure i3 sr).status = .Running := by
              simp [i3, execInstPure, CpuState.setPC, hrunr]
            cases h3 with
            | stepBranch _ _ hf _ _ _ =>
              change Program.noSyscalls.fetchMem _ _ = _ at hf
              rw [hmem3, hpc3, hnoLr] at hf; cases hf
            | stepNormal _ _ _ hnexth =>
              have h4 := hnexth _ (Step.halt_unmapped hrun3 (by rw [hmem3, hpc3]; exact hnoLr))
              cases h4 with
              | stepNormal hr' _ _ _ => simp at hr'
              | stepBranch hr' _ _ _ _ _ => simp at hr'
        rcases hs2_pc with hpcC | hpc8
        · exact deadAtRet s2 _ hpcC hs2_mem hs2_run hs2_lr h2
        · cases h2 with
          | stepBranch _ _ hf hbr _ _ =>
            change Program.noSyscalls.fetchMem s2.mem s2.pc = _ at hf
            rw [hs2_mem, hpc8, hf2] at hf; cases hf; simp [condBranchInfo?, i2] at hbr
          | stepNormal _ _ _ hnext2 =>
            have hf2' : Program.noSyscalls.fetchMem s2.mem s2.pc = some i2 := by
              rw [hs2_mem, hpc8]; exact hf2
            have h3 := hnext2 _ (.exec hs2_run hf2' (by decide))
            exact deadAtRet (execInstPure i2 s2) _
              (by simp [i2, execInstPure, CpuState.advancePC, hpc8])
              (by simp [i2, execInstPure, CpuState.advancePC, hs2_mem])
              (by simp [i2, execInstPure, CpuState.advancePC, hs2_run])
              (by simpa [i2, execInstPure, CpuState.advancePC, CpuState.readReg64] using hs2_lr) h3
      | @stepBranch _ _ _ _ invert actual inst offset _ hcut1 hf1_eq hbr hchk hnext1 =>
        change Program.noSyscalls.fetchMem _ _ = _ at hf1_eq
        rw [hs1_mem, hs1_pc, hf1] at hf1_eq; cases hf1_eq
        simp only [condBranchInfo?, i1, Option.some.injEq, Prod.mk.injEq] at hbr
        rcases hbr with ⟨hact_eq, rfl⟩
        rw [hs1_pc] at hcut1
        by_cases hinv : invert = true
        · subst hinv
          dsimp only [] at hnext1
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hnext1
          let s2 := s1.advancePC
          have hs2_pc : s2.pc = 0x1008#64 := by simp [s2, CpuState.advancePC, hs1_pc]
          have hs2_mem : s2.mem = m := hs1_mem
          have hs2_run : s2.status = .Running := hs1_run
          cases hnext1 with
          | here hd => exact (hnoEarly s2 _ (by rw [hs2_pc]; decide) hd).elim
          | stepNormal _ _ _ hnext2 =>
            have hf2' : Program.noSyscalls.fetchMem s2.mem s2.pc = some i2 := by
              rw [hs2_mem, hs2_pc]; exact hf2
            have h3 := hnext2 _ (.exec hs2_run hf2' (by decide))
            let s3 := execInstPure i2 s2
            have hs3_pc : s3.pc = 0x100c#64 := by simp [s3, i2, execInstPure, CpuState.advancePC, hs2_pc]
            have hs3_mem : s3.mem = m := by simp [s3, i2, execInstPure, CpuState.advancePC, hs2_mem]
            have hs3_run : s3.status = .Running := by simp [s3, i2, execInstPure, CpuState.advancePC, hs2_run]
            have hs3_lr : s3.readReg64 Reg.lr = 0xdead0000#64 := by
              simpa [s3, i2, execInstPure, CpuState.advancePC, CpuState.readReg64, s2] using hs1_lr
            have hs3_tpidr : s3.tpidrEl0 = s := by
              simpa [s3, i2, execInstPure, CpuState.advancePC, CpuState.readReg64, s2] using hs1_x0
            have hs3_sp : s3.sp = 0x2000#64 := by
              simp [s3, i2, execInstPure, CpuState.advancePC, s2, hs1_sp]
            cases h3 with
            | here hd => exact (hnoEarly s3 _ (by rw [hs3_pc]; decide) hd).elim
            | stepNormal _ _ _ hnext3 =>
              have hf3' : Program.noSyscalls.fetchMem s3.mem s3.pc = some i3 := by
                rw [hs3_mem, hs3_pc]; exact hf3
              have h4 := hnext3 _ (.exec hs3_run hf3' (by decide))
              let sf := execInstPure i3 s3
              have hsf_pc : sf.pc = 0xdead0000#64 := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_lr]
              have hsf_mem : sf.mem = m := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_mem]
              have hsf_run : sf.status = .Running := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_run]
              have hsf_sp : sf.sp = 0x2000#64 := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_sp]
              have hsf_tpidr : sf.tpidrEl0 = s := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_tpidr]
              have hdone := declass_nil_at_unmapped_done (by rw [hsf_mem, hsf_pc]; exact hnoLr) hnoHalt h4
              exact ⟨sf, _, hdone, hsf_pc, hsf_sp, hsf_run, fun _ => hsf_tpidr, fun _ => hcut1⟩
        · have hinvF : invert = false := by cases invert <;> simp_all
          subst hinvF
          have hnotReal : splice = false → False := by
            intro hspF
            have hact : actual = true := hchk hspF
            have hcond := hs1_pstate (hreal42 hspF)
            rw [hcond] at hact_eq
            rw [hact] at hact_eq; cases hact_eq
          by_cases hspF : splice = false
          · exact (hnotReal hspF).elim
          · dsimp only [] at hnext1
            simp only [Bool.bne_false, ↓reduceIte] at hnext1
            let s2 := s1.setPC (s1.pc + 8#64)
            have hs2_pc : s2.pc = 0x100c#64 := by simp [s2, CpuState.setPC, hs1_pc]
            have hs2_mem : s2.mem = m := hs1_mem
            have hs2_run : s2.status = .Running := hs1_run
            have hs2_lr : s2.readReg64 Reg.lr = 0xdead0000#64 := hs1_lr
            have hs2_sp : s2.sp = 0x2000#64 := hs1_sp
            cases hnext1 with
            | here hd => exact (hnoEarly s2 _ (by rw [hs2_pc]; decide) hd).elim
            | stepNormal _ _ _ hnext2 =>
              have hf3' : Program.noSyscalls.fetchMem s2.mem s2.pc = some i3 := by
                rw [hs2_mem, hs2_pc]; exact hf3
              have h3 := hnext2 _ (.exec hs2_run hf3' (by decide))
              let sf := execInstPure i3 s2
              have hsf_pc : sf.pc = 0xdead0000#64 := by simp [sf, i3, execInstPure, CpuState.setPC, hs2_lr]
              have hsf_mem : sf.mem = m := by simp [sf, i3, execInstPure, CpuState.setPC, hs2_mem]
              have hsf_run : sf.status = .Running := by simp [sf, i3, execInstPure, CpuState.setPC, hs2_run]
              have hsf_sp : sf.sp = 0x2000#64 := by simp [sf, i3, execInstPure, CpuState.setPC, hs2_sp]
              have hdone := declass_nil_at_unmapped_done (by rw [hsf_mem, hsf_pc]; exact hnoLr) hnoHalt h3
              exact ⟨sf, _, hdone, hsf_pc, hsf_sp, hsf_run,
                (fun h => by rw [hcut1] at h; cases h), (fun h => (hspF h).elim)⟩
  have hReal := stepFrom0 false _ 42#64
    (hreal 42#64 emp (mkRegState m defaultCenv 42#64 0#64) (by decide) (mkOk 42#64) rfl (mkPre 42#64))
    (fun _ _ hh hd => by
      rcases subroutineStop_of_outcome hd.1 with ⟨_, _, hr⟩ | hr | ⟨_, hr⟩ | hr <;>
        rw [hh] at hr <;> cases hr)
    (fun s' _ hne hd => by
      rcases hd.1 with ⟨⟨hpc, _, _⟩, _, _⟩ | ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩
      · have hlr : (mkRegState m defaultCenv 42#64 0#64).readReg64 Reg.lr = 0xdead0000#64 := by
          simp [mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write]
        exact hne (hpc.trans hlr)
      · exact (sat_pure_sep_elim hf True.intro).1
      · exact (sat_pure_sep_elim hf True.intro).1
      · exact (sat_pure_sep_elim hf True.intro).1)
    (fun _ => rfl)
  rcases hReal with ⟨sfR, _, hdR, hpcR, hspR, hrunR, htpidrR, hcut1⟩
  have hretR : Returned (mkRegState m defaultCenv 42#64 0#64) sfR := by
    refine ⟨?_, ?_, hrunR⟩
    · simp [hpcR, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write]
    · simp [hspR, mkRegState, defaultCenv, CpuState.writeReg64]
  have hexR : exitEnv.tpidrEl0 = 42#64 := by
    have h := congrArg ExitEnv.tpidrEl0 (hdR.2.2.1 hretR).2
    simpa [ExitEnv.ofState, htpidrR (hcut1 rfl)] using h.symm
  have hDummy := stepFrom0 true _ 0#64
    (hsim 0#64 emp (mkRegState m defaultCenv 0#64 0#64) (mkOk 0#64) rfl (mkPre 0#64))
    (fun _ _ hh hd => by
      rcases hd.1 with ⟨_, _, hr⟩ | hr | ⟨_, hr⟩ | hr <;> rw [hh] at hr <;> cases hr)
    (fun s' _ hne hd => by
      have hst : s'.status = .Running := hd.2.1.trans hdR.2.1.symm |>.trans hrunR
      rcases hd.1 with ⟨hpc, _, _⟩ | hp | ⟨_, he⟩ | ho
      · have hlr : (mkRegState m defaultCenv 0#64 0#64).readReg64 Reg.lr = 0xdead0000#64 := by
          simp [mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write]
        exact hne (hpc.trans hlr)
      · rw [hst] at hp; cases hp
      · rw [hst] at he; cases he
      · rw [hst] at ho; cases ho)
    (fun h => by cases h)
  rcases hDummy with ⟨sfD, _, hdD, hpcD, hspD, hrunD, htpidrD, _⟩
  have hretD : Returned (mkRegState m defaultCenv 0#64 0#64) sfD := by
    refine ⟨?_, ?_, hrunD⟩
    · simp [hpcD, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write]
    · simp [hspD, mkRegState, defaultCenv, CpuState.writeReg64]
  have hexD : exitEnv.tpidrEl0 = 0#64 := by
    have h := congrArg ExitEnv.tpidrEl0 (hdD.2.2.1 hretD).2
    simpa [ExitEnv.ofState, htpidrD (hcut1 rfl)] using h.symm
  rw [hexR] at hexD
  cases hexD

/-- `ByteLoc`, `checkCopies`, and `spliceCopies?` reject `LR` (`gpr 30`), empty copy lists,
    and zero-length slice copies. -/
theorem byteLoc_and_copies_guards (s : State) (bs : List (BitVec 8)) :
    ByteLoc.read? s (.gpr 30#5) 8 = none ∧
    ByteLoc.write? s (.gpr 30#5) bs = none ∧
    checkCopies s [] bs = false ∧
    spliceCopies? s [] bs = none ∧
    checkCopies s [⟨0, 0, .gpr 0#5⟩] bs = false ∧
    spliceCopies? s [⟨0, 0, .gpr 0#5⟩] bs = none := by
  refine ⟨by simp [ByteLoc.read?], ?_, rfl, rfl, rfl, rfl⟩
  simp [ByteLoc.write?, ByteLoc.writeAt?]

end ProofLib.Testing.Effects.SubroutineCt

end
