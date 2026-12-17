/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.World
public import ProofLib.Logic.HoareCore
public import ProofLib.BV.EvalPure

/-!
# Instruction-Level Hoare Combinators & Pure-Evaluator Bridge (`ProofLib.Logic.Hoare`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: Specializes the architecture-neutral Hoare combinators from `ProofLib.Logic.HoareCore`
  to AArch64 (`SepProp`, `Reaches`, `MachineRegs`) and connects `ProofLib.BV.EvalPure`
  (`evalPureInstr?_sound`) and the primitive AArch64 step rules of `ProofLib.Logic.Core` into
  ergonomic `Reaches` and single-exit `ReachesAt` combinators, including persistent-code-context
  continuation rules (`step_pure_in_ctx`, `step_mem_read_in_ctx`, `step_mem_read_uninit_in_ctx`,
  `step_mem_write_ptsTo_in_ctx`, `step_mem_write_uninit_in_ctx`, `step_mrs_tpidr_in_ctx`,
  `step_msr_tpidr_in_ctx`) and conditional-branch splitting (`branch_bool`).
-/

public section

set_option autoImplicit false

namespace AtomSep

open Arm64
open Arm64.Process

/-- Local `IpmLogic` view of sealed AArch64 `SepProp` (kept non-instance so `ProofLib.IPM.Arm64`
    remains the sole global `IpmLogic SepProp` instance). -/
@[reducible] private def hoareIpmLogic : AtomSep.IPM.IpmLogic SepProp where
  Entails := Entails
  emp := emp
  pure := pure
  sepConj := sepConj
  sepImp := sepImp
  sepAnd := sepAnd
  sepOr := sepOr
  pers := pers
  bupd := bupd
  sepExistsT := fun Φ => sepExists Φ
  sepForallT := fun Φ => sepForall Φ
  Persistent := SepPersistent
  ptsTo := ptsTo
  ptsToUninit := ptsToUninit
  entails_refl := Entails.refl
  entails_trans := Entails.trans
  entails_antisymm := Entails.antisymm
  sepConj_assoc := sepConj_assoc
  sepConj_comm := sepConj_comm
  emp_sepConj := emp_sepConj
  sepConj_mono := sepConj_mono
  sepConj_elim_left := sepConj_elim_left
  pure_true := pure_true
  pure_intro := pure_intro
  pure_elim := pure_elim
  pure_sepConj_elim_left := pure_sepConj_elim_left
  pure_sepConj_intro_left := pure_sepConj_intro_left
  assert_pure_left := assert_pure_left
  sepImp_intro := sepImp_intro
  sepImp_elim := sepImp_elim
  sepAnd_intro := sepAnd_intro
  sepAnd_elim_left := sepAnd_elim_left
  sepAnd_elim_right := sepAnd_elim_right
  sepOr_intro_left := sepOr_intro_left
  sepOr_intro_right := sepOr_intro_right
  sepOr_elim := sepOr_elim
  sepOr_sepConj_left := sepOr_sepConj_left
  sepOr_sepConj_right := sepOr_sepConj_right
  sepExistsT_intro := fun Φ x => sepExists_intro Φ x
  sepExistsT_elim := fun h => sepExists_elim h
  sepExistsT_sepConj_left := fun Φ Q => sepExists_sepConj_left Φ Q
  sepForallT_intro := fun h => sepForall_intro h
  sepForallT_elim := fun Φ x => sepForall_elim Φ x
  pers_elim := pers_elim
  pers_mono := pers_mono
  pers_idem := pers_idem
  pers_emp := pers_emp
  pers_pure := pers_pure
  pers_sepConj := pers_sepConj
  pers_dup_box := pers_dup_box
  pers_eq_self := fun P h => @pers_eq_self P h
  persistent_of_pers_eq := fun _ h => ⟨Entails.of_eq h.symm⟩
  bupd_intro := bupd_intro
  bupd_mono := bupd_mono
  bupd_idemp := fun P => Entails.of_eq (bupd_trans P)
  bupd_frame_r := bupd_frame_r
  bupd_sepConj := bupd_sepConj
  ptsTo_nil := ptsTo_nil
  ptsTo_append := ptsTo_append
  ptsTo_length_le := ptsTo_length_le
  ptsToUninit_zero := ptsToUninit_zero
  ptsToUninit_add := ptsToUninit_add
  ptsToUninit_length_le := ptsToUninit_length_le
  vaLimit := Arm64.USER_VA_LIMIT
  vaLimit_lt := by decide
  ptsTo_va_bound := ptsTo_va_bound
  ptsToUninit_va_bound := ptsToUninit_va_bound
  ptsTo_uninit_of_full := ptsTo_uninit_of_full
  ptsTo_persist := ptsTo_persist
  ptsTo_discarded_pers := fun _ _ => by infer_instance

/-- Local `ExecHoareArch` record for AArch64 `SepProp` / `Reaches`. -/
@[reducible] private def arm64ExecHoareArch : @ExecHoareArch SepProp hoareIpmLogic :=
  letI := hoareIpmLogic
  { Cfg := ProcessOutcome → Prop
    Regs := MachineRegs
    reaches := Reaches
    codeAt := codeAt
    regsOwn := regsOwn
    reaches_refl := Reaches.refl
    reaches_trans := Reaches.trans
    reaches_frame := fun {_ _ _} R {_} h => Reaches.frame R h
    reaches_mono_pre := Reaches.mono_pre
    reaches_mono_post := Reaches.mono_post
    reaches_pure_left := Reaches.pure_left
    reaches_bupd_left := Reaches.bupd_left
    reaches_bupd_post := Reaches.bupd_post
    reaches_materialize_uninit := fun {_ _} addr len {_ _} h => Reaches.materialize_uninit addr len h }

/-! ## Single-Target Sequencing & Block Judgment (`ReachesAt`) -/

/-- Sequence a single-target `Reaches` step (`fun pc' => ⌜pc' = nextPc⌝ ∗ Q`) with a continuation
    starting at `nextPc`. -/
theorem Reaches.bind_at {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (h2 : Reaches onExit nextPc Q post) :
    Reaches onExit pc P post :=
  @ExecHoareArch.bind_at SepProp hoareIpmLogic arm64ExecHoareArch onExit pc nextPc P Q post h1 h2

/-- Case-split a `Reaches` goal on a boolean branch condition `c : Bool`. -/
theorem Reaches.branch_bool (c : Bool) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (ht : c = true → Reaches onExit pc P post)
    (hf : c = false → Reaches onExit pc P post) :
    Reaches onExit pc P post :=
  @ExecHoareArch.branch_bool SepProp hoareIpmLogic arm64ExecHoareArch c onExit pc P post ht hf

/-- Single-step `Reaches` rule driven directly by `AtomSep.evalPureInstr?` for any pure or
    branching register-only AArch64 instruction (`ADD`, `SUB`, `MOV`, `ADR`, `ADRP`, `CMP`, `B`,
    `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BL`, `BLR`, `BR`, `RET`, SIMD ALU, etc.). -/
theorem Reaches.step_evalPureInstr {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb') := by
  refine Reaches.step_pure_instr halign hdec (fun s hrun hpc hrb => ?_) (by
    intro h; subst h; cases heval)
  have heq := evalPureInstr?_sound hpc (by simpa only [hrb] using heval)
  dsimp only
  rw [heq]
  simp [hrun, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
    CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask,
    CpuState.sigPending]

/-- Single-exit specialization of `Reaches`: starting at `pc` under `P`, execution safely reaches
    `nextPc` establishing `Q` (or terminates cleanly satisfying `onExit`). -/
@[expose] def ReachesAt (onExit : ProcessOutcome → Prop) (pc nextPc : BitVec 64)
    (P Q : SepProp) : Prop :=
  Reaches onExit pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)

namespace ReachesAt

/-- Zero-step reflexivity for single-exit `ReachesAt`. -/
theorem refl (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) :
    ReachesAt onExit pc pc P P :=
  @ReachesAtG.refl SepProp hoareIpmLogic arm64ExecHoareArch onExit pc P

/-- Sequential composition (transitivity) of two single-exit `ReachesAt` blocks. -/
theorem trans {onExit : ProcessOutcome → Prop} {pc1 pc2 pc3 : BitVec 64}
    {P Q R : SepProp}
    (h1 : ReachesAt onExit pc1 pc2 P Q)
    (h2 : ReachesAt onExit pc2 pc3 Q R) :
    ReachesAt onExit pc1 pc3 P R :=
  @ReachesAtG.trans SepProp hoareIpmLogic arm64ExecHoareArch onExit pc1 pc2 pc3 P Q R h1 h2

/-- Rule of consequence for `ReachesAt`: strengthen precondition and weaken postcondition. -/
theorem conseq {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P P' Q Q' : SepProp}
    (hpre : P ⊢ P') (hpost : Q' ⊢ Q)
    (h : ReachesAt onExit pc nextPc P' Q') :
    ReachesAt onExit pc nextPc P Q :=
  @ReachesAtG.conseq SepProp hoareIpmLogic arm64ExecHoareArch onExit pc nextPc P P' Q Q' hpre hpost h

/-- Frame rule for `ReachesAt`: preserve an untouched resource `R` on the right. -/
theorem frame {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} (R : SepProp)
    (h : ReachesAt onExit pc nextPc P Q) :
    ReachesAt onExit pc nextPc (P ∗ R) (Q ∗ R) :=
  @ReachesAtG.frame SepProp hoareIpmLogic arm64ExecHoareArch onExit pc nextPc P Q R h

/-- Left frame rule for `ReachesAt`: preserve an untouched resource `L` on the left. -/
theorem frame_left {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} (L : SepProp)
    (h : ReachesAt onExit pc nextPc P Q) :
    ReachesAt onExit pc nextPc (L ∗ P) (L ∗ Q) :=
  @ReachesAtG.frame_left SepProp hoareIpmLogic arm64ExecHoareArch onExit pc nextPc P Q L h

/-- Eliminate a leading pure precondition (`⌜φ⌝`) in a `ReachesAt` judgment. -/
theorem pure_left {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {φ : Prop} {P Q : SepProp}
    (h : φ → ReachesAt onExit pc nextPc P Q) :
    ReachesAt onExit pc nextPc (⌜φ⌝ ∗ P) Q :=
  @ReachesAtG.pure_left SepProp hoareIpmLogic arm64ExecHoareArch onExit pc nextPc φ P Q h

/-- Apply a basic update / view shift (`|==>` / `bupd`) to the precondition of `ReachesAt`. -/
theorem bupd_left {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P Q R : SepProp}
    (hupd : P ⊢ |==> Q)
    (h : ReachesAt onExit pc nextPc Q R) :
    ReachesAt onExit pc nextPc P R :=
  @ReachesAtG.bupd_left SepProp hoareIpmLogic arm64ExecHoareArch onExit pc nextPc P Q R hupd h

/-- Eliminate a basic update / view shift (`|==>` / `bupd`) from the postcondition of `ReachesAt`. -/
theorem bupd_right {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp}
    (h : ReachesAt onExit pc nextPc P (|==> Q)) :
    ReachesAt onExit pc nextPc P Q :=
  @ReachesAtG.bupd_right SepProp hoareIpmLogic arm64ExecHoareArch onExit pc nextPc P Q h

/-- Chain a single-exit `ReachesAt` prefix into an arbitrary `Reaches` continuation. -/
theorem to_reaches {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h1 : ReachesAt onExit pc nextPc P Q)
    (h2 : Reaches onExit nextPc Q post) :
    Reaches onExit pc P post :=
  @ReachesAtG.to_reaches SepProp hoareIpmLogic arm64ExecHoareArch onExit pc nextPc P Q post h1 h2

/-- Introduce exclusive step-fuel (`exclFuel k`) into a `ReachesAt` precondition for termination proofs. -/
theorem intro_exclFuel {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp}
    (h : ∀ k : Nat, ReachesAt onExit pc nextPc (exclFuel k ∗ P) Q) :
    ReachesAt onExit pc nextPc P Q :=
  Reaches.intro_exclFuel h

/-- Single-instruction `ReachesAt` rule driven by the pure instruction evaluator `evalPureInstr?`. -/
theorem of_evalPureInstr {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    ReachesAt onExit pc nextPc (codeAt pc (leBytes32 word) ∗ regsOwn rb) (regsOwn rb') :=
  Reaches.step_evalPureInstr halign hdec heval

end ReachesAt

/-! ## Persistent-Code-Context Continuation Combinators (`*_in_ctx`) -/

namespace Reaches

/-- Execute a pure/branching instruction from persistent code context `ctx` (`ctx ⊢ codeAt pc ...`)
    with arbitrary frame `R`, continuing from `(nextPc, rb')`. -/
theorem step_pure_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [hpers : SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  @ExecHoareArch.step_code_regs_in_ctx SepProp hoareIpmLogic arm64ExecHoareArch
    onExit pc nextPc ctx R (leBytes32 word) rb rb' post hpers hcode
    (step_evalPureInstr halign hdec heval) hcont

/-- Execute a memory-reading instruction (`LDR`, `LDP`, `LDRB`, `LDRH`, `LDRSW`, `LDR` literal,
    `LDR Qn`, etc.) from persistent code context `ctx` with frame `R`. -/
theorem step_mem_read_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [hpers : SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      s.mem.canRead addr bs.length = true →
      s.mem.readBytes addr bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo addr dq bs ∗ R) post)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ R) post :=
  @ExecHoareArch.step_code_regs_res_in_ctx SepProp hoareIpmLogic arm64ExecHoareArch
    onExit pc nextPc ctx (ptsTo addr dq bs) (ptsTo addr dq bs) R (leBytes32 word) rb rb' post
    hpers hcode (step_mem_read halign hdec heval h_not_svc) hcont

/-- Execute a memory-reading instruction across `ptsToUninit addr len` from persistent code
    context `ctx` with frame `R` by materializing the underlying byte slice `bs` (`bs.length = len`),
    stepping via `step_mem_read`, and demoting `ptsTo addr .full bs` back to
    `ptsToUninit addr len`. -/
theorem step_mem_read_uninit_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [hpers : SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb : MachineRegs}
    {addr : BitVec 64} (len : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ bs : List (BitVec 8), bs.length = len →
      ∃ rb' : MachineRegs,
        (∀ s : State,
          s.status = .Running →
          s.pc = pc →
          MachineRegs.ofState s = rb →
          s.mem.canRead addr len = true →
          s.mem.readBytes addr len = bs →
          (∀ (i : Nat) (hi : i < bs.length),
            s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
          let s' := execInstPure inst s
          s'.status = .Running ∧
          s'.pc = nextPc ∧
          MachineRegs.ofState s' = rb' ∧
          s'.mem = s.mem ∧
          s'.tpidrEl0 = s.tpidrEl0 ∧
          s'.brkStart = s.brkStart ∧
          s'.brk = s.brk ∧
          s'.physMemAvail = s.physMemAvail ∧
          s'.fs = s.fs ∧
          s'.trace = s.trace ∧
          s'.sigActions = s.sigActions ∧
          s'.sigAltStack = s.sigAltStack ∧
          s'.sigMask = s.sigMask ∧
          s'.sigPending = s.sigPending ∧
          s'.exclFails = s.exclFails) ∧
        Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsToUninit addr len ∗ R) post)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr len ∗ R) post := by
  refine @ExecHoareArch.step_code_regs_uninit_read_in_ctx SepProp hoareIpmLogic arm64ExecHoareArch
    onExit pc nextPc ctx R (leBytes32 word) rb addr len post hpers hcode (fun bs hbs => ?_)
  obtain ⟨rb', heval, hcont⟩ := hstep bs hbs
  refine ⟨rb', step_mem_read halign hdec (fun s hst hpc hrb hcr hrd hr8 => ?_) h_not_svc, hcont⟩
  rw [hbs] at hcr hrd
  exact heval s hst hpc hrb hcr hrd hr8

/-- Execute a memory-writing instruction (`STR`, `STP`, `STRB`, `STRH`, `STR Qn`, etc.) into
    `ptsToUninit addr newBs.length` from persistent code context `ctx` with frame `R`. -/
theorem step_mem_write_uninit_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [hpers : SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {newBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      s.mem.canWrite addr newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes addr newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo addr .full newBs ∗ R) post)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr newBs.length ∗ R) post :=
  @ExecHoareArch.step_code_regs_res_in_ctx SepProp hoareIpmLogic arm64ExecHoareArch
    onExit pc nextPc ctx (ptsToUninit addr newBs.length) (ptsTo addr .full newBs) R
    (leBytes32 word) rb rb' post hpers hcode
    (step_mem_write_uninit halign hdec heval h_not_svc) hcont

/-- Execute a memory-writing instruction into `ptsTo addr .full oldBs` from persistent code
    context `ctx` with frame `R`. -/
theorem step_mem_write_ptsTo_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [hpers : SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {oldBs newBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      s.mem.canWrite addr newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes addr newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo addr .full newBs ∗ R) post)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr .full oldBs ∗ R) post :=
  @ExecHoareArch.step_code_regs_ptsTo_write_in_ctx SepProp hoareIpmLogic arm64ExecHoareArch
    onExit pc nextPc ctx R (leBytes32 word) rb rb' addr oldBs newBs post hpers hcode hlen
    (step_mem_write_uninit halign hdec heval h_not_svc) hcont

/-- Execute `MRS Xt, TPIDR_EL0` from persistent code context `ctx` with frame `R`. -/
theorem step_mrs_tpidr_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [hpers : SepPersistent ctx]
    {word : BitVec 32} {rt : Reg} {rb : MachineRegs} {dq : Dfrac} {tp : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt))
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn (rb.writeReg64 rt tp) ∗ tpidrOwn dq tp ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ tpidrOwn dq tp ∗ R) post :=
  @ExecHoareArch.step_code_regs_res_in_ctx SepProp hoareIpmLogic arm64ExecHoareArch
    onExit pc (pc + 4#64) ctx (tpidrOwn dq tp) (tpidrOwn dq tp) R (leBytes32 word)
    rb (rb.writeReg64 rt tp) post hpers hcode (step_mrs_tpidr halign hdec) hcont

/-- Execute `MSR TPIDR_EL0, Xt` from persistent code context `ctx` with frame `R`. -/
theorem step_msr_tpidr_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [hpers : SepPersistent ctx]
    {word : BitVec 32} {rt : Reg} {rb : MachineRegs} {oldTp : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg false 0x5e82#15 rt))
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn rb ∗ tpidrOwn .full (rb.readReg64 rt) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ tpidrOwn .full oldTp ∗ R) post :=
  @ExecHoareArch.step_code_regs_res_in_ctx SepProp hoareIpmLogic arm64ExecHoareArch
    onExit pc (pc + 4#64) ctx (tpidrOwn .full oldTp) (tpidrOwn .full (rb.readReg64 rt)) R
    (leBytes32 word) rb rb post hpers hcode (step_msr_tpidr halign hdec) hcont

/-- Name the current register bank `rb` inside a `Reaches` goal (`apply Reaches.with_cur_regs;
    intro r`) without rewriting or duplicating the register-update expression. -/
theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  @ExecHoareArch.with_cur_regs SepProp hoareIpmLogic arm64ExecHoareArch
    onExit pc ctx rest rb post h

end Reaches

end AtomSep
