/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct

/-!
# Constant-Time Leak Corpus Regression Tests & Step-Bounded Simulator (`ProofLib.Testing.Effects.LeakCorpusTests`)

Concrete AArch64 negative and positive regression proofs against `Specs.Dsl.Ct`, paired with a
standalone computable step-bounded self-simulator for `subroutine_ct_declass_with` under
`EnvModel.noSyscalls`:

1. **Secret-indexed table lookup (`LDRB W0, [X0, X1]; RET`)**: `HasTraceDivergence` and
   `¬ ComputesCT` under both `.classicCt` and `.armFeatDit .callerEnabled`.
2. **Secret-dependent division (`UDIV X0, X0, X1; RET`)**: `HasTraceDivergence` and
   `¬ ComputesCT` even under `.classicCt`.
3. **Early-exit 2-word compare (`CMP; B.NE; CMP; B.NE; ...`)**: rejected by `ComputesCTDeclass`
   (for all `sites : CutMap`) even when 1-bit equality is declassified.
4. **Pre-cut leak & bijection-output post-cut leak (`leak c s = [.bytes (bvToLeBytes (s ^^^ c) 8)]`)**:
   both `TBNZ; NOP; EOR; RET` (pre-cut) and `EOR; TBNZ; NOP; RET` (post-cut branching on the
   secret pre-image register `X0` rather than reconstructing from declassified `X2`) are rejected
   by `ComputesCTDeclass` for all `sites : CutMap`, even though `s ↦ s ^^^ c` is a bijection whose
   declassification fibers are singletons. (Contrast: a routine that genuinely reconstructs `s`
   from declassified `y` and public `c` passes because a 1×-time simulator can run that inversion.)
5. **`MRS XZR, NZCV` after secret `CMP X0, #0`**: `HasTraceDivergence` and `¬ ComputesCT` under
   `.armFeatDit .callerEnabled` (`MRS` is outside Arm's `FEAT_DIT` allowlist).
6. **`DitPolicy.selfEnabled` contract**:
   - Touching secret data before `MSR DIT, #1` is rejected (`HasTraceDivergence` and `¬ ComputesCT`).
   - Enabling `MSR DIT, #1` before touching secret data is accepted (`ComputesCT ∧ TotalOnSecrets`).
   - Clearing `PSTATE.DIT = 0` on return when entered with `DIT = 1` is rejected (`¬ ComputesCT`).
7. **Public-operand bitwise `FMOV D0, X0`**: accepted (`ComputesCT ∧ TotalOnSecrets`) under strict
   `.armFeatDit .callerEnabled` because `.nonDit [p]` depends only on public `p`.
8. **Standalone computable step-bounded simulator (`simNoSyscalls`)**: reproduces the exact
   `ctTrace?` of any real `EnvModel.noSyscalls` run in the exact same number of instruction steps
   (`∀ fuel ≥ k, simNoSyscalls model sites st₀ (leak p s) fuel = some (t_real, k)`) whenever the
   return address `cenv.lr` is non-executable; accompanied by `simNoSyscalls_early_stop_when_lr_eq_entry`
   witnessing why non-executable `cenv.lr` is required under the current `CallEnvOk`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.LeakCorpusTests

open Arm64 Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Concrete Memory, Entry-State, and Instruction-Step Helpers -/

/-- Little-endian byte encoding of a list of 32-bit AArch64 instruction words. -/
def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap fun w =>
    [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- Memory mapping `[codeBase, codeBase + code.length)` as `Perm.rx` (and unmapped elsewhere). -/
def mkCodeMem (codeBase : BitVec 64) (code : List (BitVec 8)) : Memory :=
  ⟨fun a =>
    let off := (a - codeBase).toNat
    if h : off < code.length then
      some (some (Perm.rx, VmMeta.defaultMeta), code[off]'h)
    else
      none⟩

/-- Memory mapping `[codeBase, codeBase + code.length)` as `Perm.rx` and
    `[rwBase, rwBase + rwLen)` as `Perm.rw` zero-initialized bytes (assuming disjointness). -/
def mkCodeAndRwMem (codeBase : BitVec 64) (code : List (BitVec 8))
    (rwBase : BitVec 64) (rwLen : Nat) : Memory :=
  ⟨fun a =>
    let off := (a - codeBase).toNat
    if h : off < code.length then
      some (some (Perm.rx, VmMeta.defaultMeta), code[off]'h)
    else if (a - rwBase).toNat < rwLen then
      some (some (Perm.rw, VmMeta.defaultMeta), 0#8)
    else
      none⟩

/-- Concrete well-formed Linux entry state at `entry_pc` with given `cenv`, register file, and memory. -/
def mkEntryState (cenv : CallEnv) (entry_pc : BitVec 64) (regs : RegFile) (mem : Memory) : State :=
  { regs := regs.write 30#5 cenv.lr
    vregs := VRegFile.empty
    sp := cenv.sp
    pc := entry_pc
    pstate := PState.zero
    mem := mem
    tpidrEl0 := cenv.tpidrEl0
    fpsr := 0#32
    dit := cenv.dit
    exclFails := cenv.exclFails
    status := .Running
    os := {} }

/-- Standard external calling environment (`sp = 0x7000`, non-executable `lr = 0xdead0000`). -/
def stdCallEnv (dit : Bool) : CallEnv where
  sp := 0x7000#64
  lr := 0xdead0000#64
  tpidrEl0 := 0#64
  dit := dit
  exclFails := []

/-- Standard code base address for corpus snippets. -/
def codeBase : BitVec 64 := 0x1000#64

/-- Standard 256-byte table base address for Test 1. -/
def tableBase : BitVec 64 := 0x2000#64

private theorem heap_union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

private theorem heap_disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ _ _ hp => by rcases hp with ⟨hp, _⟩ | ⟨_, hp⟩ <;> cases hp⟩

private theorem heap_empty_matches (m : Memory) : Heap.empty.Matches m := by
  constructor
  · intro _ _ h; cases h
  · exact ⟨⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩,
      fun _ => ⟨0, fun _ _ => rfl⟩,
      fun _ _ _ _ h => by cases h⟩

private theorem pure_sep_iff (φ : Prop) (R : SepProp) (m : Memory) :
    (m ⊨ ⌜φ⌝ ∗ R) ↔ φ ∧ (m ⊨ R) := by
  constructor
  · rintro ⟨h, ⟨h1, h2, _, heq, ⟨he1, hφ⟩, hr⟩, hm⟩
    subst he1; rw [heap_union_empty_left] at heq; rw [heq] at hm
    exact ⟨hφ, h2, hr, hm⟩
  · rintro ⟨hφ, h2, hr, hm⟩
    exact ⟨h2, ⟨Heap.empty, h2, heap_disjoint_empty_left h2,
      (heap_union_empty_left h2).symm, ⟨rfl, hφ⟩, hr⟩, hm⟩

private theorem sep_pure_emp {m : Memory} {P : Prop} (h : P) :
    m ⊨ (⌜P⌝ : SepProp) ∗ emp :=
  (pure_sep_iff P emp m).2 ⟨h, Heap.empty, rfl, heap_empty_matches m⟩

private theorem sep_pure_elim {m : Memory} {P : Prop} {R : SepProp}
    (h : m ⊨ (⌜P⌝ : SepProp) ∗ R) : P :=
  ((pure_sep_iff P R m).1 h).1

private theorem sep_pure_update {m : Memory} {P Q : Prop} {R : SepProp}
    (h : m ⊨ (⌜P⌝ : SepProp) ∗ R) (hQ : Q) :
    m ⊨ (⌜Q⌝ : SepProp) ∗ R :=
  (pure_sep_iff Q R m).2 ⟨hQ, ((pure_sep_iff P R m).1 h).2⟩

private theorem subroutineOutcomeWith_stop {abi : AbiPolicy} {α : Type} {spec : Spec α}
    {x : α} {R : SepProp} {s0 sf : State}
    (h : SubroutineOutcomeWith abi spec x R s0 sf) : SubroutineStop s0 sf := by
  rcases h with ⟨hr, _, _⟩ | ⟨hp, _⟩ | ⟨c, he, _⟩ | ⟨ho, _⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl ⟨c, he⟩))
  · exact Or.inr (Or.inr (Or.inr ho))

private theorem codeBytesLoaded_mkCodeMem (base : BitVec 64) (code : List (BitVec 8))
    (hlen : code.length < 2 ^ 64) :
    CodeBytesLoaded base code (mkCodeMem base code) := by
  intro i hi
  have hoff : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have hsub : base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i := by bv_omega
    rw [hsub, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hi hlen)
  simp only [mkCodeMem, Mem.perm, Mem.isLazyFree, Mem.read8, hoff, hi, ↓reduceDIte]
  exact ⟨trivial, rfl, trivial⟩

private theorem userVaMapped_mkCodeMem (base : BitVec 64) (code : List (BitVec 8))
    (hbase : base.toNat + code.length < USER_VA_LIMIT) :
    UserVaMapped (mkCodeMem base code) := by
  intro a hm
  by_cases hlt : (a - base).toNat < code.length
  · have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hsum : base.toNat + (a - base).toNat < 2 ^ 64 := by omega
    have ha : a = base + (a - base) := by bv_omega
    rw [ha, BitVec.toNat_add, Nat.mod_eq_of_lt hsum]
    omega
  · simp only [mkCodeMem, Mem.perm, hlt, ↓reduceDIte, Option.mapped] at hm
    cases hm

private theorem fetchMem_of_codeBytesLoaded {prog : Program} {m : Memory} {base : BitVec 64}
    {code : List (BitVec 8)} (hcode : CodeBytesLoaded base code m)
    {off : Nat} (halign : (base + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hbound : off + 3 < code.length)
    {inst : Instr}
    (hdec : decode ((code[off + 3]'(by omega)) ++ (code[off + 2]'(by omega)) ++
                    (code[off + 1]'(by omega)) ++ (code[off]'(by omega))) = some inst) :
    prog.fetchMem m (base + BitVec.ofNat 64 off) = some inst := by
  have h0 := hcode off (by omega)
  have h1 := hcode (off + 1) (by omega)
  have h2 := hcode (off + 2) (by omega)
  have h3 := hcode (off + 3) (by omega)
  have ha0 : base + BitVec.ofNat 64 off + 0#64 = base + BitVec.ofNat 64 off := by bv_omega
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hb1 : base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hb2 : base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hexec : m.canExec (base + BitVec.ofNat 64 off) 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, ha1, hb1, hb2, h0.1, h1.1, h2.1, h3.1]
    rfl
  unfold CpuProgram.fetchMem
  simp only [halign, ne_eq, not_true_eq_false, ↓reduceIte, hexec, Bool.not_true, Bool.false_eq_true,
    Mem.read32, ha0, ha1, ha2, ha3, h0.2.2, h1.2.2, h2.2.2, h3.2.2, hdec]

private theorem fetchMem_mkCodeMem_none {prog : Program} {base : BitVec 64}
    {code : List (BitVec 8)} {pc : BitVec 64}
    (hout : ¬ (pc - base).toNat < code.length) :
    prog.fetchMem (mkCodeMem base code) pc = none := by
  unfold CpuProgram.fetchMem
  split
  · rfl
  · have hno : (mkCodeMem base code).canExec pc 4 = false := by
      simp only [Mem.canExec, Mem.allPerm, mkCodeMem, Mem.perm, hout, ↓reduceDIte]
      rfl
    simp only [hno, Bool.not_false, ↓reduceIte]

private theorem mkEntryState_ctEntryOk {model : LeakageModel} {code : List (BitVec 8)}
    {cenv : CallEnv} {regs : RegFile}
    (hsp : (cenv.sp &&& 0b1111#64) = 0#64)
    (hdit : model.entryDit cenv.dit)
    (hlen : code.length < 2 ^ 64)
    (hva : codeBase.toNat + code.length < USER_VA_LIMIT) :
    CtEntryOk model (CodeBytesLoaded codeBase code) codeBase WellFormedEntry cenv
      (mkEntryState cenv codeBase regs (mkCodeMem codeBase code)) := by
  refine ⟨⟨rfl, rfl, by simp [mkEntryState, CpuState.spAligned, hsp]⟩, ?_, hdit,
    ⟨userVaMapped_mkCodeMem codeBase code hva,
     ⟨by simp only [mkEntryState, CpuState.sigPending, CpuState.sigMask]; decide,
      by simp only [mkEntryState, CpuState.sigPending]; decide⟩,
     ⟨rfl, rfl, rfl⟩⟩,
    codeBytesLoaded_mkCodeMem codeBase code hlen⟩
  simp [CallEnv.ofState, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]

private theorem step_noSyscalls_det {s s₁ s₂ : State}
    (h₁ : Step Program.noSyscalls s s₁) (h₂ : Step Program.noSyscalls s s₂)
    (hnotSvc : s₁.status ≠ .Exception "unmodeled syscall (svc)" ∨
               s₂.status ≠ .Exception "unmodeled syscall (svc)" := by
      first
      | exact Or.inr (by intro h; cases h)
      | exact Or.inl (by intro h; cases h)
      | exact Or.inr (by simp_all)
      | exact Or.inl (by simp_all)) :
    s₁ = s₂ := by
  cases h₁ with
  | exec _ hf₁ hns₁ =>
    cases h₂ with
    | exec _ hf₂ _ => rw [hf₁] at hf₂; cases hf₂; rfl
    | exec_svc _ hf₂ _ => rw [hf₁] at hf₂; cases hf₂; exact absurd rfl hns₁
    | halt_unmapped _ hf₂ => rw [hf₁] at hf₂; cases hf₂
  | exec_svc _ hf₁ hsvc₁ =>
    cases h₂ with
    | exec _ hf₂ hns₂ => rw [hf₁] at hf₂; cases hf₂; exact absurd rfl hns₂
    | exec_svc _ hf₂ hsvc₂ =>
      rcases hsvc₁ with ⟨r₁, sve₁, hr₁, _, hs₁⟩
      rcases hsvc₂ with ⟨r₂, sve₂, hr₂, _, hs₂⟩
      simp only [Program.noSyscalls, Program.pureWithSvc, CpuProgram.ofSvc,
        Syscall.none, Syscall.dispatch, List.find?_nil] at hr₁ hr₂
      subst hr₁ hr₂ hs₁ hs₂
      rcases hnotSvc with h | h <;> exact absurd rfl h
    | halt_unmapped _ hf₂ => rw [hf₁] at hf₂; cases hf₂
  | halt_unmapped _ hf₁ =>
    cases h₂ with
    | exec _ hf₂ _ => rw [hf₁] at hf₂; cases hf₂
    | exec_svc _ hf₂ _ => rw [hf₁] at hf₂; cases hf₂
    | halt_unmapped _ _ => rfl

private theorem ctTrace?_cons (e : Effect) (es : List Effect) :
    ctTrace? (e :: es) =
      match ctEffect? e, ctTrace? es with
      | some e', some es' => some (e' :: es')
      | _, _ => none := by
  unfold ctTrace?
  cases he : ctEffect? e with
  | none => simp [List.mapM_cons, he]
  | some e' =>
    cases hes : es.mapM ctEffect? with
    | none => simp [List.mapM_cons, he, hes]
    | some es' => simp [List.mapM_cons, he, hes]

/-- Step-counted first-stop traced execution under `model` and `prog`. -/
inductive StepsCounted (model : LeakageModel) (prog : Program) (stop : State → Prop) :
    State → State → List Effect → Nat → Prop where
  | done {s : State} (hstop : stop s) :
      StepsCounted model prog stop s s [] 0
  | step {s1 s2 s3 : State} {tr : List Effect} {k : Nat}
      (hnot : ¬ stop s1)
      (hstep : Step prog s1 s2)
      (hrest : StepsCounted model prog stop s2 s3 tr k) :
      StepsCounted model prog stop s1 s3 (model.stepEffects prog s1 s2 ++ tr) (k + 1)

private theorem modelStepReaches_noSyscalls_agrees_with_stepsUntilTrace
    {model : LeakageModel} {done : State → List Effect → Prop}
    {st s sf : State} {hist tr : List Effect}
    (hdone_stop : ∀ sf' tr', done sf' tr' → SubroutineStop st sf')
    (hreach : ModelStepReaches model EnvModel.noSyscalls () done s hist)
    (hsteps : StepsUntilTrace model EnvModel.noSyscalls () (SubroutineStop st) hist s sf tr)
    (hnoexec : Returned st sf → Program.noSyscalls.fetchMem sf.mem sf.pc = none) :
    done sf (hist ++ tr) := by
  induction hsteps with
  | done hstop =>
    rename_i sCur
    rw [List.append_nil]
    cases hreach with
    | here hdone => exact hdone
    | step hrun _ hnext =>
      have hret : Returned st sCur := by
        rcases hstop with hr | hp | ⟨_, he⟩ | ho
        · exact hr
        · rw [hrun] at hp; cases hp
        · rw [hrun] at he; cases he
        · rw [hrun] at ho; cases ho
      have hhalt : Step Program.noSyscalls sCur { sCur with status := .Halted } :=
        Step.halt_unmapped hrun (hnoexec hret)
      have hr' := hnext { sCur with status := .Halted } hhalt
      cases hr' with
      | here hdone' =>
        rcases hdone_stop _ _ hdone' with ⟨_, _, hst⟩ | hp | ⟨_, he⟩ | ho
        · cases hst
        · cases hp
        · cases he
        · cases ho
      | step hrun' _ _ => cases hrun'
  | step hnot h1 _ ih =>
    cases hreach with
    | here hdone => exact absurd (hdone_stop _ _ hdone) hnot
    | step _ _ hnext =>
      have hres := ih (hnext _ h1) hnoexec
      simpa only [List.append_assoc] using hres

private theorem modelStepEffects_dit_covered {model : LeakageModel} {prog : Program}
    {s s' : State} {inst : Instr} {base : List Effect}
    (hf : prog.fetchMem s.mem s.pc = some inst)
    (hdit : s.dit = true)
    (hcov : isDitCovered inst = true)
    (hbase : instEffectsBase s s' inst = base)
    (hnoNonDit : base.filter isNotNonDit = base) :
    model.stepEffects prog s s' = Effect.pc s.pc :: base := by
  have he : Arm64.stepEffects prog s s' = Effect.pc s.pc :: base := by
    simp only [Arm64.stepEffects, hf, instEffects, hdit, hcov, hbase, Bool.and_true, ↓reduceIte]
  cases model with
  | armFeatDit _ => exact he
  | armFeatDitPlusFmov _ =>
    unfold LeakageModel.stepEffects
    dsimp only
    rw [he]
    split
    · simp only [List.filter, isNotNonDit, hnoNonDit]
    · rfl
  | classicCt =>
    unfold LeakageModel.stepEffects
    dsimp only
    rw [he]
    simp only [List.filter, isNotNonDit, hnoNonDit]

/-- Bridge: any `HasTraceDivergence` witness under `EnvModel.noSyscalls` immediately refutes
    `ComputesCT` (regardless of `f` and `abi`). -/
theorem hasTraceDivergence_not_computesCT
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hdiv : HasTraceDivergence model EnvModel.noSyscalls codeLoaded entry_pc
              enc.validLayout enc.pre entryInv) :
    ¬ ComputesCT model EnvModel.noSyscalls codeLoaded entry_pc f enc abi entryInv := by
  intro hct
  rcases hdiv with ⟨oracle, cenv, envPub, loc, p, s₁, s₂, R₁, R₂, st₁, st₂, sf₁, sf₂,
    tr₁, tr₂, t₁, t₂, hval, hlay, hok₁, hpub₁, hpre₁, hok₂, hpub₂, hpre₂,
    hsteps₁, hsteps₂, hnoex₁, hnoex₂, htr₁, htr₂, hneq⟩
  have ⟨trace, _, _, hall⟩ := hct.2 oracle hval cenv envPub loc p hlay
  have hreach₁ := hall s₁ R₁ st₁ hok₁ hpub₁ hpre₁
  have hreach₂ := hall s₂ R₂ st₂ hok₂ hpub₂ hpre₂
  have hdone₁ := modelStepReaches_noSyscalls_agrees_with_stepsUntilTrace
    (fun _ _ hd => subroutineOutcomeWith_stop hd.1) hreach₁ hsteps₁ hnoex₁
  have hdone₂ := modelStepReaches_noSyscalls_agrees_with_stepsUntilTrace
    (fun _ _ hd => subroutineOutcomeWith_stop hd.1) hreach₂ hsteps₂ hnoex₂
  simp only [List.nil_append] at hdone₁ hdone₂
  have h1 : t₁ = trace := by rw [hdone₁.2.2.2] at htr₁; exact Option.some.inj htr₁.symm
  have h2 : t₂ = trace := by rw [hdone₂.2.2.2] at htr₂; exact Option.some.inj htr₂.symm
  exact hneq (h1.trans h2.symm)

private theorem condBranchInfo?_step_and_effects
    {model : LeakageModel} {prog : Program} {s : State} {inst : Instr}
    {actual : Bool} {offset : BitVec 64}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hbr : condBranchInfo? s inst = some (actual, offset)) :
    let s' := if actual then s.setPC (s.pc + offset) else s.advancePC
    Step prog s s' ∧
    forcedBranchEffects model s s' inst actual = model.stepEffects prog s s' := by
  cases inst with
  | bCond cond off =>
    simp only [condBranchInfo?, Option.some.injEq, Prod.mk.injEq] at hbr
    rcases hbr with ⟨hact, hoff⟩
    subst hact hoff
    have hstep : Step prog s
        (if ConditionHolds cond s.pstate then s.setPC (s.pc + off) else s.advancePC) := by
      simpa only [execInstPure] using Step.exec hrun hfetch (fun h => by cases h)
    refine ⟨hstep, ?_⟩
    cases model <;>
      simp only [forcedBranchEffects, LeakageModel.stepEffects, Arm64.stepEffects, hfetch,
        instEffects, instEffectsBase, isDitCovered, Bool.and_true, isBitwiseFmovAt,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · cases s.dit
      · cases nonDitDataVals s _ (.bCond cond off) [.branch (ConditionHolds cond s.pstate)] <;> rfl
      · rfl
    · cases s.dit
      · cases nonDitDataVals s _ (.bCond cond off) [.branch (ConditionHolds cond s.pstate)] <;> rfl
      · rfl
    · cases s.dit
      · cases nonDitDataVals s _ (.bCond cond off) [.branch (ConditionHolds cond s.pstate)] <;>
          simp [List.filter, isNotNonDit]
      · simp [List.filter, isNotNonDit]
  | cbz w isNonZero rt off =>
    simp only [condBranchInfo?, Option.some.injEq, Prod.mk.injEq] at hbr
    rcases hbr with ⟨hact, hoff⟩
    subst hact hoff
    have hstep : Step prog s
        (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64)
         then s.setPC (s.pc + off) else s.advancePC) := by
      simpa only [execInstPure] using Step.exec hrun hfetch (fun h => by cases h)
    refine ⟨hstep, ?_⟩
    cases model <;>
      simp only [forcedBranchEffects, LeakageModel.stepEffects, Arm64.stepEffects, hfetch,
        instEffects, instEffectsBase, isDitCovered, Bool.and_true, isBitwiseFmovAt,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · cases s.dit
      · cases nonDitDataVals s _ (.cbz w isNonZero rt off) _ <;> rfl
      · rfl
    · cases s.dit
      · cases nonDitDataVals s _ (.cbz w isNonZero rt off) _ <;> rfl
      · rfl
    · cases s.dit
      · cases nonDitDataVals s _ (.cbz w isNonZero rt off) _ <;> simp [List.filter, isNotNonDit]
      · simp [List.filter, isNotNonDit]
  | tbz w isNonZero rt bitPos off =>
    simp only [condBranchInfo?, Option.some.injEq, Prod.mk.injEq] at hbr
    rcases hbr with ⟨hact, hoff⟩
    subst hact hoff
    have hstep : Step prog s
        (if ((s.readReg64 rt).getLsbD bitPos == isNonZero)
         then s.setPC (s.pc + off) else s.advancePC) := by
      simpa only [execInstPure] using Step.exec hrun hfetch (fun h => by cases h)
    refine ⟨hstep, ?_⟩
    cases model <;>
      simp only [forcedBranchEffects, LeakageModel.stepEffects, Arm64.stepEffects, hfetch,
        instEffects, instEffectsBase, isDitCovered, Bool.and_true, isBitwiseFmovAt,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · cases s.dit
      · cases nonDitDataVals s _ (.tbz w isNonZero rt bitPos off) _ <;> rfl
      · rfl
    · cases s.dit
      · cases nonDitDataVals s _ (.tbz w isNonZero rt bitPos off) _ <;> rfl
      · rfl
    · cases s.dit
      · cases nonDitDataVals s _ (.tbz w isNonZero rt bitPos off) _ <;> simp [List.filter, isNotNonDit]
      · simp [List.filter, isNotNonDit]
  | _ => cases hbr

/-- On a real (`splice = false`) `EnvModel.noSyscalls` run, `DeclassReaches` agrees exactly with
    first-stop `StepsCounted` regardless of `sites : CutMap`. -/
theorem declassReaches_real_agrees_with_stepsCounted
    {model : LeakageModel} {sites : CutMap} {done : State → List Effect → Prop}
    {st s sf : State} {vs : List Declass} {hist tr : List Effect} {k : Nat}
    (hdone_stop : ∀ sf' tr', done sf' tr' → SubroutineStop st sf')
    (hreach : DeclassReaches model EnvModel.noSyscalls () sites false done vs s hist)
    (hsteps : StepsCounted model Program.noSyscalls (SubroutineStop st) s sf tr k)
    (hnoexec : Returned st sf → Program.noSyscalls.fetchMem sf.mem sf.pc = none) :
    done sf (hist ++ tr) := by
  induction hsteps generalizing vs hist with
  | done hstop =>
    rename_i sCur
    rw [List.append_nil]
    cases hreach with
    | here hdone => exact hdone
    | stepNormal hrun _ _ hnext =>
      have hret : Returned st sCur := by
        rcases hstop with hr | hp | ⟨_, he⟩ | ho
        · exact hr
        · rw [hrun] at hp; cases hp
        · rw [hrun] at he; cases he
        · rw [hrun] at ho; cases ho
      have hr' := hnext { sCur with status := .Halted } (Step.halt_unmapped hrun (hnoexec hret))
      cases hr' with
      | here hdone' =>
        rcases hdone_stop _ _ hdone' with ⟨_, _, hst⟩ | hp | ⟨_, he⟩ | ho
        · cases hst
        · cases hp
        · cases he
        · cases ho
      | stepNormal hrun' _ _ _ => cases hrun'
      | stepValue hrun' _ _ _ _ => cases hrun'
      | stepBranch hrun' _ _ _ _ _ => cases hrun'
    | stepValue hrun _ hact _ hnext =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hact
      rcases hact with ⟨_, hsCut⟩
      have hret : Returned st sCur := by
        rcases hstop with hr | hp | ⟨_, he⟩ | ho
        · exact hr
        · rw [hrun] at hp; cases hp
        · rw [hrun] at he; cases he
        · rw [hrun] at ho; cases ho
      have hr' := hnext { sCur with status := .Halted } (by
        rw [hsCut]; exact Step.halt_unmapped hrun (hnoexec hret))
      cases hr' with
      | here hdone' =>
        rcases hdone_stop _ _ hdone' with ⟨_, _, hst⟩ | hp | ⟨_, he⟩ | ho
        · cases hst
        · cases hp
        · cases he
        · cases ho
      | stepNormal hrun' _ _ _ => cases hrun'
      | stepValue hrun' _ _ _ _ => cases hrun'
      | stepBranch hrun' _ _ _ _ _ => cases hrun'
    | stepBranch hrun _ hfetch _ _ _ =>
      have hret : Returned st sCur := by
        rcases hstop with hr | hp | ⟨_, he⟩ | ho
        · exact hr
        · rw [hrun] at hp; cases hp
        · rw [hrun] at he; cases he
        · rw [hrun] at ho; cases ho
      have hnone := hnoexec hret
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hfetch
      rw [hnone] at hfetch
      cases hfetch
  | step hnot hstep _ ih =>
    cases hreach with
    | here hdone => exact absurd (hdone_stop _ _ hdone) hnot
    | stepNormal _ _ _ hnext =>
      have hres := ih (hnext _ hstep) hnoexec
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hres
      simpa only [List.append_assoc] using hres
    | stepValue _ _ hact _ hnext =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hact
      rcases hact with ⟨_, hsCut⟩
      subst hsCut
      have hres := ih (hnext _ hstep) hnoexec
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hres
      simpa only [List.append_assoc] using hres
    | stepBranch hrun _ hfetch hbr hchk hnext =>
      have hact := hchk rfl
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hfetch
      have ⟨hstep', heff'⟩ := condBranchInfo?_step_and_effects (model := model) hrun hfetch hbr
      have heq := step_noSyscalls_det hstep' hstep (Or.inl (by
        split <;> simp [CpuState.setPC, CpuState.advancePC, hrun]))
      rw [← hact] at hnext
      dsimp only at hnext
      rw [heff', heq] at hnext
      have hres := ih hnext hnoexec
      simpa only [List.append_assoc] using hres

/-! ### Bit-0 Preservation Helper for Splicing Even-Byte Payloads -/

private theorem bvWriteLeBytes_lsb0_false {v : BitVec 64} {bs : List (BitVec 8)}
    (hv : v.getLsbD 0 = false) (hbs : ∀ b ∈ bs, b.getLsbD 0 = false) :
    (bvWriteLeBytes v bs).getLsbD 0 = false := by
  cases bs with
  | nil => exact hv
  | cons b rest =>
    unfold bvWriteLeBytes
    have hb : b.getLsbD 0 = false := hbs b (List.mem_cons_self ..)
    have hshift : (bvWriteLeBytes (v >>> 8) rest <<< 8).getLsbD 0 = false := by
      simp
    have hze : (b.zeroExtend 64).getLsbD 0 = b.getLsbD 0 := by
      simp
    rw [BitVec.getLsbD_or, hshift, hze, hb]; rfl

private theorem byteLoc_writeAt?_preserves_x0_lsb_false {addrState s s' : State} {loc : ByteLoc}
    {bs : List (BitVec 8)}
    (hx0 : (s.readReg64 Reg.x0).getLsbD 0 = false)
    (hbs : ∀ b ∈ bs, b.getLsbD 0 = false)
    (hw : loc.writeAt? addrState s bs = some s') :
    (s'.readReg64 Reg.x0).getLsbD 0 = false := by
  cases loc with
  | gpr idx =>
    unfold ByteLoc.writeAt? at hw
    dsimp only at hw
    split at hw
    · cases hw
      by_cases h0 : idx = 0#5
      · subst h0
        simp only [CpuState.readReg64, CpuState.writeReg64,
          show (0#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
          RegFile.read, RegFile.write]
        exact bvWriteLeBytes_lsb0_false hx0 hbs
      · have hne : (0#5 : BitVec 5) ≠ idx := fun heq => h0 heq.symm
        simp only [CpuState.readReg64, CpuState.writeReg64] at hx0 ⊢
        by_cases h31 : (idx == 31#5) = true
        · simp only [h31, ↓reduceIte]; exact hx0
        · simp only [h31, Bool.false_eq_true, ↓reduceIte, RegFile.read, RegFile.write, hne]
          exact hx0
    · cases hw
  | vreg idx =>
    unfold ByteLoc.writeAt? at hw
    dsimp only at hw
    split at hw
    · cases hw; exact hx0
    · cases hw
  | memReg base off =>
    unfold ByteLoc.writeAt? at hw
    dsimp only at hw
    split at hw
    · cases hw; exact hx0
    · cases hw

private theorem mem_take_drop {α : Type} {xs : List α} {off len : Nat} {x : α}
    (h : x ∈ (xs.drop off).take len) : x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem spliceCopiesFold_preserves_x0_lsb_false {addrState s s' : State}
    {copies : List SliceCopy} {bs : List (BitVec 8)}
    (hx0 : (s.readReg64 Reg.x0).getLsbD 0 = false)
    (hbs : ∀ b ∈ bs, b.getLsbD 0 = false)
    (hsp : copies.foldlM (fun acc c =>
      if 0 < c.len && c.srcOff + c.len ≤ bs.length then
        c.loc.writeAt? addrState acc ((bs.drop c.srcOff).take c.len)
      else none) s = some s') :
    (s'.readReg64 Reg.x0).getLsbD 0 = false := by
  induction copies generalizing s with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hsp
    subst hsp
    exact hx0
  | cons c rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hsp
    by_cases hlen : (0 < c.len && c.srcOff + c.len ≤ bs.length) = true
    · simp only [hlen, ↓reduceIte] at hsp
      cases hw : c.loc.writeAt? addrState s ((bs.drop c.srcOff).take c.len) with
      | none => rw [hw] at hsp; cases hsp
      | some s1 =>
        rw [hw] at hsp
        have hx1 := byteLoc_writeAt?_preserves_x0_lsb_false hx0
          (fun b hb => hbs b (mem_take_drop hb)) hw
        exact ih hx1 hsp
    · simp [hlen] at hsp

/-- Splicing any `copies : List SliceCopy` from a byte payload whose bytes all have LSB `0`
    preserves `(s.readReg64 Reg.x0).getLsbD 0 = false`. -/
theorem spliceCopies?_preserves_x0_lsb_false {s s' : State} {copies : List SliceCopy}
    {bs : List (BitVec 8)}
    (hx0 : (s.readReg64 Reg.x0).getLsbD 0 = false)
    (hbs : ∀ b ∈ bs, b.getLsbD 0 = false)
    (hsp : spliceCopies? s copies bs = some s') :
    (s'.readReg64 Reg.x0).getLsbD 0 = false := by
  unfold spliceCopies? at hsp
  split at hsp
  · cases hsp
  · exact spliceCopiesFold_preserves_x0_lsb_false hx0 hbs hsp

/-! ### Micro-Lemmas for Corpus Instructions -/

private theorem execRetLr_eq (s : State) :
    execInstPure (.ret (.gpr 30#5)) s = s.setPC (s.readReg64 Reg.lr) := rfl

private theorem execMsrDit_eq (imm4 : BitVec 4) (s : State) :
    execInstPure (.msrDitImm imm4) s = (s.setDit (imm4.getLsbD 0)).advancePC := rfl

private theorem execAddImm1_eq (s : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) s =
      (s.writeReg64 Reg.x0 (s.readReg64 Reg.x0 + 1#64)).advancePC := by
  have hval : BitVec.setWidth 64 (1#65 + BitVec.setWidth 65 (s.regs.read 0#5)) =
      s.regs.read 0#5 + 1#64 := by bv_omega
  simp [execInstPure, execAddSubImm, evalAddSub, AddWithCarry64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.readReg, CpuState.readReg64,
    CpuState.advancePC, hval]

private theorem execFmovD0X0_eq (s : State) :
    execInstPure (.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x00#5 0x00#5) s =
      (s.writeVReg64 0#5 (s.readReg64 Reg.x0)).advancePC := by
  simp [execInstPure, Reg.fromZRBits, Reg.x0]

private theorem execMovz64_x0_eq (imm : BitVec 16) (s : State) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) s =
      (s.writeReg64 Reg.x0 (imm.zeroExtend 64)).advancePC := by
  simp only [execInstPure, execMoveWide, CpuState.writeReg, Reg.x0]
  have hsh : (imm.zeroExtend 64) <<< 0 = imm.zeroExtend 64 := by bv_omega
  rw [hsh]

private theorem execEor64_x2_x0_x1_eq (s : State) :
    execInstPure (.logicalShift .W64 .EOR (.gpr 2#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) s =
      (s.writeReg64 Reg.x2 (s.readReg64 Reg.x0 ^^^ s.readReg64 Reg.x1)).advancePC := by
  simp only [execInstPure, execLogicalShift, shiftVal, shift64, evalLogical,
    CpuState.readReg, CpuState.writeReg, Reg.x0, Reg.x1, Reg.x2]
  have hsh : (s.readReg64 (.gpr 1#5)) <<< (0 % 64) = s.readReg64 (.gpr 1#5) := by simp
  rw [hsh]; rfl

private theorem execTbnz0_x0_eq (off : BitVec 64) (s : State) :
    execInstPure (.tbz .W32 true (.gpr 0#5) 0 off) s =
      if (s.readReg64 Reg.x0).getLsbD 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp only [execInstPure, Reg.x0, beq_true]

private theorem execUdiv64_x0_x1_eq (s : State) :
    execInstPure (.dataProc2 .W64 .UDIV (.gpr 0#5) (.gpr 0#5) (.gpr 1#5)) s =
      (s.writeReg64 Reg.x0
        (if s.readReg64 Reg.x1 == 0#64 then 0#64
         else s.readReg64 Reg.x0 / s.readReg64 Reg.x1)).advancePC := by
  simp only [execInstPure, execDataProc2, CpuState.readReg, CpuState.writeReg, Reg.x0, Reg.x1]
  rfl

private theorem execLdrbRegOffset_x0_x1_eq (s : State)
    (hread : s.mem.canRead (s.readReg64 Reg.x0 + s.readReg64 Reg.x1) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr 0#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 0)) s =
      (s.writeReg32 Reg.x0
        ((s.mem.read8 (s.readReg64 Reg.x0 + s.readReg64 Reg.x1)).zeroExtend 32)).advancePC := by
  simp only [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, extendVal, Reg.x0, Reg.x1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsh : (s.readReg64 (.gpr 1#5)) <<< 0 = s.readReg64 (.gpr 1#5) := by bv_omega
  simp only [hsh, hread, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Mem.readSized,
    CpuState.writeReg, CpuState.writeReg32]
  have htr : ((s.mem.read8 (s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 1#5))).zeroExtend 64).truncate 32 =
      (s.mem.read8 (s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 1#5))).zeroExtend 32 := by bv_omega
  rw [htr]

private theorem execMrsNzcvXzr_eq (s : State) :
    execInstPure (.sysReg true 0x5a10#15 .xzr) s = s.advancePC := by
  simp only [execInstPure, CpuState.writeReg64]
  rfl

private theorem execCmpImm0_x0_eq (s : State) :
    let res := AddWithCarry64 (s.readReg64 Reg.x0) (~~~0#64) true
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) s =
      (s.setPState res.2).advancePC := by
  simp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
    CpuState.writeReg64, Reg.x0, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem execCmp64_eq (rn rm : Reg) (s : State) :
    let res := AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) true
    execInstPure (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0) s =
      (s.setPState res.2).advancePC := by
  simp only [execInstPure, execAddSubShift, shiftVal, shift64, evalAddSub, CpuState.readReg,
    CpuState.writeReg, CpuState.writeReg64]
  have hsh : (s.readReg64 rm) <<< (0 % 64) = s.readReg64 rm := by simp
  rw [hsh]; rfl

private theorem execBCondNe_eq (off : BitVec 64) (s : State) :
    execInstPure (.bCond .NE off) s =
      if !s.pstate.z then s.setPC (s.pc + off) else s.advancePC := by
  simp only [execInstPure, ConditionHolds]
  rfl

/-! ## 2. Concrete AArch64 Leak Corpus Regression Proofs -/

/-! ### Test 1: Secret-Indexed Table Lookup (`LDRB W0, [X0, X1]; RET`) -/

/-- `0x1000: LDRB W0, [X0, X1]`; `0x1004: RET`. -/
def tableLookupBytes : List (BitVec 8) :=
  wordsToBytes [0x38616800#32, 0xd65f03c0#32]

/-- Encoding for a 256-byte table lookup: public table base `X0 = tbl`, secret index `X1 = s`. -/
def tableLookupEnc : FnEncoding (BitVec 64) Unit (fun _ => BitVec 8) (fun _ => BitVec 8) where
  validLayout := fun _ _ _ => True
  pre := fun tbl _ s s0 =>
    ⌜s0.readReg64 Reg.x0 = tbl ∧ s0.readReg64 Reg.x1 = s.zeroExtend 64⌝ ∗ memRegion tbl 256
  post := fun tbl _ _ out _ sf =>
    ⌜sf.readReg64 Reg.x0 = out.zeroExtend 64⌝ ∗ memRegion tbl 256

private theorem tableLookup_code_loaded :
    CodeBytesLoaded codeBase tableLookupBytes
      (mkCodeAndRwMem codeBase tableLookupBytes tableBase 256) := by
  intro i hi
  have hlen : tableLookupBytes.length = 8 := rfl
  have hoff : (codeBase + BitVec.ofNat 64 i - codeBase).toNat = i := by
    have hsub : codeBase + BitVec.ofNat 64 i - codeBase = BitVec.ofNat 64 i := by bv_omega
    rw [hsub, BitVec.toNat_ofNat]
    omega
  simp only [mkCodeAndRwMem, Mem.perm, Mem.isLazyFree, Mem.read8, hoff, hi, ↓reduceDIte]
  exact ⟨trivial, rfl, trivial⟩

private theorem tableLookup_userVaMapped :
    UserVaMapped (mkCodeAndRwMem codeBase tableLookupBytes tableBase 256) := by
  intro a hm
  by_cases h1 : (a - codeBase).toNat < tableLookupBytes.length
  · have hlen : tableLookupBytes.length = 8 := rfl
    have hbase : codeBase.toNat = 0x1000 := rfl
    have hsum : codeBase.toNat + (a - codeBase).toNat < 2 ^ 64 := by omega
    have ha : a = codeBase + (a - codeBase) := by bv_omega
    rw [ha, BitVec.toNat_add, Nat.mod_eq_of_lt hsum]
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega
  · by_cases h2 : (a - tableBase).toNat < 256
    · have hbase : tableBase.toNat = 0x2000 := rfl
      have hsum : tableBase.toNat + (a - tableBase).toNat < 2 ^ 64 := by omega
      have ha : a = tableBase + (a - tableBase) := by bv_omega
      rw [ha, BitVec.toNat_add, Nat.mod_eq_of_lt hsum]
      have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
      omega
    · simp only [mkCodeAndRwMem, Mem.perm, h1, h2, ↓reduceDIte, ↓reduceIte, Option.mapped] at hm
      cases hm

private theorem tableLookup_pre_sat (s : BitVec 8) (dit : Bool) :
    let m := mkCodeAndRwMem codeBase tableLookupBytes tableBase 256
    let st := mkEntryState (stdCallEnv dit) codeBase
      ((RegFile.empty.write 0#5 tableBase).write 1#5 (s.zeroExtend 64)) m
    st.mem ⊨ tableLookupEnc.pre tableBase () s st ∗ emp := by
  intro m st
  let hTbl : Heap :=
    { phys := fun a => if InRegion tableBase 256 a then some (.rw 0#8) else none }
  have hmatch : hTbl.Matches m := by
    constructor
    · intro a c hc
      simp only [hTbl] at hc
      by_cases hin : InRegion tableBase 256 a
      · simp only [hin, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        have hlt : (a - tableBase).toNat < 256 := hin
        have hout : ¬ (a - codeBase).toNat < tableLookupBytes.length := by
          have hlen : tableLookupBytes.length = 8 := rfl
          have ht : tableBase.toNat = 0x2000 := rfl
          have hsum : tableBase.toNat + (a - tableBase).toNat < 2 ^ 64 := by omega
          have ha : a = tableBase + (a - tableBase) := by bv_omega
          have hdiff : (a - codeBase).toNat = 0x1000 + (a - tableBase).toNat := by
            have hsub : a - codeBase = 0x1000#64 + (a - tableBase) := by
              simp only [tableBase, codeBase]; bv_omega
            rw [hsub, BitVec.toNat_add]
            have h1000 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
            rw [h1000, Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [m, mkCodeAndRwMem, Mem.perm, Mem.read8, Mem.metaReadable, hout, hlt,
          ↓reduceDIte, ↓reduceIte]
        exact ⟨trivial, trivial, rfl⟩
      · simp only [hin, ↓reduceIte] at hc; cases hc
    · exact ⟨⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩,
        fun _ => ⟨0, fun _ _ => rfl⟩,
        fun _ _ _ _ h => by cases h⟩
  have hmemReg : st.mem ⊨ memRegion tableBase 256 := by
    refine ⟨hTbl, ⟨Mem.empty, ?_⟩, hmatch⟩
    unfold regionBlock
    dsimp only [hTbl]
    rfl
  have hpre : st.mem ⊨ tableLookupEnc.pre tableBase () s st :=
    (pure_sep_iff _ _ st.mem).2
      ⟨⟨by simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
        by simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩,
       hmemReg⟩
  rcases hpre with ⟨h, hh, hm⟩
  refine ⟨h, ⟨h, Heap.empty, ?_, ?_, hh, rfl⟩, hm⟩
  · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl,
      fun _ _ => Or.inr rfl,
      fun _ _ _ _ hp => by rcases hp with ⟨_, hp⟩ | ⟨hp, _⟩ <;> cases hp⟩
  · cases h with
    | mk hp ha hf =>
      simp only [Heap.union, Heap.empty]
      congr 1
      · funext a; cases hp a <;> rfl
      · funext γ; cases ha γ <;> rfl
      · funext γ k; cases hf γ k <;> rfl

private theorem tableLookup_stepsUntilTrace (model : LeakageModel) (s : BitVec 8) :
    let m := mkCodeAndRwMem codeBase tableLookupBytes tableBase 256
    let st := mkEntryState (stdCallEnv true) codeBase
      ((RegFile.empty.write 0#5 tableBase).write 1#5 (s.zeroExtend 64)) m
    let s1 := (st.writeReg32 Reg.x0 0#32).advancePC
    let sf := s1.setPC (stdCallEnv true).lr
    StepsUntilTrace model EnvModel.noSyscalls () (SubroutineStop st) [] st sf
      [.pc 0x1000#64, .memRead (tableBase + s.zeroExtend 64) 1, .pc 0x1004#64] ∧
    (Returned st sf → Program.noSyscalls.fetchMem sf.mem sf.pc = none) := by
  intro m st s1 sf
  have hpc0 : st.pc = 0x1000#64 := rfl
  have hpc1 : s1.pc = 0x1004#64 := rfl
  have hf0 : Program.noSyscalls.fetchMem st.mem st.pc =
      some (.ldr .W32 .B8 false (.gpr 0#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 0)) := by
    rw [hpc0]
    exact fetchMem_of_codeBytesLoaded tableLookup_code_loaded (off := 0) (by decide) (by decide) (by decide)
  have hf1 : Program.noSyscalls.fetchMem s1.mem s1.pc = some (.ret (.gpr 30#5)) := by
    rw [hpc1]
    exact fetchMem_of_codeBytesLoaded tableLookup_code_loaded (off := 4) (by decide) (by decide) (by decide)
  have hx0 : st.readReg64 Reg.x0 = tableBase := by
    simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  have hx1 : st.readReg64 Reg.x1 = s.zeroExtend 64 := by
    simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  have hs_lt : (s.zeroExtend 64).toNat < 256 := by
    have h8 : s.toNat < 256 := s.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact h8
  have hlt : (tableBase + s.zeroExtend 64 - tableBase).toNat < 256 := by
    have hsub : tableBase + s.zeroExtend 64 - tableBase = s.zeroExtend 64 := by bv_omega
    rw [hsub]; exact hs_lt
  have hout : ¬ (tableBase + s.zeroExtend 64 - codeBase).toNat < tableLookupBytes.length := by
    have hlen : tableLookupBytes.length = 8 := rfl
    have hsub : tableBase + s.zeroExtend 64 - codeBase = 0x1000#64 + s.zeroExtend 64 := by
      simp only [tableBase, codeBase]; bv_omega
    rw [hsub, BitVec.toNat_add]
    have h1000 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
    rw [h1000, Nat.mod_eq_of_lt (by omega)]
    omega
  have hread : st.mem.canRead (tableBase + s.zeroExtend 64) 1 = true := by
    simp only [st, mkEntryState, m, mkCodeAndRwMem, Mem.canRead, Mem.allPerm, Mem.allMetaReadable,
      Mem.perm, Mem.metaReadable, hout, hlt, ↓reduceDIte, ↓reduceIte]
    rfl
  have hbyte : st.mem.read8 (tableBase + s.zeroExtend 64) = 0#8 := by
    simp only [st, mkEntryState, m, mkCodeAndRwMem, Mem.read8, hout, hlt, ↓reduceDIte, ↓reduceIte]
  have hstep1 : Step Program.noSyscalls st s1 := by
    have hex := execLdrbRegOffset_x0_x1_eq st (by rwa [hx0, hx1])
    rw [hx0, hx1, hbyte] at hex
    have hze : (0#8 : BitVec 8).zeroExtend 32 = 0#32 := rfl
    rw [hze] at hex
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := st) rfl hf0 (by decide)
  have hlr1 : s1.readReg64 Reg.lr = (stdCallEnv true).lr := by
    simp [s1, st, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.writeReg32,
      CpuState.writeReg64, RegFile.read, RegFile.write]
  have hstep2 : Step Program.noSyscalls s1 sf := by
    have hex : execInstPure (.ret (.gpr 30#5)) s1 = sf := by rw [execRetLr_eq, hlr1]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s1) rfl hf1 (by decide)
  have heff1 : model.stepEffects Program.noSyscalls st s1 =
      [.pc 0x1000#64, .memRead (tableBase + s.zeroExtend 64) 1] := by
    have hbase : instEffectsBase st s1
        (.ldr .W32 .B8 false (.gpr 0#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 0)) =
        [.memRead (tableBase + s.zeroExtend 64) 1] := by
      simp only [instEffectsBase, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        evalAddrMode, extendVal, hx0, hx1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsh : (s.zeroExtend 64) <<< 0 = s.zeroExtend 64 := by bv_omega
      simp only [hsh, MemWidth.bytes, hread, ↓reduceIte]
    exact modelStepEffects_dit_covered hf0 rfl rfl hbase rfl
  have heff2 : model.stepEffects Program.noSyscalls s1 sf = [.pc 0x1004#64] :=
    modelStepEffects_dit_covered hf1 rfl rfl rfl rfl
  have hnot0 : ¬ SubroutineStop st st := by
    rintro (⟨hpc, _, _⟩ | hp | ⟨_, he⟩ | ho)
    · simp [st, mkEntryState, stdCallEnv, codeBase, CpuState.readReg64,
        RegFile.read, RegFile.write] at hpc
    · cases hp
    · cases he
    · cases ho
  have hnot1 : ¬ SubroutineStop st s1 := by
    rintro (⟨hpc, _, _⟩ | hp | ⟨_, he⟩ | ho)
    · simp [s1, st, mkEntryState, stdCallEnv, codeBase, CpuState.advancePC, CpuState.writeReg32,
        CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] at hpc
    · cases hp
    · cases he
    · cases ho
  have hstopf : SubroutineStop st sf := Or.inl ⟨by
    simp [sf, st, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
    rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · have htr := StepsUntilTrace.step (model := model) (envM := EnvModel.noSyscalls) (oracle := ())
      (stop := SubroutineStop st) (hist := []) hnot0 hstep1
      (StepsUntilTrace.step hnot1 hstep2 (StepsUntilTrace.done hstopf))
    simpa only [EnvModel.noSyscalls, EnvModel.ofProgram, heff1, heff2, List.append_nil,
      List.cons_append, List.nil_append] using htr
  · intro _
    unfold CpuProgram.fetchMem
    split
    · rfl
    · have hno : sf.mem.canExec sf.pc 4 = false := by
        simp only [sf, s1, st, mkEntryState, stdCallEnv, m, mkCodeAndRwMem, CpuState.setPC,
          CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64, Mem.canExec,
          Mem.allPerm, Mem.perm]
        decide
      simp only [hno, Bool.not_false, ↓reduceIte]

private theorem tableLookup_diverges (model : LeakageModel) (hdit : model.entryDit true) :
    HasTraceDivergence model EnvModel.noSyscalls
      (CodeBytesLoaded codeBase tableLookupBytes) codeBase
      tableLookupEnc.validLayout tableLookupEnc.pre := by
  let cenv := stdCallEnv true
  let m := mkCodeAndRwMem codeBase tableLookupBytes tableBase 256
  let st₁ := mkEntryState cenv codeBase
    ((RegFile.empty.write 0#5 tableBase).write 1#5 ((0#8).zeroExtend 64)) m
  let st₂ := mkEntryState cenv codeBase
    ((RegFile.empty.write 0#5 tableBase).write 1#5 ((1#8).zeroExtend 64)) m
  have ⟨hs₁, hne₁⟩ := tableLookup_stepsUntilTrace model 0#8
  have ⟨hs₂, hne₂⟩ := tableLookup_stepsUntilTrace model 1#8
  have hok₁ : CtEntryOk model (CodeBytesLoaded codeBase tableLookupBytes) codeBase
      WellFormedEntry cenv st₁ := by
    refine ⟨⟨rfl, rfl, by decide⟩, ?_, hdit,
      ⟨tableLookup_userVaMapped,
       ⟨by simp only [st₁, mkEntryState, CpuState.sigPending, CpuState.sigMask]; decide,
        by simp only [st₁, mkEntryState, CpuState.sigPending]; decide⟩,
       ⟨rfl, rfl, rfl⟩⟩,
      tableLookup_code_loaded⟩
    simp [CallEnv.ofState, st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  have hok₂ : CtEntryOk model (CodeBytesLoaded codeBase tableLookupBytes) codeBase
      WellFormedEntry cenv st₂ := by
    refine ⟨⟨rfl, rfl, by decide⟩, ?_, hdit,
      ⟨tableLookup_userVaMapped,
       ⟨by simp only [st₂, mkEntryState, CpuState.sigPending, CpuState.sigMask]; decide,
        by simp only [st₂, mkEntryState, CpuState.sigPending]; decide⟩,
       ⟨rfl, rfl, rfl⟩⟩,
      tableLookup_code_loaded⟩
    simp [CallEnv.ofState, st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  refine ⟨(), cenv, (), tableBase, (), 0#8, 1#8, emp, emp, st₁, st₂, _, _, _, _,
    [.pc 0x1000#64, .memRead (tableBase + (0#8).zeroExtend 64) 1, .pc 0x1004#64],
    [.pc 0x1000#64, .memRead (tableBase + (1#8).zeroExtend 64) 1, .pc 0x1004#64],
    trivial, trivial, hok₁, rfl, tableLookup_pre_sat 0#8 true,
    hok₂, rfl, tableLookup_pre_sat 1#8 true, hs₁, hs₂, hne₁, hne₂, rfl, rfl, by decide⟩

/-- Test 1a: Secret-indexed `LDRB W0, [X0, X1]` exhibits `HasTraceDivergence` under `.classicCt`. -/
theorem test1_table_lookup_diverges_classicCt :
    HasTraceDivergence .classicCt EnvModel.noSyscalls
      (CodeBytesLoaded codeBase tableLookupBytes) codeBase
      tableLookupEnc.validLayout tableLookupEnc.pre :=
  tableLookup_diverges .classicCt trivial

/-- Test 1b: Secret-indexed `LDRB W0, [X0, X1]` fails `ComputesCT` under `.classicCt`. -/
theorem test1_table_lookup_not_computesCT_classicCt (f : Unit → BitVec 8 → BitVec 8) :
    ¬ ComputesCT .classicCt EnvModel.noSyscalls
        (CodeBytesLoaded codeBase tableLookupBytes) codeBase f tableLookupEnc :=
  hasTraceDivergence_not_computesCT test1_table_lookup_diverges_classicCt

/-- Test 1c: Secret-indexed `LDRB W0, [X0, X1]` exhibits `HasTraceDivergence` under
    `.armFeatDit .callerEnabled`. -/
theorem test1_table_lookup_diverges_armFeatDit :
    HasTraceDivergence (.armFeatDit .callerEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase tableLookupBytes) codeBase
      tableLookupEnc.validLayout tableLookupEnc.pre :=
  tableLookup_diverges (.armFeatDit .callerEnabled) rfl

/-- Test 1d: Secret-indexed `LDRB W0, [X0, X1]` fails `ComputesCT` under
    `.armFeatDit .callerEnabled`. -/
theorem test1_table_lookup_not_computesCT_armFeatDit (f : Unit → BitVec 8 → BitVec 8) :
    ¬ ComputesCT (.armFeatDit .callerEnabled) EnvModel.noSyscalls
        (CodeBytesLoaded codeBase tableLookupBytes) codeBase f tableLookupEnc :=
  hasTraceDivergence_not_computesCT test1_table_lookup_diverges_armFeatDit

/-! ### Test 2: Secret-Dependent `UDIV X0, X0, X1; RET` (Even Under `.classicCt`) -/

/-- `0x1000: UDIV X0, X0, X1`; `0x1004: RET`. -/
def secretUdivBytes : List (BitVec 8) :=
  wordsToBytes [0x9ac10800#32, 0xd65f03c0#32]

/-- Public dividend `p` in `X0`, secret divisor `s` in `X1`. -/
def secretUdivEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun _ _ _ => True
  pre := fun _ p s s0 => ⌜s0.readReg64 Reg.x0 = p ∧ s0.readReg64 Reg.x1 = s⌝
  post := fun _ _ _ out _ sf => ⌜sf.readReg64 Reg.x0 = out⌝

private theorem secretUdiv_stepsUntilTrace (p s : BitVec 64) :
    let m := mkCodeMem codeBase secretUdivBytes
    let cenv := stdCallEnv true
    let st := mkEntryState cenv codeBase ((RegFile.empty.write 0#5 p).write 1#5 s) m
    let q := if s == 0#64 then 0#64 else p / s
    let s1 := (st.writeReg64 Reg.x0 q).advancePC
    let sf := s1.setPC cenv.lr
    StepsUntilTrace .classicCt EnvModel.noSyscalls () (SubroutineStop st) [] st sf
      [.pc 0x1000#64, .divOp .W64 false p s, .pc 0x1004#64] ∧
    (Returned st sf → Program.noSyscalls.fetchMem sf.mem sf.pc = none) := by
  intro m cenv st q s1 sf
  have hcode := codeBytesLoaded_mkCodeMem codeBase secretUdivBytes (by decide)
  have hpc0 : st.pc = 0x1000#64 := rfl
  have hpc1 : s1.pc = 0x1004#64 := rfl
  have hpcF : sf.pc = 0xdead0000#64 := rfl
  have hf0 : Program.noSyscalls.fetchMem st.mem st.pc =
      some (.dataProc2 .W64 .UDIV (.gpr 0#5) (.gpr 0#5) (.gpr 1#5)) := by
    rw [hpc0]
    exact fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
  have hf1 : Program.noSyscalls.fetchMem s1.mem s1.pc = some (.ret (.gpr 30#5)) := by
    rw [hpc1]
    exact fetchMem_of_codeBytesLoaded hcode (off := 4) (by decide) (by decide) (by decide)
  have hx0 : st.readReg64 Reg.x0 = p := by
    simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  have hx1 : st.readReg64 Reg.x1 = s := by
    simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  have hstep1 : Step Program.noSyscalls st s1 := by
    have hex := execUdiv64_x0_x1_eq st
    rw [hx0, hx1] at hex
    simpa only [hex, q] using Step.exec (prog := Program.noSyscalls) (s := st) rfl hf0 (by decide)
  have hlr1 : s1.readReg64 Reg.lr = cenv.lr := by
    simp [s1, st, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.writeReg64,
      RegFile.read, RegFile.write]
  have hstep2 : Step Program.noSyscalls s1 sf := by
    have hex : execInstPure (.ret (.gpr 30#5)) s1 = sf := by rw [execRetLr_eq, hlr1]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s1) rfl hf1 (by decide)
  have heff1 : LeakageModel.classicCt.stepEffects Program.noSyscalls st s1 =
      [.pc 0x1000#64, .divOp .W64 false p s] := by
    rw [LeakageModel.stepEffects, Arm64.stepEffects, hf0, hpc0]
    simp only [instEffects, instEffectsBase, isDitCovered, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, nonDitDataVals, CpuState.readReg, List.filter, isNotNonDit]
    have h0 : st.readReg64 (.gpr 0#5) = p := hx0
    have h1 : st.readReg64 (.gpr 1#5) = s := hx1
    rw [h0, h1]
  have heff2 : LeakageModel.classicCt.stepEffects Program.noSyscalls s1 sf = [.pc 0x1004#64] :=
    modelStepEffects_dit_covered hf1 rfl rfl rfl rfl
  have hnot0 : ¬ SubroutineStop st st := by
    rintro (⟨hpc, _, _⟩ | hp | ⟨_, he⟩ | ho)
    · simp [st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.readReg64,
        RegFile.read, RegFile.write] at hpc
    · cases hp
    · cases he
    · cases ho
  have hnot1 : ¬ SubroutineStop st s1 := by
    rintro (⟨hpc, _, _⟩ | hp | ⟨_, he⟩ | ho)
    · simp [s1, st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
        CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] at hpc
    · cases hp
    · cases he
    · cases ho
  have hstopf : SubroutineStop st sf := Or.inl ⟨by
    simp [sf, st, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
    rfl, rfl⟩
  refine ⟨?_, fun _ => by rw [hpcF]; exact fetchMem_mkCodeMem_none (by decide)⟩
  have htr := StepsUntilTrace.step (model := .classicCt) (envM := EnvModel.noSyscalls)
    (oracle := ()) (stop := SubroutineStop st) (hist := []) hnot0 hstep1
    (StepsUntilTrace.step hnot1 hstep2 (StepsUntilTrace.done hstopf))
  simpa only [EnvModel.noSyscalls, EnvModel.ofProgram, heff1, heff2, List.append_nil,
    List.cons_append, List.nil_append] using htr

/-- Test 2a: Secret-dependent `UDIV X0, X0, X1` exhibits `HasTraceDivergence` even under
    `.classicCt`. -/
theorem test2_secret_udiv_diverges_classicCt :
    HasTraceDivergence .classicCt EnvModel.noSyscalls
      (CodeBytesLoaded codeBase secretUdivBytes) codeBase
      secretUdivEnc.validLayout secretUdivEnc.pre := by
  let cenv := stdCallEnv true
  let m := mkCodeMem codeBase secretUdivBytes
  let st₁ := mkEntryState cenv codeBase ((RegFile.empty.write 0#5 100#64).write 1#5 3#64) m
  let st₂ := mkEntryState cenv codeBase ((RegFile.empty.write 0#5 100#64).write 1#5 7#64) m
  have ⟨hs₁, hne₁⟩ := secretUdiv_stepsUntilTrace 100#64 3#64
  have ⟨hs₂, hne₂⟩ := secretUdiv_stepsUntilTrace 100#64 7#64
  refine ⟨(), cenv, (), (), 100#64, 3#64, 7#64, emp, emp, st₁, st₂, _, _, _, _,
    [.pc 0x1000#64, .divOp .W64 false 100#64 3#64, .pc 0x1004#64],
    [.pc 0x1000#64, .divOp .W64 false 100#64 7#64, .pc 0x1004#64],
    trivial, trivial,
    mkEntryState_ctEntryOk (by decide) trivial (by decide) (by decide), rfl,
    sep_pure_emp ⟨by simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                  by simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩,
    mkEntryState_ctEntryOk (by decide) trivial (by decide) (by decide), rfl,
    sep_pure_emp ⟨by simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                  by simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩,
    hs₁, hs₂, hne₁, hne₂, rfl, rfl, by decide⟩

/-- Test 2b: Secret-dependent `UDIV X0, X0, X1` fails `ComputesCT` under `.classicCt`. -/
theorem test2_secret_udiv_not_computesCT_classicCt (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCT .classicCt EnvModel.noSyscalls
        (CodeBytesLoaded codeBase secretUdivBytes) codeBase f secretUdivEnc :=
  hasTraceDivergence_not_computesCT test2_secret_udiv_diverges_classicCt

/-! ### Test 3: Early-Exit 2-Word Compare Rejected by `ComputesCTDeclass` -/

/-- Early-exit 2-word compare (`(X0, X2)` public vs `(X1, X3)` secret):
    - `0x1000`: `CMP X0, X1`
    - `0x1004`: `B.NE +20` (`-> 0x1018`)
    - `0x1008`: `CMP X2, X3`
    - `0x100c`: `B.NE +12` (`-> 0x1018`)
    - `0x1010`: `MOVZ X0, #1`
    - `0x1014`: `RET`
    - `0x1018`: `MOVZ X0, #0`
    - `0x101c`: `RET` -/
def earlyExitCmp2Bytes : List (BitVec 8) :=
  wordsToBytes [
    0xeb01001f#32, 0x540000a1#32, 0xeb03005f#32, 0x54000061#32,
    0xd2800020#32, 0xd65f03c0#32, 0xd2800000#32, 0xd65f03c0#32
  ]

/-- Encoding for 2-word compare: public `(p0, p1)` in `(X0, X2)`, secret `(s0, s1)` in `(X1, X3)`. -/
def earlyExitCmp2Enc :
    FnEncoding Unit (BitVec 64 × BitVec 64) (fun _ => BitVec 64 × BitVec 64) (fun _ => Bool) where
  validLayout := fun _ _ _ => True
  pre := fun _ p s s0 =>
    ⌜s0.readReg64 Reg.x0 = p.1 ∧ s0.readReg64 Reg.x1 = s.1 ∧
     s0.readReg64 Reg.x2 = p.2 ∧ s0.readReg64 Reg.x3 = s.2⌝
  post := fun _ _ _ out _ sf => ⌜sf.readReg64 Reg.x0 = if out then 1#64 else 0#64⌝

/-- Declassification policy releasing only the 1-bit full equality outcome. -/
def eqDeclass (p s : BitVec 64 × BitVec 64) : List Declass :=
  [.bit (s.1 == p.1 && s.2 == p.2)]

/-- Test 3: Early-exit 2-word compare is rejected by `ComputesCTDeclass` for ALL `sites : CutMap`
    even when 1-bit full equality is declassified (both `.classicCt` and `.armFeatDit .callerEnabled`),
    because two unequal secrets `(1, 0)` and `(0, 1)` share `eq = false` yet take 4 vs 6 steps. -/
theorem test3_early_exit_memcmp2_not_computesCTDeclass
    (model : LeakageModel) (hdit : model.entryDit true)
    (f : (BitVec 64 × BitVec 64) → (BitVec 64 × BitVec 64) → Bool) :
    ¬ ComputesCTDeclass model EnvModel.noSyscalls
        (CodeBytesLoaded codeBase earlyExitCmp2Bytes) codeBase f eqDeclass earlyExitCmp2Enc := by
  intro ⟨_htot, sites, hall⟩
  let cenv := stdCallEnv true
  let m := mkCodeMem codeBase earlyExitCmp2Bytes
  have hcode := codeBytesLoaded_mkCodeMem codeBase earlyExitCmp2Bytes (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0) :=
    fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
  have hf4 : Program.noSyscalls.fetchMem m 0x1004#64 = some (.bCond .NE 0x14#64) :=
    fetchMem_of_codeBytesLoaded hcode (off := 4) (by decide) (by decide) (by decide)
  have hf8 : Program.noSyscalls.fetchMem m 0x1008#64 =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 3#5) .LSL 0) :=
    fetchMem_of_codeBytesLoaded hcode (off := 8) (by decide) (by decide) (by decide)
  have hfC : Program.noSyscalls.fetchMem m 0x100c#64 = some (.bCond .NE 0x0c#64) :=
    fetchMem_of_codeBytesLoaded hcode (off := 12) (by decide) (by decide) (by decide)
  have hf18 : Program.noSyscalls.fetchMem m 0x1018#64 =
      some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) :=
    fetchMem_of_codeBytesLoaded hcode (off := 24) (by decide) (by decide) (by decide)
  have hf1C : Program.noSyscalls.fetchMem m 0x101c#64 = some (.ret (.gpr 30#5)) :=
    fetchMem_of_codeBytesLoaded hcode (off := 28) (by decide) (by decide) (by decide)
  have ⟨trace, _, _, hreal, _⟩ := hall () trivial cenv () () (0#64, 0#64) trivial [.bit false]
    ⟨(1#64, 0#64), rfl⟩
  let st₁ := mkEntryState cenv codeBase
    ((((RegFile.empty.write 0#5 0#64).write 1#5 1#64).write 2#5 0#64).write 3#5 0#64) m
  let st₂ := mkEntryState cenv codeBase
    ((((RegFile.empty.write 0#5 0#64).write 1#5 0#64).write 2#5 0#64).write 3#5 1#64) m
  have hok₁ := mkEntryState_ctEntryOk (model := model) (code := earlyExitCmp2Bytes)
    (cenv := cenv) (regs := (((RegFile.empty.write 0#5 0#64).write 1#5 1#64).write 2#5 0#64).write 3#5 0#64)
    (by decide) hdit (by decide) (by decide)
  have hok₂ := mkEntryState_ctEntryOk (model := model) (code := earlyExitCmp2Bytes)
    (cenv := cenv) (regs := (((RegFile.empty.write 0#5 0#64).write 1#5 0#64).write 2#5 0#64).write 3#5 1#64)
    (by decide) hdit (by decide) (by decide)
  have hpre₁ : st₁.mem ⊨ (earlyExitCmp2Enc.toSpec f).pre ((), ⟨(0#64, 0#64), (1#64, 0#64)⟩) st₁ ∗ emp :=
    sep_pure_emp ⟨by simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                  by simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                  by simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                  by simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩
  have hpre₂ : st₂.mem ⊨ (earlyExitCmp2Enc.toSpec f).pre ((), ⟨(0#64, 0#64), (0#64, 1#64)⟩) st₂ ∗ emp :=
    sep_pure_emp ⟨by simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                  by simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                  by simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                  by simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩
  have hr₁ := hreal (1#64, 0#64) emp st₁ rfl hok₁ rfl hpre₁
  have hr₂ := hreal (0#64, 1#64) emp st₂ rfl hok₂ rfl hpre₂
  -- Run 1: 0x1000 -> 0x1004 (B.NE taken!) -> 0x1018 -> 0x101c -> lr (4 steps)
  let psNe : PState := (AddWithCarry64 0#64 (~~~1#64) true).2
  let a1 := (st₁.setPState psNe).advancePC
  let a2 := a1.setPC 0x1018#64
  let a3 := (a2.writeReg64 Reg.x0 0#64).advancePC
  let af := a3.setPC cenv.lr
  have ha1 : Step Program.noSyscalls st₁ a1 := by
    have hex := execCmp64_eq Reg.x0 Reg.x1 st₁
    have hx0 : st₁.readReg64 Reg.x0 = 0#64 := by
      simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
    have hx1 : st₁.readReg64 Reg.x1 = 1#64 := by
      simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
    rw [hx0, hx1] at hex
    simpa only [hex, a1, psNe] using Step.exec (prog := Program.noSyscalls) (s := st₁) rfl hf0 (by decide)
  have ha2 : Step Program.noSyscalls a1 a2 := by
    have hex : execInstPure (.bCond .NE 0x14#64) a1 = a2 := by
      rw [execBCondNe_eq]
      have hz : psNe.z = false := by decide
      have hpc : a1.pc + 0x14#64 = 0x1018#64 := by decide
      simp only [a1, a2, CpuState.advancePC, CpuState.setPState, hz, Bool.not_false, ↓reduceIte]
      change CpuState.setPC a1 (a1.pc + 0x14#64) = CpuState.setPC a1 0x1018#64
      rw [hpc]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := a1) rfl hf4 (by decide)
  have ha3 : Step Program.noSyscalls a2 a3 := by
    have hex : execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) a2 = a3 := by
      rw [execMovz64_x0_eq]; rfl
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := a2) rfl hf18 (by decide)
  have haf : Step Program.noSyscalls a3 af := by
    have hlr : a3.readReg64 Reg.lr = cenv.lr := by
      simp [a3, a2, a1, st₁, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.setPC,
        CpuState.setPState, CpuState.writeReg64, RegFile.read, RegFile.write]
    have hex : execInstPure (.ret (.gpr 30#5)) a3 = af := by rw [execRetLr_eq, hlr]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := a3) rfl hf1C (by decide)
  have hsteps₁ : StepsCounted model Program.noSyscalls (SubroutineStop st₁) st₁ af
      [.pc 0x1000#64, .pc 0x1004#64, .branch true, .pc 0x1018#64, .pc 0x101c#64] 4 := by
    have he1 : model.stepEffects Program.noSyscalls st₁ a1 = [.pc 0x1000#64] :=
      modelStepEffects_dit_covered hf0 rfl rfl rfl rfl
    have he2 : model.stepEffects Program.noSyscalls a1 a2 = [.pc 0x1004#64, .branch true] := by
      have hcond : ConditionHolds .NE psNe = true := by decide
      exact modelStepEffects_dit_covered hf4 rfl rfl (by simp only [instEffectsBase, a1,
        CpuState.advancePC, CpuState.setPState, hcond]) rfl
    have he3 : model.stepEffects Program.noSyscalls a2 a3 = [.pc 0x1018#64] :=
      modelStepEffects_dit_covered hf18 rfl rfl rfl rfl
    have he4 : model.stepEffects Program.noSyscalls a3 af = [.pc 0x101c#64] :=
      modelStepEffects_dit_covered hf1C rfl rfl rfl rfl
    have hstop : SubroutineStop st₁ af := Or.inl ⟨by
      simp [af, st₁, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
      rfl, rfl⟩
    have hn0 : ¬ SubroutineStop st₁ st₁ := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [st₁, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.readReg64,
          RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn1 : ¬ SubroutineStop st₁ a1 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [a1, st₁, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
          CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn2 : ¬ SubroutineStop st₁ a2 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [a2, st₁, mkEntryState, cenv, stdCallEnv, CpuState.setPC, CpuState.readReg64,
          RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn3 : ¬ SubroutineStop st₁ a3 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [a3, a2, st₁, mkEntryState, cenv, stdCallEnv, CpuState.advancePC, CpuState.setPC,
          CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hs := StepsCounted.step (model := model) hn0 ha1
      (StepsCounted.step (model := model) hn1 ha2
        (StepsCounted.step (model := model) hn2 ha3
          (StepsCounted.step (model := model) hn3 haf (StepsCounted.done hstop))))
    simpa only [he1, he2, he3, he4, List.cons_append, List.nil_append, List.append_nil] using hs
  -- Run 2: 0x1000 -> 0x1004 (B.NE not taken!) -> 0x1008 -> 0x100c (taken) -> 0x1018 -> 0x101c -> lr (6 steps)
  let psEq : PState := (AddWithCarry64 0#64 (~~~0#64) true).2
  let b1 := (st₂.setPState psEq).advancePC
  let b2 := b1.advancePC
  let b3 := (b2.setPState psNe).advancePC
  let b4 := b3.setPC 0x1018#64
  let b5 := (b4.writeReg64 Reg.x0 0#64).advancePC
  let bf := b5.setPC cenv.lr
  have hb1 : Step Program.noSyscalls st₂ b1 := by
    have hex := execCmp64_eq Reg.x0 Reg.x1 st₂
    have hx0 : st₂.readReg64 Reg.x0 = 0#64 := by
      simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
    have hx1 : st₂.readReg64 Reg.x1 = 0#64 := by
      simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
    rw [hx0, hx1] at hex
    simpa only [hex, b1, psEq] using Step.exec (prog := Program.noSyscalls) (s := st₂) rfl hf0 (by decide)
  have hb2 : Step Program.noSyscalls b1 b2 := by
    have hex : execInstPure (.bCond .NE 0x14#64) b1 = b2 := by
      rw [execBCondNe_eq]
      have hz : psEq.z = true := by decide
      simp only [b1, b2, CpuState.advancePC, CpuState.setPState, hz, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := b1) rfl hf4 (by decide)
  have hb3 : Step Program.noSyscalls b2 b3 := by
    have hex := execCmp64_eq Reg.x2 Reg.x3 b2
    have hx2 : b2.readReg64 Reg.x2 = 0#64 := by
      simp [b2, b1, st₂, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.setPState,
        RegFile.read, RegFile.write]
    have hx3 : b2.readReg64 Reg.x3 = 1#64 := by
      simp [b2, b1, st₂, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.setPState,
        RegFile.read, RegFile.write]
    rw [hx2, hx3] at hex
    simpa only [hex, b3, psNe] using Step.exec (prog := Program.noSyscalls) (s := b2) rfl hf8 (by decide)
  have hb4 : Step Program.noSyscalls b3 b4 := by
    have hex : execInstPure (.bCond .NE 0x0c#64) b3 = b4 := by
      rw [execBCondNe_eq]
      have hz : psNe.z = false := by decide
      have hpc : b3.pc + 0x0c#64 = 0x1018#64 := by decide
      simp only [b3, b4, CpuState.advancePC, CpuState.setPState, hz, Bool.not_false, ↓reduceIte]
      change CpuState.setPC b3 (b3.pc + 0x0c#64) = CpuState.setPC b3 0x1018#64
      rw [hpc]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := b3) rfl hfC (by decide)
  have hb5 : Step Program.noSyscalls b4 b5 := by
    have hex : execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) b4 = b5 := by
      rw [execMovz64_x0_eq]; rfl
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := b4) rfl hf18 (by decide)
  have hbf : Step Program.noSyscalls b5 bf := by
    have hlr : b5.readReg64 Reg.lr = cenv.lr := by
      simp [b5, b4, b3, b2, b1, st₂, mkEntryState, CpuState.readReg64, CpuState.advancePC,
        CpuState.setPC, CpuState.setPState, CpuState.writeReg64, RegFile.read, RegFile.write]
    have hex : execInstPure (.ret (.gpr 30#5)) b5 = bf := by rw [execRetLr_eq, hlr]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := b5) rfl hf1C (by decide)
  have hsteps₂ : StepsCounted model Program.noSyscalls (SubroutineStop st₂) st₂ bf
      [.pc 0x1000#64, .pc 0x1004#64, .branch false, .pc 0x1008#64, .pc 0x100c#64, .branch true,
       .pc 0x1018#64, .pc 0x101c#64] 6 := by
    have he1 : model.stepEffects Program.noSyscalls st₂ b1 = [.pc 0x1000#64] :=
      modelStepEffects_dit_covered hf0 rfl rfl rfl rfl
    have he2 : model.stepEffects Program.noSyscalls b1 b2 = [.pc 0x1004#64, .branch false] := by
      have hcond : ConditionHolds .NE psEq = false := by decide
      exact modelStepEffects_dit_covered hf4 rfl rfl (by simp only [instEffectsBase, b1,
        CpuState.advancePC, CpuState.setPState, hcond]) rfl
    have he3 : model.stepEffects Program.noSyscalls b2 b3 = [.pc 0x1008#64] :=
      modelStepEffects_dit_covered hf8 rfl rfl rfl rfl
    have he4 : model.stepEffects Program.noSyscalls b3 b4 = [.pc 0x100c#64, .branch true] := by
      have hcond : ConditionHolds .NE psNe = true := by decide
      exact modelStepEffects_dit_covered hfC rfl rfl (by simp only [instEffectsBase, b3,
        CpuState.advancePC, CpuState.setPState, hcond]) rfl
    have he5 : model.stepEffects Program.noSyscalls b4 b5 = [.pc 0x1018#64] :=
      modelStepEffects_dit_covered hf18 rfl rfl rfl rfl
    have he6 : model.stepEffects Program.noSyscalls b5 bf = [.pc 0x101c#64] :=
      modelStepEffects_dit_covered hf1C rfl rfl rfl rfl
    have hstop : SubroutineStop st₂ bf := Or.inl ⟨by
      simp [bf, st₂, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
      rfl, rfl⟩
    have hn0 : ¬ SubroutineStop st₂ st₂ := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [st₂, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.readReg64,
          RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn1 : ¬ SubroutineStop st₂ b1 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [b1, st₂, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
          CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn2 : ¬ SubroutineStop st₂ b2 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [b2, b1, st₂, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
          CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn3 : ¬ SubroutineStop st₂ b3 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [b3, b2, b1, st₂, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
          CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn4 : ¬ SubroutineStop st₂ b4 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [b4, st₂, mkEntryState, cenv, stdCallEnv, CpuState.setPC, CpuState.readReg64,
          RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn5 : ¬ SubroutineStop st₂ b5 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [b5, b4, st₂, mkEntryState, cenv, stdCallEnv, CpuState.advancePC, CpuState.setPC,
          CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hs := StepsCounted.step (model := model) hn0 hb1
      (StepsCounted.step (model := model) hn1 hb2
        (StepsCounted.step (model := model) hn2 hb3
          (StepsCounted.step (model := model) hn3 hb4
            (StepsCounted.step (model := model) hn4 hb5
              (StepsCounted.step (model := model) hn5 hbf (StepsCounted.done hstop))))))
    simpa only [he1, he2, he3, he4, he5, he6, List.cons_append, List.nil_append, List.append_nil] using hs
  have hd₁ := declassReaches_real_agrees_with_stepsCounted
    (fun _ _ hd => subroutineOutcomeWith_stop hd.1) hr₁ hsteps₁
    (fun _ => fetchMem_mkCodeMem_none (by decide))
  have hd₂ := declassReaches_real_agrees_with_stepsCounted
    (fun _ _ hd => subroutineOutcomeWith_stop hd.1) hr₂ hsteps₂
    (fun _ => fetchMem_mkCodeMem_none (by decide))
  have ht₁ : trace = [.pc 0x1000#64, .pc 0x1004#64, .branch true, .pc 0x1018#64, .pc 0x101c#64] :=
    Option.some.inj hd₁.2.2.2.symm
  have ht₂ : trace = [.pc 0x1000#64, .pc 0x1004#64, .branch false, .pc 0x1008#64, .pc 0x100c#64,
      .branch true, .pc 0x1018#64, .pc 0x101c#64] :=
    Option.some.inj hd₂.2.2.2.symm
  rw [ht₁] at ht₂
  cases ht₂

/-! ### Test 4: Pre-Cut Leak & Bijection-Output Post-Cut Leak Under Singleton Fibers -/

/-- Test 4a binary (pre-cut leak before declassification):
    - `0x1000`: `TBNZ W0, #0, +8` (`-> 0x1008`, branches on secret `s[0]`)
    - `0x1004`: `NOP`
    - `0x1008`: `EOR X2, X0, X1` (`X2 := s ^^^ c`, the declassified bijection output)
    - `0x100c`: `RET` -/
def preCutLeakBytes : List (BitVec 8) :=
  wordsToBytes [0x37000040#32, 0xd503201f#32, 0xca010002#32, 0xd65f03c0#32]

/-- Test 4b binary (post-cut leak after bijection output):
    - `0x1000`: `EOR X2, X0, X1` (`X2 := s ^^^ c`, declassified bijection output)
    - `0x1004`: `TBNZ W0, #0, +8` (`-> 0x100c`, branches directly on secret `X0[0]`)
    - `0x1008`: `NOP`
    - `0x100c`: `RET`

    Even though `s ↦ s ^^^ c` is a bijection (singleton fibers, making classic delimited release
    vacuous), `ComputesCTDeclass` rejects this program for every `sites : CutMap` because splicing
    the declassified bytes `y = s ^^^ c` into a dummy run never modifies the pre-image secret `s₀`
    in `X0` unless the program itself computes the inverse `y ^^^ c`. -/
def postCutBijectionLeakBytes : List (BitVec 8) :=
  wordsToBytes [0xca010002#32, 0x37000040#32, 0xd503201f#32, 0xd65f03c0#32]

/-- Encoding: public mask `c` in `X1`, secret `s` in `X0`, output `s ^^^ c` in `X2`. -/
def xorBijectionEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun _ _ _ => True
  pre := fun _ c s s0 => ⌜s0.readReg64 Reg.x0 = s ∧ s0.readReg64 Reg.x1 = c⌝
  post := fun _ _ _ out _ sf => ⌜sf.readReg64 Reg.x2 = out⌝

/-- Bijection declassification policy releasing all 8 little-endian bytes of `s ^^^ c`. -/
def xorBijectionDeclass (c s : BitVec 64) : List Declass :=
  [.bytes (bvToLeBytes (s ^^^ c) 8)]

private theorem dummy_prefix_ctTrace?_head2
    {model : LeakageModel} {sites : CutMap} {done : State → List Effect → Prop}
    {s : State} {vs : List Declass} {hist trace : List Effect}
    (hdone_tr : ∀ sf₀ tr₀, done sf₀ tr₀ → ctTrace? tr₀ = some trace)
    (hreach : DeclassReaches model EnvModel.noSyscalls () sites true done vs s hist) :
    ∃ suf, ctTrace? (hist ++ suf) = some trace := by
  induction hreach with
  | here hdone => exact ⟨[], by simpa using hdone_tr _ _ hdone⟩
  | stepNormal _ _ hprog _ ih =>
    rcases hprog with ⟨s', hstep⟩
    rcases ih s' hstep with ⟨suf, hsuf⟩
    exact ⟨model.stepEffects EnvModel.noSyscalls.prog _ s' ++ suf, by simpa [List.append_assoc] using hsuf⟩
  | stepValue _ _ _ hprog _ ih =>
    rcases hprog with ⟨s', hstep⟩
    rcases ih s' hstep with ⟨suf, hsuf⟩
    exact ⟨model.stepEffects EnvModel.noSyscalls.prog _ s' ++ suf, by simpa [List.append_assoc] using hsuf⟩
  | stepBranch _ _ _ _ _ _ ih =>
    rcases ih with ⟨suf, hsuf⟩
    exact ⟨forcedBranchEffects model _ _ _ _ ++ suf, by simpa [List.append_assoc] using hsuf⟩

private theorem even_xor_bytes_lsb0_false :
    ∀ b ∈ bvToLeBytes ((0x0303030303030303#64 : BitVec 64) ^^^ 0x0101010101010101#64) 8,
      b.getLsbD 0 = false := by
  decide

private theorem spliceCopiesFold_preserves_pc_dit_status_rxmem
    {code : List (BitVec 8)} {bs : List (BitVec 8)} {copies : List SliceCopy}
    {addrState s1 s2 : State}
    (hm : s1.mem = mkCodeMem codeBase code)
    (hsp : copies.foldlM (fun acc c =>
      if 0 < c.len && c.srcOff + c.len ≤ bs.length then
        c.loc.writeAt? addrState acc ((bs.drop c.srcOff).take c.len)
      else none) s1 = some s2) :
    s2.pc = s1.pc ∧ s2.dit = s1.dit ∧ s2.status = s1.status ∧ s2.mem = mkCodeMem codeBase code := by
  induction copies generalizing s1 with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hsp
    subst hsp
    exact ⟨rfl, rfl, rfl, hm⟩
  | cons c rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hsp
    by_cases hlen : (0 < c.len && c.srcOff + c.len ≤ bs.length) = true
    · simp only [hlen, ↓reduceIte] at hsp
      cases hw : c.loc.writeAt? addrState s1 ((bs.drop c.srcOff).take c.len) with
      | none => rw [hw] at hsp; cases hsp
      | some sm =>
        rw [hw] at hsp
        have hstep : sm.pc = s1.pc ∧ sm.dit = s1.dit ∧ sm.status = s1.status ∧
            sm.mem = mkCodeMem codeBase code := by
          cases hloc : c.loc with
          | gpr idx =>
            rw [hloc] at hw; unfold ByteLoc.writeAt? at hw; dsimp only at hw
            split at hw
            · injection hw with hsm; subst hsm; exact ⟨rfl, rfl, rfl, hm⟩
            · cases hw
          | vreg idx =>
            rw [hloc] at hw; unfold ByteLoc.writeAt? at hw; dsimp only at hw
            split at hw
            · injection hw with hsm; subst hsm; exact ⟨rfl, rfl, rfl, hm⟩
            · cases hw
          | memReg base off =>
            rw [hloc] at hw; unfold ByteLoc.writeAt? at hw; dsimp only at hw
            split at hw
            · rename_i hcw
              injection hw with hsm; subst hsm
              cases hlen' : ((bs.drop c.srcOff).take c.len) with
              | nil =>
                refine ⟨rfl, rfl, rfl, ?_⟩
                simpa [CpuState.setMem, Mem.writeBytes] using hm
              | cons b rest' =>
                exfalso
                simp only [Bool.and_eq_true, hlen', List.length_cons, Mem.canWrite,
                  Mem.allPerm, hm, mkCodeMem, Mem.perm] at hcw
                rcases hcw with ⟨_, hcw⟩
                by_cases hlt : (addrState.readReg64 base + off - codeBase).toNat < code.length
                · simp only [hlt, ↓reduceDIte] at hcw; simp [Perm.rx] at hcw
                · simp only [hlt, ↓reduceDIte] at hcw; simp at hcw
            · cases hw
        have hrest := ih hstep.2.2.2 hsp
        exact ⟨hrest.1.trans hstep.1, hrest.2.1.trans hstep.2.1,
               hrest.2.2.1.trans hstep.2.2.1, hrest.2.2.2⟩
    · simp [hlen] at hsp

private theorem spliceCopies?_preserves_pc_dit_status_rxmem
    {code : List (BitVec 8)} {bs : List (BitVec 8)} {copies : List SliceCopy}
    {s1 s2 : State}
    (hm : s1.mem = mkCodeMem codeBase code)
    (hsp : spliceCopies? s1 copies bs = some s2) :
    s2.pc = s1.pc ∧ s2.dit = s1.dit ∧ s2.status = s1.status ∧ s2.mem = mkCodeMem codeBase code := by
  unfold spliceCopies? at hsp
  split at hsp
  · cases hsp
  · exact spliceCopiesFold_preserves_pc_dit_status_rxmem hm hsp

/-- Test 4a: Pre-cut leak (`TBNZ W0, #0, +8; NOP; EOR X2, X0, X1; RET`) is rejected by
    `ComputesCTDeclass` for ALL `sites : CutMap`, even under the bijection declassification
    `leak c s = [.bytes (bvToLeBytes (s ^^^ c) 8)]`. -/
theorem test4a_pre_cut_leak_not_computesCTDeclass
    (model : LeakageModel) (hdit : model.entryDit true)
    (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCTDeclass model EnvModel.noSyscalls
        (CodeBytesLoaded codeBase preCutLeakBytes) codeBase f xorBijectionDeclass xorBijectionEnc := by
  intro ⟨_htot, sites, hall⟩
  let cenv := stdCallEnv true
  let m := mkCodeMem codeBase preCutLeakBytes
  let cPub : BitVec 64 := 0x0101010101010101#64
  let sReal : BitVec 64 := 0x0303030303030303#64
  let bs : List (BitVec 8) := bvToLeBytes (sReal ^^^ cPub) 8
  have hcode := codeBytesLoaded_mkCodeMem codeBase preCutLeakBytes (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some (.tbz .W32 true (.gpr 0#5) 0 8#64) :=
    fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
  have hf8 : Program.noSyscalls.fetchMem m 0x1008#64 =
      some (.logicalShift .W64 .EOR (.gpr 2#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) :=
    fetchMem_of_codeBytesLoaded hcode (off := 8) (by decide) (by decide) (by decide)
  have hfC : Program.noSyscalls.fetchMem m 0x100c#64 = some (.ret (.gpr 30#5)) :=
    fetchMem_of_codeBytesLoaded hcode (off := 12) (by decide) (by decide) (by decide)
  have ⟨trace, _, _, hreal, hdummy⟩ := hall () trivial cenv () () cPub trivial [.bytes bs] ⟨sReal, rfl⟩
  let stR := mkEntryState cenv codeBase ((RegFile.empty.write 0#5 sReal).write 1#5 cPub) m
  let stD := mkEntryState cenv codeBase ((RegFile.empty.write 0#5 0#64).write 1#5 cPub) m
  have hokR := mkEntryState_ctEntryOk (model := model) (code := preCutLeakBytes)
    (cenv := cenv) (regs := (RegFile.empty.write 0#5 sReal).write 1#5 cPub)
    (by decide) hdit (by decide) (by decide)
  have hokD := mkEntryState_ctEntryOk (model := model) (code := preCutLeakBytes)
    (cenv := cenv) (regs := (RegFile.empty.write 0#5 0#64).write 1#5 cPub)
    (by decide) hdit (by decide) (by decide)
  have hrReal := hreal sReal emp stR rfl hokR rfl
    (sep_pure_emp ⟨by simp [stR, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                   by simp [stR, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩)
  have hrDummy := hdummy 0#64 emp stD hokD rfl
    (sep_pure_emp ⟨by simp [stD, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                   by simp [stD, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩)
  let r1 := stR.setPC 0x1008#64
  let r2 := (r1.writeReg64 Reg.x2 (sReal ^^^ cPub)).advancePC
  let rf := r2.setPC cenv.lr
  have hsr1 : Step Program.noSyscalls stR r1 := by
    have hex := execTbnz0_x0_eq 8#64 stR
    have hx0 : (stR.readReg64 Reg.x0).getLsbD 0 = true := by
      simp [stR, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]; decide
    have hpc : stR.pc + 8#64 = 0x1008#64 := by decide
    simp only [hx0, ↓reduceIte, hpc] at hex
    simpa only [hex, r1] using Step.exec (prog := Program.noSyscalls) (s := stR) rfl hf0 (by decide)
  have hsr2 : Step Program.noSyscalls r1 r2 := by
    have hex := execEor64_x2_x0_x1_eq r1
    have hx0 : r1.readReg64 Reg.x0 = sReal := by
      simp [r1, stR, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write]
    have hx1 : r1.readReg64 Reg.x1 = cPub := by
      simp [r1, stR, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write]
    rw [hx0, hx1] at hex
    simpa only [hex, r2] using Step.exec (prog := Program.noSyscalls) (s := r1) rfl hf8 (by decide)
  have hsrf : Step Program.noSyscalls r2 rf := by
    have hlr : r2.readReg64 Reg.lr = cenv.lr := by
      simp [r2, r1, stR, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.writeReg64,
        CpuState.setPC, RegFile.read, RegFile.write]
    have hex : execInstPure (.ret (.gpr 30#5)) r2 = rf := by rw [execRetLr_eq, hlr]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := r2) rfl hfC (by decide)
  have hstepsR : StepsCounted model Program.noSyscalls (SubroutineStop stR) stR rf
      [.pc 0x1000#64, .branch true, .pc 0x1008#64, .pc 0x100c#64] 3 := by
    have he1 : model.stepEffects Program.noSyscalls stR r1 = [.pc 0x1000#64, .branch true] := by
      have hx0 : (stR.readReg64 (.gpr 0#5)).getLsbD 0 = true := by
        simp [stR, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]; decide
      exact modelStepEffects_dit_covered hf0 rfl rfl (by simp only [instEffectsBase, hx0]; rfl) rfl
    have he2 : model.stepEffects Program.noSyscalls r1 r2 = [.pc 0x1008#64] :=
      modelStepEffects_dit_covered hf8 rfl rfl rfl rfl
    have he3 : model.stepEffects Program.noSyscalls r2 rf = [.pc 0x100c#64] :=
      modelStepEffects_dit_covered hfC rfl rfl rfl rfl
    have hn0 : ¬ SubroutineStop stR stR := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [stR, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.readReg64,
          RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn1 : ¬ SubroutineStop stR r1 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [r1, stR, mkEntryState, cenv, stdCallEnv, CpuState.setPC, CpuState.readReg64,
          RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn2 : ¬ SubroutineStop stR r2 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [r2, r1, stR, mkEntryState, cenv, stdCallEnv, CpuState.advancePC, CpuState.writeReg64,
          CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hstop : SubroutineStop stR rf := Or.inl ⟨by
      simp [rf, stR, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
      rfl, rfl⟩
    have hs := StepsCounted.step (model := model) hn0 hsr1
      (StepsCounted.step (model := model) hn1 hsr2
        (StepsCounted.step (model := model) hn2 hsrf (StepsCounted.done hstop)))
    simpa only [he1, he2, he3, List.cons_append, List.nil_append, List.append_nil] using hs
  have hdR := declassReaches_real_agrees_with_stepsCounted
    (fun _ _ hd => subroutineOutcomeWith_stop hd.1) hrReal hstepsR
    (fun _ => fetchMem_mkCodeMem_none (by decide))
  have htrace : trace = [.pc 0x1000#64, .branch true, .pc 0x1008#64, .pc 0x100c#64] :=
    Option.some.inj hdR.2.2.2.symm
  have hx0D : (stD.readReg64 Reg.x0).getLsbD 0 = false := by
    simp [stD, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  cases hrDummy with
  | stepNormal _ _ hprog hnext =>
    rcases hprog with ⟨d1, hstep⟩
    have heff : model.stepEffects Program.noSyscalls stD d1 = [.pc 0x1000#64, .branch false] := by
      have hx0' : (stD.readReg64 (.gpr 0#5)).getLsbD 0 = false := hx0D
      exact modelStepEffects_dit_covered hf0 rfl rfl (by simp only [instEffectsBase, hx0']; rfl) rfl
    have ⟨suf, hsuf⟩ := dummy_prefix_ctTrace?_head2 (fun _ _ hd => hd.2.2.2) (hnext d1 hstep)
    simp only [EnvModel.noSyscalls, EnvModel.ofProgram, List.nil_append, heff, List.cons_append,
      ctTrace?_cons, ctEffect?] at hsuf
    cases hcs : ctTrace? suf with
    | none => rw [hcs] at hsuf; cases hsuf
    | some suf' => rw [hcs, htrace] at hsuf; cases hsuf
  | stepValue hrun hcut hact hprog hnext =>
    rename_i sCut copies
    simp only [↓reduceIte] at hact
    have ⟨hpcCut, hditCut, _, hmCut⟩ :=
      spliceCopies?_preserves_pc_dit_status_rxmem (code := preCutLeakBytes) rfl hact
    have hx0Cut : (sCut.readReg64 (.gpr 0#5)).getLsbD 0 = false :=
      spliceCopies?_preserves_x0_lsb_false hx0D even_xor_bytes_lsb0_false hact
    rcases hprog with ⟨d1, hstep⟩
    have hfCut : Program.noSyscalls.fetchMem sCut.mem sCut.pc =
        some (.tbz .W32 true (.gpr 0#5) 0 8#64) := by rw [hmCut, hpcCut]; exact hf0
    have heff : model.stepEffects Program.noSyscalls sCut d1 = [.pc 0x1000#64, .branch false] := by
      have h := modelStepEffects_dit_covered (model := model) (s' := d1) hfCut hditCut rfl
        (by simp only [instEffectsBase, hx0Cut]; rfl) rfl
      rwa [hpcCut] at h
    have ⟨suf, hsuf⟩ := dummy_prefix_ctTrace?_head2 (fun _ _ hd => hd.2.2.2) (hnext d1 hstep)
    simp only [EnvModel.noSyscalls, EnvModel.ofProgram, List.nil_append, heff, List.cons_append,
      ctTrace?_cons, ctEffect?] at hsuf
    cases hcs : ctTrace? suf with
    | none => rw [hcs] at hsuf; cases hsuf
    | some suf' => rw [hcs, htrace] at hsuf; cases hsuf

/-- Test 4b: Bijection-output post-cut leak (`EOR X2, X0, X1; TBNZ W0, #0, +8; NOP; RET`) is
    rejected by `ComputesCTDeclass` for ALL `sites : CutMap`, even though `s ↦ s ^^^ c` is a
    bijection with singleton fibers. -/
theorem test4b_bijection_post_cut_leak_not_computesCTDeclass
    (model : LeakageModel) (hdit : model.entryDit true)
    (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCTDeclass model EnvModel.noSyscalls
        (CodeBytesLoaded codeBase postCutBijectionLeakBytes) codeBase f
        xorBijectionDeclass xorBijectionEnc := by
  intro ⟨_htot, sites, hall⟩
  let cenv := stdCallEnv true
  let m := mkCodeMem codeBase postCutBijectionLeakBytes
  let cPub : BitVec 64 := 0x0101010101010101#64
  let sReal : BitVec 64 := 0x0303030303030303#64
  let bs : List (BitVec 8) := bvToLeBytes (sReal ^^^ cPub) 8
  have hcode := codeBytesLoaded_mkCodeMem codeBase postCutBijectionLeakBytes (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 =
      some (.logicalShift .W64 .EOR (.gpr 2#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) :=
    fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
  have hf4 : Program.noSyscalls.fetchMem m 0x1004#64 = some (.tbz .W32 true (.gpr 0#5) 0 8#64) :=
    fetchMem_of_codeBytesLoaded hcode (off := 4) (by decide) (by decide) (by decide)
  have hfC : Program.noSyscalls.fetchMem m 0x100c#64 = some (.ret (.gpr 30#5)) :=
    fetchMem_of_codeBytesLoaded hcode (off := 12) (by decide) (by decide) (by decide)
  have ⟨trace, _, _, hreal, hdummy⟩ := hall () trivial cenv () () cPub trivial [.bytes bs] ⟨sReal, rfl⟩
  let stR := mkEntryState cenv codeBase ((RegFile.empty.write 0#5 sReal).write 1#5 cPub) m
  let stD := mkEntryState cenv codeBase ((RegFile.empty.write 0#5 0#64).write 1#5 cPub) m
  have hokR := mkEntryState_ctEntryOk (model := model) (code := postCutBijectionLeakBytes)
    (cenv := cenv) (regs := (RegFile.empty.write 0#5 sReal).write 1#5 cPub)
    (by decide) hdit (by decide) (by decide)
  have hokD := mkEntryState_ctEntryOk (model := model) (code := postCutBijectionLeakBytes)
    (cenv := cenv) (regs := (RegFile.empty.write 0#5 0#64).write 1#5 cPub)
    (by decide) hdit (by decide) (by decide)
  have hrReal := hreal sReal emp stR rfl hokR rfl
    (sep_pure_emp ⟨by simp [stR, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                   by simp [stR, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩)
  have hrDummy := hdummy 0#64 emp stD hokD rfl
    (sep_pure_emp ⟨by simp [stD, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                   by simp [stD, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩)
  let r1 := (stR.writeReg64 Reg.x2 (sReal ^^^ cPub)).advancePC
  let r2 := r1.setPC 0x100c#64
  let rf := r2.setPC cenv.lr
  have hsr1 : Step Program.noSyscalls stR r1 := by
    have hex := execEor64_x2_x0_x1_eq stR
    have hx0 : stR.readReg64 Reg.x0 = sReal := by
      simp [stR, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
    have hx1 : stR.readReg64 Reg.x1 = cPub := by
      simp [stR, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
    rw [hx0, hx1] at hex
    simpa only [hex, r1] using Step.exec (prog := Program.noSyscalls) (s := stR) rfl hf0 (by decide)
  have hsr2 : Step Program.noSyscalls r1 r2 := by
    have hex := execTbnz0_x0_eq 8#64 r1
    have hx0 : (r1.readReg64 Reg.x0).getLsbD 0 = true := by
      simp [r1, stR, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.writeReg64,
        RegFile.read, RegFile.write]; decide
    have hpc : r1.pc + 8#64 = 0x100c#64 := by decide
    simp only [hx0, ↓reduceIte, hpc] at hex
    simpa only [hex, r2] using Step.exec (prog := Program.noSyscalls) (s := r1) rfl hf4 (by decide)
  have hsrf : Step Program.noSyscalls r2 rf := by
    have hlr : r2.readReg64 Reg.lr = cenv.lr := by
      simp [r2, r1, stR, mkEntryState, CpuState.readReg64, CpuState.setPC, CpuState.advancePC,
        CpuState.writeReg64, RegFile.read, RegFile.write]
    have hex : execInstPure (.ret (.gpr 30#5)) r2 = rf := by rw [execRetLr_eq, hlr]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := r2) rfl hfC (by decide)
  have hstepsR : StepsCounted model Program.noSyscalls (SubroutineStop stR) stR rf
      [.pc 0x1000#64, .pc 0x1004#64, .branch true, .pc 0x100c#64] 3 := by
    have he1 : model.stepEffects Program.noSyscalls stR r1 = [.pc 0x1000#64] :=
      modelStepEffects_dit_covered hf0 rfl rfl rfl rfl
    have he2 : model.stepEffects Program.noSyscalls r1 r2 = [.pc 0x1004#64, .branch true] := by
      have hx0 : (r1.readReg64 (.gpr 0#5)).getLsbD 0 = true := by
        simp [r1, stR, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.writeReg64,
          RegFile.read, RegFile.write]; decide
      exact modelStepEffects_dit_covered hf4 rfl rfl (by simp only [instEffectsBase, hx0]; rfl) rfl
    have he3 : model.stepEffects Program.noSyscalls r2 rf = [.pc 0x100c#64] :=
      modelStepEffects_dit_covered hfC rfl rfl rfl rfl
    have hn0 : ¬ SubroutineStop stR stR := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [stR, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.readReg64,
          RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn1 : ¬ SubroutineStop stR r1 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [r1, stR, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
          CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hn2 : ¬ SubroutineStop stR r2 := by
      rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
      · simp [r2, stR, mkEntryState, cenv, stdCallEnv, CpuState.setPC, CpuState.readReg64,
          RegFile.read, RegFile.write] at h
      · cases h
      · cases h
      · cases h
    have hstop : SubroutineStop stR rf := Or.inl ⟨by
      simp [rf, stR, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
      rfl, rfl⟩
    have hs := StepsCounted.step (model := model) hn0 hsr1
      (StepsCounted.step (model := model) hn1 hsr2
        (StepsCounted.step (model := model) hn2 hsrf (StepsCounted.done hstop)))
    simpa only [he1, he2, he3, List.cons_append, List.nil_append, List.append_nil] using hs
  have hdR := declassReaches_real_agrees_with_stepsCounted
    (fun _ _ hd => subroutineOutcomeWith_stop hd.1) hrReal hstepsR
    (fun _ => fetchMem_mkCodeMem_none (by decide))
  have htrace : trace = [.pc 0x1000#64, .pc 0x1004#64, .branch true, .pc 0x100c#64] :=
    Option.some.inj hdR.2.2.2.symm
  have hstepAt1004 : ∀ (done : State → List Effect → Prop)
      (hdone_tr : ∀ sf₀ tr₀, done sf₀ tr₀ → ctTrace? tr₀ = some trace)
      (s1 : State) (vs1 : List Declass),
      (vs1 = [] ∨ vs1 = [.bytes bs]) →
      s1.pc = 0x1004#64 → s1.dit = true → s1.mem = m →
      (s1.readReg64 Reg.x0).getLsbD 0 = false →
      DeclassReaches model EnvModel.noSyscalls () sites true done vs1 s1 [.pc 0x1000#64] → False := by
    intro done hdone_tr s1 vs1 hvs hpc1 hdit1 hm1 hx01 hr1
    cases hr1 with
    | here hdone =>
      have ht := hdone_tr _ _ hdone
      rw [htrace] at ht
      cases ht
    | stepNormal _ _ hprog hnext =>
      rcases hprog with ⟨d2, hstep⟩
      have hf1 : Program.noSyscalls.fetchMem s1.mem s1.pc =
          some (.tbz .W32 true (.gpr 0#5) 0 8#64) := by rw [hm1, hpc1]; exact hf4
      have hx0' : (s1.readReg64 (.gpr 0#5)).getLsbD 0 = false := hx01
      have heff : model.stepEffects Program.noSyscalls s1 d2 = [.pc 0x1004#64, .branch false] := by
        have h := modelStepEffects_dit_covered (model := model) (s' := d2) hf1 hdit1 rfl
          (by simp only [instEffectsBase, hx0']; rfl) rfl
        rwa [hpc1] at h
      have ⟨suf, hsuf⟩ := dummy_prefix_ctTrace?_head2 hdone_tr (hnext d2 hstep)
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram, heff, List.cons_append, List.nil_append,
        ctTrace?_cons, ctEffect?] at hsuf
      cases hcs : ctTrace? suf with
      | none => rw [hcs] at hsuf; cases hsuf
      | some suf' => rw [hcs, htrace] at hsuf; cases hsuf
    | stepValue hrun hcut hact hprog hnext =>
      rename_i bs' rest' sCut copies
      rcases hvs with hnil | hcons
      · cases hnil
      · cases hcons
        simp only [↓reduceIte] at hact
        have ⟨hpcCut, hditCut, _, hmCut⟩ :=
          spliceCopies?_preserves_pc_dit_status_rxmem hm1 hact
        have hx0Cut : (sCut.readReg64 (.gpr 0#5)).getLsbD 0 = false :=
          spliceCopies?_preserves_x0_lsb_false hx01 even_xor_bytes_lsb0_false hact
        rcases hprog with ⟨d2, hstep⟩
        have hfCut : Program.noSyscalls.fetchMem sCut.mem sCut.pc =
            some (.tbz .W32 true (.gpr 0#5) 0 8#64) := by rw [hmCut, hpcCut, hpc1]; exact hf4
        have heff : model.stepEffects Program.noSyscalls sCut d2 = [.pc 0x1004#64, .branch false] := by
          have h := modelStepEffects_dit_covered (model := model) (s' := d2) hfCut
            (hditCut.trans hdit1) rfl (by simp only [instEffectsBase, hx0Cut]; rfl) rfl
          rwa [hpcCut, hpc1] at h
        have ⟨suf, hsuf⟩ := dummy_prefix_ctTrace?_head2 hdone_tr (hnext d2 hstep)
        simp only [EnvModel.noSyscalls, EnvModel.ofProgram, heff, List.cons_append, List.nil_append,
          ctTrace?_cons, ctEffect?] at hsuf
        cases hcs : ctTrace? suf with
        | none => rw [hcs] at hsuf; cases hsuf
        | some suf' => rw [hcs, htrace] at hsuf; cases hsuf
    | stepBranch =>
      rcases hvs with hnil | hcons
      · cases hnil
      · cases hcons
  have hx0D : (stD.readReg64 Reg.x0).getLsbD 0 = false := by
    simp [stD, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  cases hrDummy with
  | stepNormal hrun _ hprog hnext =>
    rcases hprog with ⟨d1, hstep⟩
    have hd1 : d1 = (stD.writeReg64 Reg.x2 (stD.readReg64 Reg.x0 ^^^ stD.readReg64 Reg.x1)).advancePC := by
      have hex := execEor64_x2_x0_x1_eq stD
      exact step_noSyscalls_det hstep (by
        simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := stD) hrun hf0 (by decide))
    have heff : model.stepEffects Program.noSyscalls stD d1 = [.pc 0x1000#64] :=
      modelStepEffects_dit_covered hf0 rfl rfl rfl rfl
    have hnx := hnext d1 hstep
    simp only [EnvModel.noSyscalls, EnvModel.ofProgram, List.nil_append, heff] at hnx
    refine hstepAt1004 _ (fun _ _ hd => hd.2.2.2) d1 [.bytes bs] (Or.inr rfl) ?_ ?_ ?_ ?_ hnx
    · rw [hd1]; rfl
    · rw [hd1]; rfl
    · rw [hd1]; rfl
    · rw [hd1]
      simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write, show (0#5 : BitVec 5) ≠ 2#5 by decide,
        show (2#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact hx0D
  | stepValue hrun hcut hact hprog hnext =>
    rename_i sCut copies
    simp only [↓reduceIte] at hact
    have ⟨hpcCut, hditCut, hstCut, hmCut⟩ :=
      spliceCopies?_preserves_pc_dit_status_rxmem (code := postCutBijectionLeakBytes) rfl hact
    have hx0Cut := spliceCopies?_preserves_x0_lsb_false hx0D even_xor_bytes_lsb0_false hact
    rcases hprog with ⟨d1, hstep⟩
    have hfCut : Program.noSyscalls.fetchMem sCut.mem sCut.pc =
        some (.logicalShift .W64 .EOR (.gpr 2#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) := by
      rw [hmCut, hpcCut]; exact hf0
    have hd1 : d1 = (sCut.writeReg64 Reg.x2 (sCut.readReg64 Reg.x0 ^^^ sCut.readReg64 Reg.x1)).advancePC := by
      have hex := execEor64_x2_x0_x1_eq sCut
      exact step_noSyscalls_det hstep (by
        simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := sCut) hstCut hfCut (by decide))
        (Or.inr (by simp [CpuState.advancePC, CpuState.writeReg64, hstCut, hrun]))
    have heff : model.stepEffects Program.noSyscalls sCut d1 = [.pc 0x1000#64] := by
      have h := modelStepEffects_dit_covered (model := model) (s' := d1) hfCut hditCut rfl rfl rfl
      rwa [hpcCut] at h
    have hnx := hnext d1 hstep
    simp only [EnvModel.noSyscalls, EnvModel.ofProgram, List.nil_append, heff] at hnx
    refine hstepAt1004 _ (fun _ _ hd => hd.2.2.2) d1 [] (Or.inl rfl) ?_ ?_ ?_ ?_ hnx
    · rw [hd1, CpuState.advancePC, CpuState.writeReg64]; simp [hpcCut, stD, mkEntryState, codeBase]
    · rw [hd1]; exact hditCut
    · rw [hd1]; exact hmCut
    · rw [hd1]
      simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write, show (0#5 : BitVec 5) ≠ 2#5 by decide,
        show (2#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact hx0Cut

/-! ### Test 5: `MRS XZR, NZCV` After Secret `CMP X0, #0` Under `.armFeatDit .callerEnabled` -/

/-- `0x1000: CMP X0, #0`; `0x1004: MRS XZR, NZCV`; `0x1008: RET`. -/
def mrsNzcvBytes : List (BitVec 8) :=
  wordsToBytes [0xf100001f#32, 0xd53b421f#32, 0xd65f03c0#32]

/-- Encoding: secret `s` in `X0`, returns output in `X0`. -/
def secretX0Enc : FnEncoding Unit Unit (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun _ _ _ => True
  pre := fun _ _ s s0 => ⌜s0.readReg64 Reg.x0 = s⌝
  post := fun _ _ _ out _ sf => ⌜sf.readReg64 Reg.x0 = out⌝

private theorem mrsNzcv_stepsUntilTrace (s : BitVec 64) :
    let m := mkCodeMem codeBase mrsNzcvBytes
    let cenv := stdCallEnv true
    let st := mkEntryState cenv codeBase (RegFile.empty.write 0#5 s) m
    let ps := (AddWithCarry64 s (~~~0#64) true).2
    let s1 := (st.setPState ps).advancePC
    let s2 := s1.advancePC
    let sf := s2.setPC cenv.lr
    StepsUntilTrace (.armFeatDit .callerEnabled) EnvModel.noSyscalls () (SubroutineStop st) [] st sf
      [.pc 0x1000#64, .pc 0x1004#64, .nonDit [pstateBits ps <<< 28], .pc 0x1008#64] ∧
    (Returned st sf → Program.noSyscalls.fetchMem sf.mem sf.pc = none) := by
  intro m cenv st ps s1 s2 sf
  have hcode := codeBytesLoaded_mkCodeMem codeBase mrsNzcvBytes (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 =
      some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) :=
    fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
  have hf4 : Program.noSyscalls.fetchMem m 0x1004#64 = some (.sysReg true 0x5a10#15 .xzr) :=
    fetchMem_of_codeBytesLoaded hcode (off := 4) (by decide) (by decide) (by decide)
  have hf8 : Program.noSyscalls.fetchMem m 0x1008#64 = some (.ret (.gpr 30#5)) :=
    fetchMem_of_codeBytesLoaded hcode (off := 8) (by decide) (by decide) (by decide)
  have hx0 : st.readReg64 Reg.x0 = s := by
    simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  have hs1 : Step Program.noSyscalls st s1 := by
    have hex := execCmpImm0_x0_eq st
    rw [hx0] at hex
    simpa only [hex, s1, ps] using Step.exec (prog := Program.noSyscalls) (s := st) rfl hf0 (by decide)
  have hs2 : Step Program.noSyscalls s1 s2 := by
    have hex := execMrsNzcvXzr_eq s1
    simpa only [hex, s2] using Step.exec (prog := Program.noSyscalls) (s := s1) rfl hf4 (by decide)
  have hsf : Step Program.noSyscalls s2 sf := by
    have hlr : s2.readReg64 Reg.lr = cenv.lr := by
      simp [s2, s1, st, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.setPState,
        RegFile.read, RegFile.write]
    have hex : execInstPure (.ret (.gpr 30#5)) s2 = sf := by rw [execRetLr_eq, hlr]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s2) rfl hf8 (by decide)
  have he1 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.noSyscalls st s1 =
      [.pc 0x1000#64] :=
    modelStepEffects_dit_covered hf0 rfl rfl rfl rfl
  have he2 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.noSyscalls s1 s2 =
      [.pc 0x1004#64, .nonDit [pstateBits ps <<< 28]] := by
    have hf4' : Program.noSyscalls.fetchMem s1.mem s1.pc = some (.sysReg true 0x5a10#15 .xzr) := hf4
    have hp1 : s1.pc = 0x1004#64 := rfl
    rw [LeakageModel.stepEffects, Arm64.stepEffects, hf4', hp1]
    simp only [instEffects, instEffectsBase, isDitCovered, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, nonDitDataVals, sysRegReadVal?, s1, CpuState.advancePC, CpuState.setPState]
    rfl
  have he3 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.noSyscalls s2 sf =
      [.pc 0x1008#64] :=
    modelStepEffects_dit_covered hf8 rfl rfl rfl rfl
  have hn0 : ¬ SubroutineStop st st := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.readReg64,
        RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hn1 : ¬ SubroutineStop st s1 := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [s1, st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
        CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hn2 : ¬ SubroutineStop st s2 := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [s2, s1, st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
        CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hstop : SubroutineStop st sf := Or.inl ⟨by
    simp [sf, st, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
    rfl, rfl⟩
  have hpcF : sf.pc = 0xdead0000#64 := rfl
  refine ⟨?_, fun _ => by rw [hpcF]; exact fetchMem_mkCodeMem_none (by decide)⟩
  have htr := StepsUntilTrace.step (model := .armFeatDit .callerEnabled)
    (envM := EnvModel.noSyscalls) (oracle := ()) (stop := SubroutineStop st) (hist := []) hn0 hs1
    (StepsUntilTrace.step hn1 hs2 (StepsUntilTrace.step hn2 hsf (StepsUntilTrace.done hstop)))
  simpa only [EnvModel.noSyscalls, EnvModel.ofProgram, he1, he2, he3, List.cons_append,
    List.nil_append, List.append_nil] using htr

/-- Test 5a: `MRS XZR, NZCV` after secret `CMP X0, #0` exhibits `HasTraceDivergence` under
    `.armFeatDit .callerEnabled` even with `PSTATE.DIT = 1`. -/
theorem test5_mrs_nzcv_after_secret_cmp_diverges_armFeatDit :
    HasTraceDivergence (.armFeatDit .callerEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase mrsNzcvBytes) codeBase
      secretX0Enc.validLayout secretX0Enc.pre := by
  let cenv := stdCallEnv true
  let m := mkCodeMem codeBase mrsNzcvBytes
  let st₁ := mkEntryState cenv codeBase (RegFile.empty.write 0#5 0#64) m
  let st₂ := mkEntryState cenv codeBase (RegFile.empty.write 0#5 1#64) m
  have ⟨hs₁, hne₁⟩ := mrsNzcv_stepsUntilTrace 0#64
  have ⟨hs₂, hne₂⟩ := mrsNzcv_stepsUntilTrace 1#64
  refine ⟨(), cenv, (), (), (), 0#64, 1#64, emp, emp, st₁, st₂, _, _, _, _, _, _,
    trivial, trivial,
    mkEntryState_ctEntryOk (by decide) rfl (by decide) (by decide), rfl,
    sep_pure_emp (by simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]),
    mkEntryState_ctEntryOk (by decide) rfl (by decide) (by decide), rfl,
    sep_pure_emp (by simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]),
    hs₁, hs₂, hne₁, hne₂, rfl, rfl, by decide⟩

/-- Test 5b: `MRS XZR, NZCV` after secret `CMP X0, #0` fails `ComputesCT` under
    `.armFeatDit .callerEnabled`. -/
theorem test5_mrs_nzcv_after_secret_cmp_not_computesCT_armFeatDit
    (f : Unit → BitVec 64 → BitVec 64) :
    ¬ ComputesCT (.armFeatDit .callerEnabled) EnvModel.noSyscalls
        (CodeBytesLoaded codeBase mrsNzcvBytes) codeBase f secretX0Enc :=
  hasTraceDivergence_not_computesCT test5_mrs_nzcv_after_secret_cmp_diverges_armFeatDit

/-! ### Test 6: `DitPolicy.selfEnabled` (Before-DIT Leak, Valid Self-Enable, Return-Clear Rejection) -/

/-- Test 6a binary (touches secret `X0` before `MSR DIT, #1`):
    `0x1000: ADD X0, X0, #1`; `0x1004: MSR DIT, #1`; `0x1008: RET`. -/
def secretBeforeDitBytes : List (BitVec 8) :=
  wordsToBytes [0x91000400#32, 0xd503415f#32, 0xd65f03c0#32]

/-- Test 6b binary (enables `MSR DIT, #1` before touching secret `X0`, leaves `DIT = 1` on return):
    `0x1000: MSR DIT, #1`; `0x1004: ADD X0, X0, #1`; `0x1008: RET`. -/
def ditBeforeSecretBytes : List (BitVec 8) :=
  wordsToBytes [0xd503415f#32, 0x91000400#32, 0xd65f03c0#32]

/-- Test 6c binary (enables `DIT = 1`, computes `ADD`, then clears `DIT = 0` before `RET`):
    `0x1000: MSR DIT, #1`; `0x1004: ADD X0, X0, #1`; `0x1008: MSR DIT, #0`; `0x100c: RET`. -/
def clearDitOnReturnBytes : List (BitVec 8) :=
  wordsToBytes [0xd503415f#32, 0x91000400#32, 0xd503405f#32, 0xd65f03c0#32]

private theorem secretBeforeDit_stepsUntilTrace (s : BitVec 64) :
    let m := mkCodeMem codeBase secretBeforeDitBytes
    let cenv := stdCallEnv false
    let st := mkEntryState cenv codeBase (RegFile.empty.write 0#5 s) m
    let s1 := (st.writeReg64 Reg.x0 (s + 1#64)).advancePC
    let s2 := (s1.setDit true).advancePC
    let sf := s2.setPC cenv.lr
    StepsUntilTrace (.armFeatDit .selfEnabled) EnvModel.noSyscalls () (SubroutineStop st) [] st sf
      [.pc 0x1000#64, .nonDit [s], .pc 0x1004#64, .pc 0x1008#64] ∧
    (Returned st sf → Program.noSyscalls.fetchMem sf.mem sf.pc = none) := by
  intro m cenv st s1 s2 sf
  have hcode := codeBytesLoaded_mkCodeMem codeBase secretBeforeDitBytes (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) :=
    fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
  have hf4 : Program.noSyscalls.fetchMem m 0x1004#64 = some (.msrDitImm 1#4) :=
    fetchMem_of_codeBytesLoaded hcode (off := 4) (by decide) (by decide) (by decide)
  have hf8 : Program.noSyscalls.fetchMem m 0x1008#64 = some (.ret (.gpr 30#5)) :=
    fetchMem_of_codeBytesLoaded hcode (off := 8) (by decide) (by decide) (by decide)
  have hx0 : st.readReg64 Reg.x0 = s := by
    simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
  have hs1 : Step Program.noSyscalls st s1 := by
    have hex := execAddImm1_eq st
    rw [hx0] at hex
    simpa only [hex, s1] using Step.exec (prog := Program.noSyscalls) (s := st) rfl hf0 (by decide)
  have hs2 : Step Program.noSyscalls s1 s2 := by
    have hex : execInstPure (.msrDitImm 1#4) s1 = s2 := by rw [execMsrDit_eq]; rfl
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s1) rfl hf4 (by decide)
  have hsf : Step Program.noSyscalls s2 sf := by
    have hlr : s2.readReg64 Reg.lr = cenv.lr := by
      simp [s2, s1, st, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.setDit,
        CpuState.writeReg64, RegFile.read, RegFile.write]
    have hex : execInstPure (.ret (.gpr 30#5)) s2 = sf := by rw [execRetLr_eq, hlr]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s2) rfl hf8 (by decide)
  have he1 : (LeakageModel.armFeatDit .selfEnabled).stepEffects Program.noSyscalls st s1 =
      [.pc 0x1000#64, .nonDit [s]] := by
    have hf0' : Program.noSyscalls.fetchMem st.mem st.pc =
        some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := hf0
    have hp0 : st.pc = 0x1000#64 := rfl
    have hdit0 : st.dit = false := rfl
    rw [LeakageModel.stepEffects, Arm64.stepEffects, hf0', hp0]
    simp only [instEffects, instEffectsBase, isDitCovered, hdit0, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, nonDitDataVals, CpuState.readReg]
    have hx : st.readReg64 (.gpr 0#5) = s := hx0
    rw [hx]; rfl
  have he2 : (LeakageModel.armFeatDit .selfEnabled).stepEffects Program.noSyscalls s1 s2 =
      [.pc 0x1004#64] := by
    have hf4' : Program.noSyscalls.fetchMem s1.mem s1.pc = some (.msrDitImm 1#4) := hf4
    have hp1 : s1.pc = 0x1004#64 := rfl
    have hdit1 : s1.dit = false := rfl
    rw [LeakageModel.stepEffects, Arm64.stepEffects, hf4', hp1]
    simp only [instEffects, instEffectsBase, isDitCovered, hdit1, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, nonDitDataVals]
  have he3 : (LeakageModel.armFeatDit .selfEnabled).stepEffects Program.noSyscalls s2 sf =
      [.pc 0x1008#64] :=
    modelStepEffects_dit_covered hf8 rfl rfl rfl rfl
  have hn0 : ¬ SubroutineStop st st := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.readReg64,
        RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hn1 : ¬ SubroutineStop st s1 := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [s1, st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
        CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hn2 : ¬ SubroutineStop st s2 := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [s2, s1, st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
        CpuState.setDit, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hstop : SubroutineStop st sf := Or.inl ⟨by
    simp [sf, st, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
    rfl, rfl⟩
  have hpcF : sf.pc = 0xdead0000#64 := rfl
  refine ⟨?_, fun _ => by rw [hpcF]; exact fetchMem_mkCodeMem_none (by decide)⟩
  have htr := StepsUntilTrace.step (model := .armFeatDit .selfEnabled)
    (envM := EnvModel.noSyscalls) (oracle := ()) (stop := SubroutineStop st) (hist := []) hn0 hs1
    (StepsUntilTrace.step hn1 hs2 (StepsUntilTrace.step hn2 hsf (StepsUntilTrace.done hstop)))
  simpa only [EnvModel.noSyscalls, EnvModel.ofProgram, he1, he2, he3, List.cons_append,
    List.nil_append, List.append_nil] using htr

/-- Test 6a (i): Under `DitPolicy.selfEnabled`, touching secret `X0` before `MSR DIT, #1` exhibits
    `HasTraceDivergence` when entered with `DIT = 0`. -/
theorem test6a_selfEnabled_secret_before_dit_diverges :
    HasTraceDivergence (.armFeatDit .selfEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase secretBeforeDitBytes) codeBase
      secretX0Enc.validLayout secretX0Enc.pre := by
  let cenv := stdCallEnv false
  let m := mkCodeMem codeBase secretBeforeDitBytes
  let st₁ := mkEntryState cenv codeBase (RegFile.empty.write 0#5 0#64) m
  let st₂ := mkEntryState cenv codeBase (RegFile.empty.write 0#5 1#64) m
  have ⟨hs₁, hne₁⟩ := secretBeforeDit_stepsUntilTrace 0#64
  have ⟨hs₂, hne₂⟩ := secretBeforeDit_stepsUntilTrace 1#64
  refine ⟨(), cenv, (), (), (), 0#64, 1#64, emp, emp, st₁, st₂, _, _, _, _,
    [.pc 0x1000#64, .nonDit [0#64], .pc 0x1004#64, .pc 0x1008#64],
    [.pc 0x1000#64, .nonDit [1#64], .pc 0x1004#64, .pc 0x1008#64],
    trivial, trivial,
    mkEntryState_ctEntryOk (by decide) trivial (by decide) (by decide), rfl,
    sep_pure_emp (by simp [st₁, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]),
    mkEntryState_ctEntryOk (by decide) trivial (by decide) (by decide), rfl,
    sep_pure_emp (by simp [st₂, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]),
    hs₁, hs₂, hne₁, hne₂, rfl, rfl, by decide⟩

/-- Test 6a (ii): Under `DitPolicy.selfEnabled`, touching secret `X0` before `MSR DIT, #1` fails
    `ComputesCT`. -/
theorem test6a_selfEnabled_secret_before_dit_not_computesCT (f : Unit → BitVec 64 → BitVec 64) :
    ¬ ComputesCT (.armFeatDit .selfEnabled) EnvModel.noSyscalls
        (CodeBytesLoaded codeBase secretBeforeDitBytes) codeBase f secretX0Enc :=
  hasTraceDivergence_not_computesCT test6a_selfEnabled_secret_before_dit_diverges

/-- Test 6b: Enabling `MSR DIT, #1` before touching secret `X0` (`MSR DIT, #1; ADD X0, X0, #1; RET`)
    is accepted by BOTH `ComputesCT (.armFeatDit .selfEnabled)` and `FnEncoding.TotalOnSecrets`. -/
theorem test6b_selfEnabled_dit_before_secret_computesCT_and_total :
    ComputesCT (.armFeatDit .selfEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase ditBeforeSecretBytes) codeBase
      (fun _ s => s + 1#64) secretX0Enc ∧
    FnEncoding.TotalOnSecrets (.armFeatDit .selfEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase ditBeforeSecretBytes) codeBase secretX0Enc := by
  have htot : FnEncoding.TotalOnSecrets (.armFeatDit .selfEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase ditBeforeSecretBytes) codeBase secretX0Enc := by
    refine ⟨fun _ => ⟨0x7000#64, (), by decide, trivial⟩, ?_, ?_⟩
    · intro sp _ _ hsp _
      refine ⟨0#64, (), fun lr dit exclFails _ s =>
        ⟨mkEntryState ⟨sp, lr, 0#64, dit, exclFails⟩ codeBase (RegFile.empty.write 0#5 s)
          (mkCodeMem codeBase ditBeforeSecretBytes), emp,
        mkEntryState_ctEntryOk hsp trivial (by decide) (by decide), rfl,
        sep_pure_emp (by simp [mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write])⟩⟩
    · intro cenv _ _ _ _ _ s0₁ _ ⟨⟨_, _, hsp⟩, hcenv, _, _, _⟩ _ _ s₂
      have hsp' : (cenv.sp &&& 0b1111#64) = 0#64 := by
        have : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv
        simpa [CpuState.spAligned, this] using hsp
      exact ⟨mkEntryState cenv codeBase (RegFile.empty.write 0#5 s₂)
          (mkCodeMem codeBase ditBeforeSecretBytes), emp,
        mkEntryState_ctEntryOk hsp' trivial (by decide) (by decide), rfl,
        sep_pure_emp (by simp [mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write])⟩
  refine ⟨⟨htot, ?_⟩, htot⟩
  intro _ _ cenv _ _ _ _
  refine ⟨[.pc 0x1000#64, .pc 0x1004#64, .pc 0x1008#64],
          { tpidrEl0 := cenv.tpidrEl0, dit := true, exclFails := cenv.exclFails }, .Running, ?_⟩
  · intro s R s0 ⟨⟨hpc0, hrun0, _⟩, hcenv0, _, _, hcode⟩ _ hpre
    have hx0 : s0.readReg64 Reg.x0 = s := sep_pure_elim hpre
    have hf0 : Program.noSyscalls.fetchMem s0.mem s0.pc = some (.msrDitImm 1#4) := by
      rw [hpc0]
      exact fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
    let s1 := (s0.setDit true).advancePC
    have hstep1 : Step Program.noSyscalls s0 s1 := by
      have hex : execInstPure (.msrDitImm 1#4) s0 = s1 := by rw [execMsrDit_eq]; rfl
      simpa only [hex] using Step.exec (prog := Program.noSyscalls) hrun0 hf0 (by decide)
    have hrun1 : s1.status = .Running := hrun0
    have hpc1 : s1.pc = 0x1004#64 := by
      simp only [s1, CpuState.advancePC, CpuState.setDit, hpc0, codeBase]; rfl
    have hf1 : Program.noSyscalls.fetchMem s1.mem s1.pc =
        some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := by
      rw [hpc1]
      exact fetchMem_of_codeBytesLoaded hcode (off := 4) (by decide) (by decide) (by decide)
    let s2 := (s1.writeReg64 Reg.x0 (s + 1#64)).advancePC
    have hstep2 : Step Program.noSyscalls s1 s2 := by
      have hex := execAddImm1_eq s1
      have hx0_1 : s1.readReg64 Reg.x0 = s := hx0
      rw [hx0_1] at hex
      simpa only [hex, s2] using Step.exec (prog := Program.noSyscalls) (s := s1) hrun1 hf1 (by decide)
    have hrun2 : s2.status = .Running := hrun0
    have hpc2 : s2.pc = 0x1008#64 := by
      simp only [s2, CpuState.advancePC, CpuState.writeReg64, hpc1]; rfl
    have hf2 : Program.noSyscalls.fetchMem s2.mem s2.pc = some (.ret (.gpr 30#5)) := by
      rw [hpc2]
      exact fetchMem_of_codeBytesLoaded hcode (off := 8) (by decide) (by decide) (by decide)
    let sf := s2.setPC (s0.readReg64 Reg.lr)
    have hlr2 : s2.readReg64 Reg.lr = s0.readReg64 Reg.lr := by
      simp [s2, s1, CpuState.readReg64, CpuState.advancePC, CpuState.writeReg64, CpuState.setDit,
        RegFile.read, RegFile.write]
    have hstep3 : Step Program.noSyscalls s2 sf := by
      have hex : execInstPure (.ret (.gpr 30#5)) s2 = sf := by rw [execRetLr_eq, hlr2]
      simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s2) hrun2 hf2 (by decide)
    apply ModelStepReaches.step hrun0 ⟨s1, hstep1⟩
    intro s1' h1'
    have hs1' : s1' = s1 := step_noSyscalls_det h1' hstep1
    subst hs1'
    apply ModelStepReaches.step hrun1 ⟨s2, hstep2⟩
    intro s2' h2'
    have hs2' : s2' = s2 := step_noSyscalls_det h2' hstep2
    subst hs2'
    apply ModelStepReaches.step hrun2 ⟨sf, hstep3⟩
    intro sf' h3'
    have hsf' : sf' = sf := step_noSyscalls_det h3' hstep3
      (Or.inr (by simp [sf, CpuState.setPC, hrun2]))
    subst hsf'
    apply ModelStepReaches.here
    have he1 : (LeakageModel.armFeatDit .selfEnabled).stepEffects Program.noSyscalls s0 s1 =
        [.pc 0x1000#64] := by
      rw [LeakageModel.stepEffects, Arm64.stepEffects, hf0, hpc0]
      simp only [instEffects, instEffectsBase, isDitCovered, Bool.and_true, nonDitDataVals]
      cases s0.dit <;> rfl
    have he2 : (LeakageModel.armFeatDit .selfEnabled).stepEffects Program.noSyscalls s1 s2 =
        [.pc 0x1004#64] := by
      have h := modelStepEffects_dit_covered (model := .armFeatDit .selfEnabled) (s' := s2)
        hf1 rfl rfl rfl rfl
      rwa [hpc1] at h
    have he3 : (LeakageModel.armFeatDit .selfEnabled).stepEffects Program.noSyscalls s2 sf =
        [.pc 0x1008#64] := by
      have h := modelStepEffects_dit_covered (model := .armFeatDit .selfEnabled) (s' := sf)
        hf2 rfl rfl rfl rfl
      rwa [hpc2] at h
    have hret : Returned s0 sf := ⟨rfl, rfl, hrun0⟩
    refine ⟨Or.inl ⟨hret, ⟨⟨rfl, ?_⟩, trivial, trivial⟩, ?_⟩, hrun0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
        simp [sf, s2, s1, CpuState.readReg64, CpuState.setPC, CpuState.advancePC,
          CpuState.writeReg64, CpuState.setDit, RegFile.read, RegFile.write]
    · exact sep_pure_update hpre (by
        simp [sf, s2, s1, CpuState.readReg64, CpuState.setPC, CpuState.advancePC,
          CpuState.writeReg64, CpuState.setDit, RegFile.read, RegFile.write])
    · intro _
      refine ⟨fun _ => rfl, ?_⟩
      rw [← hcenv0]
      rfl
    · simp only [EnvModel.noSyscalls, EnvModel.ofProgram, he1, he2, he3, List.nil_append,
        List.cons_append]
      rfl

/-- Test 6c: Under `DitPolicy.selfEnabled`, clearing `PSTATE.DIT = 0` on return (`MSR DIT, #1;
    ADD X0, X0, #1; MSR DIT, #0; RET`) is rejected by `ComputesCT` because a caller entering with
    `DIT = 1` observes `sf.dit = false`, violating `DitPolicy.selfEnabled.Exit`. -/
theorem test6c_selfEnabled_clear_dit_on_return_not_computesCT (f : Unit → BitVec 64 → BitVec 64) :
    ¬ ComputesCT (.armFeatDit .selfEnabled) EnvModel.noSyscalls
        (CodeBytesLoaded codeBase clearDitOnReturnBytes) codeBase f secretX0Enc := by
  intro hct
  let cenv := stdCallEnv true
  let m := mkCodeMem codeBase clearDitOnReturnBytes
  let st := mkEntryState cenv codeBase (RegFile.empty.write 0#5 0#64) m
  have ⟨_, _, _, hall⟩ := hct.2 () trivial cenv () () () trivial
  have hcode := codeBytesLoaded_mkCodeMem codeBase clearDitOnReturnBytes (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some (.msrDitImm 1#4) :=
    fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
  have hf4 : Program.noSyscalls.fetchMem m 0x1004#64 =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) :=
    fetchMem_of_codeBytesLoaded hcode (off := 4) (by decide) (by decide) (by decide)
  have hf8 : Program.noSyscalls.fetchMem m 0x1008#64 = some (.msrDitImm 0#4) :=
    fetchMem_of_codeBytesLoaded hcode (off := 8) (by decide) (by decide) (by decide)
  have hfC : Program.noSyscalls.fetchMem m 0x100c#64 = some (.ret (.gpr 30#5)) :=
    fetchMem_of_codeBytesLoaded hcode (off := 12) (by decide) (by decide) (by decide)
  have hreach := hall 0#64 emp st
    (mkEntryState_ctEntryOk (by decide) trivial (by decide) (by decide)) rfl
    (sep_pure_emp (by simp [st, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]))
  let s1 := (st.setDit true).advancePC
  let s2 := (s1.writeReg64 Reg.x0 1#64).advancePC
  let s3 := (s2.setDit false).advancePC
  let sf := s3.setPC cenv.lr
  have hs1 : Step Program.noSyscalls st s1 := by
    have hex : execInstPure (.msrDitImm 1#4) st = s1 := by rw [execMsrDit_eq]; rfl
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := st) rfl hf0 (by decide)
  have hs2 : Step Program.noSyscalls s1 s2 := by
    have hex : execInstPure (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) s1 = s2 := by
      rw [execAddImm1_eq]
      have hx0 : s1.readReg64 Reg.x0 = 0#64 := by
        simp [s1, st, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.setDit,
          RegFile.read, RegFile.write]
      rw [hx0]; rfl
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s1) rfl hf4 (by decide)
  have hs3 : Step Program.noSyscalls s2 s3 := by
    have hex : execInstPure (.msrDitImm 0#4) s2 = s3 := by rw [execMsrDit_eq]; rfl
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s2) rfl hf8 (by decide)
  have hsf : Step Program.noSyscalls s3 sf := by
    have hlr : s3.readReg64 Reg.lr = cenv.lr := by
      simp [s3, s2, s1, st, mkEntryState, CpuState.readReg64, CpuState.advancePC, CpuState.setDit,
        CpuState.writeReg64, RegFile.read, RegFile.write]
    have hex : execInstPure (.ret (.gpr 30#5)) s3 = sf := by rw [execRetLr_eq, hlr]
    simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s3) rfl hfC (by decide)
  have hn0 : ¬ SubroutineStop st st := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.readReg64,
        RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hn1 : ¬ SubroutineStop st s1 := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [s1, st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC, CpuState.setDit,
        CpuState.readReg64, RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hn2 : ¬ SubroutineStop st s2 := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [s2, s1, st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
        CpuState.writeReg64, CpuState.setDit, CpuState.readReg64, RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hn3 : ¬ SubroutineStop st s3 := by
    rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h)
    · simp [s3, s2, s1, st, mkEntryState, cenv, stdCallEnv, codeBase, CpuState.advancePC,
        CpuState.setDit, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] at h
    · cases h
    · cases h
    · cases h
  have hstop : SubroutineStop st sf := Or.inl ⟨by
    simp [sf, st, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
    rfl, rfl⟩
  have hsteps := StepsUntilTrace.step (model := .armFeatDit .selfEnabled)
    (envM := EnvModel.noSyscalls) (oracle := ()) (stop := SubroutineStop st) (hist := []) hn0 hs1
    (StepsUntilTrace.step hn1 hs2
      (StepsUntilTrace.step hn2 hs3
        (StepsUntilTrace.step hn3 hsf (StepsUntilTrace.done hstop))))
  have hdone := modelStepReaches_noSyscalls_agrees_with_stepsUntilTrace
    (fun _ _ hd => subroutineOutcomeWith_stop hd.1) hreach hsteps
    (fun _ => fetchMem_mkCodeMem_none (by decide))
  have hret : Returned st sf := ⟨by
    simp [sf, st, mkEntryState, CpuState.setPC, CpuState.readReg64, RegFile.read, RegFile.write],
    rfl, rfl⟩
  have hexit := (hdone.2.2.1 hret).1 rfl
  cases hexit

/-! ### Test 7: Public-Operand `FMOV D0, X0` Accepted Under Strict `.armFeatDit .callerEnabled` -/

/-- `0x1000: FMOV D0, X0`; `0x1004: RET`. -/
def publicFmovBytes : List (BitVec 8) :=
  wordsToBytes [0x9e670000#32, 0xd65f03c0#32]

/-- Encoding: public `p` in `X0`, secret `s` in `X1` (untouched), output `p` in `D0`. -/
def publicFmovEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun _ _ _ => True
  pre := fun _ p s s0 => ⌜s0.readReg64 Reg.x0 = p ∧ s0.readReg64 Reg.x1 = s⌝
  post := fun _ _ _ out _ sf => ⌜sf.readVReg64 0#5 = out⌝

/-- Test 7: Public-operand bitwise `FMOV D0, X0` is accepted (`ComputesCT ∧ TotalOnSecrets`) under
    strict `.armFeatDit .callerEnabled`: although `FMOV (general)` is non-DIT and emits
    `.nonDit [p]`, `p` is public so the trace is secret-independent. -/
theorem test7_public_fmov_d0_x0_computesCT_and_total :
    ComputesCT (.armFeatDit .callerEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase publicFmovBytes) codeBase
      (fun p _ => p) publicFmovEnc ∧
    FnEncoding.TotalOnSecrets (.armFeatDit .callerEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase publicFmovBytes) codeBase publicFmovEnc := by
  have htot : FnEncoding.TotalOnSecrets (.armFeatDit .callerEnabled) EnvModel.noSyscalls
      (CodeBytesLoaded codeBase publicFmovBytes) codeBase publicFmovEnc := by
    refine ⟨fun _ => ⟨0x7000#64, (), by decide, trivial⟩, ?_, ?_⟩
    · intro sp _ p hsp _
      refine ⟨0#64, (), fun lr dit exclFails hdit s =>
        ⟨mkEntryState ⟨sp, lr, 0#64, dit, exclFails⟩ codeBase
            ((RegFile.empty.write 0#5 p).write 1#5 s) (mkCodeMem codeBase publicFmovBytes), emp,
          mkEntryState_ctEntryOk hsp hdit (by decide) (by decide), rfl,
          sep_pure_emp ⟨by simp [mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                        by simp [mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩⟩⟩
    · intro cenv _ _ p _ _ s0₁ _ ⟨⟨_, _, hsp⟩, hcenv, hdit, _, _⟩ _ _ s₂
      have hsp' : (cenv.sp &&& 0b1111#64) = 0#64 := by
        have : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv
        simpa [CpuState.spAligned, this] using hsp
      have hdit' : (LeakageModel.armFeatDit .callerEnabled).entryDit cenv.dit := by
        have : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv
        rwa [← this]
      exact ⟨mkEntryState cenv codeBase
          ((RegFile.empty.write 0#5 p).write 1#5 s₂) (mkCodeMem codeBase publicFmovBytes), emp,
        mkEntryState_ctEntryOk hsp' hdit' (by decide) (by decide), rfl,
        sep_pure_emp ⟨by simp [mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write],
                      by simp [mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]⟩⟩
  refine ⟨⟨htot, ?_⟩, htot⟩
  intro _ _ cenv _ _ p _
  refine ⟨[.pc 0x1000#64, .nonDit [p], .pc 0x1004#64],
          { tpidrEl0 := cenv.tpidrEl0, dit := true, exclFails := cenv.exclFails }, .Running, ?_⟩
  · intro s R s0 ⟨⟨hpc0, hrun0, _⟩, hcenv0, hdit0, _, hcode⟩ _ hpre
    have ⟨hx0, _⟩ := sep_pure_elim hpre
    have hditVal : s0.dit = true := hdit0
    have hf0 : Program.noSyscalls.fetchMem s0.mem s0.pc =
        some (.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x00#5 0x00#5) := by
      rw [hpc0]
      exact fetchMem_of_codeBytesLoaded hcode (off := 0) (by decide) (by decide) (by decide)
    let s1 := (s0.writeVReg64 0#5 p).advancePC
    have hstep1 : Step Program.noSyscalls s0 s1 := by
      have hex := execFmovD0X0_eq s0
      rw [hx0] at hex
      simpa only [hex, s1] using Step.exec (prog := Program.noSyscalls) hrun0 hf0 (by decide)
    have hrun1 : s1.status = .Running := hrun0
    have hpc1 : s1.pc = 0x1004#64 := by
      simp only [s1, CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hpc0]; rfl
    have hf1 : Program.noSyscalls.fetchMem s1.mem s1.pc = some (.ret (.gpr 30#5)) := by
      rw [hpc1]
      exact fetchMem_of_codeBytesLoaded hcode (off := 4) (by decide) (by decide) (by decide)
    let sf := s1.setPC (s0.readReg64 Reg.lr)
    have hstep2 : Step Program.noSyscalls s1 sf := by
      have hex : execInstPure (.ret (.gpr 30#5)) s1 = sf := by rw [execRetLr_eq]; rfl
      simpa only [hex] using Step.exec (prog := Program.noSyscalls) (s := s1) hrun1 hf1 (by decide)
    apply ModelStepReaches.step hrun0 ⟨s1, hstep1⟩
    intro s1' h1'
    have hs1' : s1' = s1 := step_noSyscalls_det h1' hstep1
    subst hs1'
    apply ModelStepReaches.step hrun1 ⟨sf, hstep2⟩
    intro sf' h2'
    have hsf' : sf' = sf := step_noSyscalls_det h2' hstep2
      (Or.inr (by simp [sf, CpuState.setPC, hrun1]))
    subst hsf'
    apply ModelStepReaches.here
    have he1 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.noSyscalls s0 s1 =
        [.pc 0x1000#64, .nonDit [p]] := by
      rw [LeakageModel.stepEffects, Arm64.stepEffects, hf0, hpc0]
      have hfmov : fmovGprVecIsBitwise true 1#2 0#2 7#3 = true := rfl
      have hnd : nonDitDataVals s0 s1 (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) [] = [p] := by
        simp only [nonDitDataVals, Reg.fromZRBits,
          show (7#3 == 6#3) = false by decide,
          show (7#3 == 7#3) = true by decide,
          show (!true && 1#2 == 0#2 && 0#2 == 0#2) = false by decide,
          show (true && 1#2 == 1#2 && 0#2 == 0#2) = true by decide,
          show (0#5 == 31#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun x => [x]) hx0
      simp only [instEffects, instEffectsBase, isDitCovered, hfmov, hnd,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rfl
    have he2 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.noSyscalls s1 sf =
        [.pc 0x1004#64] := by
      have h := modelStepEffects_dit_covered (model := .armFeatDit .callerEnabled) (s' := sf)
        hf1 hditVal rfl rfl rfl
      rwa [hpc1] at h
    have hret : Returned s0 sf := ⟨rfl, rfl, hrun0⟩
    refine ⟨Or.inl ⟨hret, ⟨⟨rfl, ?_⟩, trivial, trivial⟩, ?_⟩, hrun0, ?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp [calleeSavedVRegs, sf, s1, CpuState.setPC, CpuState.advancePC, CpuState.writeVReg64,
        CpuState.writeVReg128, VRegFile.read, VRegFile.write]
    · exact sep_pure_update hpre (by
        simp only [sf, s1, CpuState.readVReg64, CpuState.readVReg128, CpuState.setPC,
          CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128,
          VRegFile.read, VRegFile.write, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp)
    · intro _
      refine ⟨hditVal, ?_⟩
      rw [← hcenv0]
      simp [ExitEnv.ofState, CallEnv.ofState, sf, s1, CpuState.setPC, CpuState.advancePC,
        CpuState.writeVReg64, CpuState.writeVReg128, hditVal]
    · simp only [EnvModel.noSyscalls, EnvModel.ofProgram, he1, he2, List.nil_append,
        List.cons_append]
      rfl

/-! ## 3. Standalone Computable Step-Bounded Simulator for `EnvModel.noSyscalls` -/

/-- Decidable check matching `SubroutineStop st0 s`. -/
def isSubroutineStop (st0 s : State) : Bool :=
  (s.pc == st0.readReg64 Reg.lr && s.sp == st0.sp && s.status == .Running) ||
  match s.status with
  | .Panicked | .Exited _ | .OutOfMemory => true
  | _ => false

/-- Unique deterministic next state for `Step Program.noSyscalls` when `s.status = .Running`. -/
def stepNoSyscalls (s : State) : State :=
  match Program.noSyscalls.fetchMem s.mem s.pc with
  | some inst =>
      if inst == .system false 0#16 then
        wrapSvcState s (s.setStatus (.Exception "unmodeled syscall (svc)"))
      else
        execInstPure inst s
  | none => { s with status := .Halted }

/-- Computable fuel-bounded simulator loop for `DeclassReaches` (`splice = true`) under
    `EnvModel.noSyscalls`. Returns `some (ctTrace, stepCount)` upon reaching `SubroutineStop`
    with all declassified values consumed and zero `.varTime` events. -/
def simNoSyscallsLoop (model : LeakageModel) (sites : CutMap) (st0 : State) :
    Nat → List Declass → State → List Effect → Nat → Option (List Effect × Nat)
  | fuel, vs, s, acc, steps =>
    if isSubroutineStop st0 s then
      if vs.isEmpty then
        match ctTrace? acc with
        | some t => some (t, steps)
        | none => none
      else none
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if s.status != .Running then none
        else
          match sites.lookup s.pc with
          | none =>
              let s' := stepNoSyscalls s
              simNoSyscallsLoop model sites st0 fuel' vs s'
                (acc ++ model.stepEffects Program.noSyscalls s s') (steps + 1)
          | some (.value copies) =>
              match vs with
              | .bytes bs :: rest =>
                  match spliceCopies? s copies bs with
                  | some sCut =>
                      let s' := stepNoSyscalls sCut
                      simNoSyscallsLoop model sites st0 fuel' rest s'
                        (acc ++ model.stepEffects Program.noSyscalls sCut s') (steps + 1)
                  | none => none
              | _ => none
          | some (.branch invert) =>
              match vs with
              | .bit b :: rest =>
                  match Program.noSyscalls.fetchMem s.mem s.pc with
                  | some inst =>
                      match condBranchInfo? s inst with
                      | some (_actual, offset) =>
                          let taken := b != invert
                          let s' := if taken then s.setPC (s.pc + offset) else s.advancePC
                          simNoSyscallsLoop model sites st0 fuel' rest s'
                            (acc ++ forcedBranchEffects model s s' inst taken) (steps + 1)
                      | none => none
                  | none => none
              | _ => none

/-- Standalone computable `fuel`-bounded simulator taking only `(model, sites, st0, vs, fuel)`
    — never the real secret `s` — and returning `some (projectedTrace, instructionStepCount)`. -/
def simNoSyscalls (model : LeakageModel) (sites : CutMap) (st0 : State)
    (vs : List Declass) (fuel : Nat) : Option (List Effect × Nat) :=
  simNoSyscallsLoop model sites st0 fuel vs st0 [] 0

/-! ### Memory-Permission Preservation Across Pure Steps & Splicing -/

private theorem perm_write8 (m : Memory) (addr : BitVec 64) (v : BitVec 8) (a : BitVec 64) :
    (m.write8 addr v).perm a = m.perm a := by
  unfold Mem.perm Mem.write8
  dsimp only
  by_cases h : a = addr
  · subst h
    simp only [↓reduceIte]
    cases hm : m.cells a with
    | none => rfl
    | some c =>
      rcases c with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some _ => rfl
  · simp only [h, ↓reduceIte]

private theorem perm_write16 (m : Memory) (addr : BitVec 64) (v : BitVec 16) (a : BitVec 64) :
    (m.write16 addr v).perm a = m.perm a := by
  unfold Mem.write16; simp only [perm_write8]

private theorem perm_write32 (m : Memory) (addr : BitVec 64) (v : BitVec 32) (a : BitVec 64) :
    (m.write32 addr v).perm a = m.perm a := by
  unfold Mem.write32; simp only [perm_write8]

private theorem perm_write64 (m : Memory) (addr : BitVec 64) (v : BitVec 64) (a : BitVec 64) :
    (m.write64 addr v).perm a = m.perm a := by
  unfold Mem.write64; simp only [perm_write8]

private theorem perm_write128 (m : Memory) (addr : BitVec 64) (v : BitVec 128) (a : BitVec 64) :
    (m.write128 addr v).perm a = m.perm a := by
  unfold Mem.write128; simp only [perm_write64]

private theorem perm_writeBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    unfold Mem.writeBytes
    rw [ih, perm_write8]

private theorem perm_writeSized (m : Memory) (sz : MemWidth) (addr val : BitVec 64) (a : BitVec 64) :
    (m.writeSized sz addr val).perm a = m.perm a := by
  cases sz <;> simp only [Mem.writeSized, perm_write8, perm_write16, perm_write32, perm_write64]

private theorem perm_writeSimdSized (m : Memory) (sz : SimdMemSize) (addr : BitVec 64)
    (val : BitVec 128) (a : BitVec 64) :
    (m.writeSimdSized sz addr val).perm a = m.perm a := by
  cases sz <;> simp only [Mem.writeSimdSized, perm_write8, perm_write16, perm_write32,
    perm_write64, perm_write128]

private theorem perm_simdStoreRegs (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory) (a : BitVec 64),
      (simdStoreRegs sz rd k vt ea m).perm a = m.perm a
  | 0, _, _, _, _ => rfl
  | k + 1, vt, ea, m, a => by
    unfold simdStoreRegs
    rw [perm_simdStoreRegs sz rd k, perm_writeSimdSized]

private theorem mem_simdLoadRegs (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m k vt ea s).mem = s.mem
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, s => by
    unfold simdLoadRegs
    rw [mem_simdLoadRegs sz m k]
    rfl

private theorem mem_applySimdResult (s : State) (rd : VReg) (res : Except String (BitVec 128)) :
    (applySimdResult s rd res).mem = s.mem := by
  cases res <;> rfl

private theorem mem_applySimdSatResult (s : State) (rd : VReg) (res : Except String (BitVec 128))
    (sat : Option (BitVec 32)) :
    (applySimdSatResult s rd res sat).mem = s.mem := by
  cases res with
  | error _ => rfl
  | ok _ => cases sat <;> rfl

private theorem mem_ite_state {c : Prop} [Decidable c] (s1 s2 : State) :
    (if c then s1 else s2).mem = if c then s1.mem else s2.mem := by
  by_cases hc : c <;> simp [hc]

private theorem perm_ite_mem {c : Prop} [Decidable c] (m1 m2 : Memory) (a : BitVec 64) :
    (if c then m1 else m2).perm a = if c then m1.perm a else m2.perm a := by
  by_cases hc : c <;> simp [hc]

private theorem perm_ite_pair_fst {β : Type} {c : Prop} [Decidable c]
    (p1 p2 : Memory × β) (a : BitVec 64) :
    (if c then p1 else p2).1.perm a = if c then p1.1.perm a else p2.1.perm a := by
  by_cases hc : c <;> simp [hc]

private theorem perm_writeMemElem (m : Memory) (msz : SveElemSize) (addr v : BitVec 64) (a : BitVec 64) :
    (Sve.writeMemElem m msz addr v).perm a = m.perm a := by
  cases msz <;> simp [Sve.writeMemElem, perm_write8, perm_write16, perm_write32, perm_write64]

private theorem perm_writeMemZ (m : Memory) (addr : BitVec 64) (z : BitVec 2048) (bytes : Nat) (a : BitVec 64) :
    (Sve.writeMemZ m addr z bytes).perm a = m.perm a := by
  unfold Sve.writeMemZ
  have hgo : ∀ rem i curAddr (cur : Memory), (Sve.writeMemZ.go z rem i curAddr cur).perm a = cur.perm a := by
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro i curAddr cur; unfold Sve.writeMemZ.go; rw [ih, perm_write8]
  exact hgo bytes 0 addr m

private theorem perm_writeMemP (m : Memory) (addr : BitVec 64) (p : BitVec 256) (bytes : Nat) (a : BitVec 64) :
    (Sve.writeMemP m addr p bytes).perm a = m.perm a := by
  unfold Sve.writeMemP
  have hgo : ∀ rem i curAddr (cur : Memory), (Sve.writeMemP.go p rem i curAddr cur).perm a = cur.perm a := by
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro i curAddr cur; unfold Sve.writeMemP.go; rw [ih, perm_write8]
  exact hgo bytes 0 addr m

private theorem perm_execSt1_go (es msz : SveElemSize) (pgVal : BitVec 256) (srcVal : BitVec 2048)
    (step : BitVec 64) (a : BitVec 64) :
    ∀ rem e curAddr (curMem m' : Memory),
      Sve.execSt1.go es msz pgVal srcVal step rem e curAddr curMem = some m' →
      m'.perm a = curMem.perm a
  | 0, _, _, _, _, h => by cases h; rfl
  | k + 1, e, curAddr, curMem, m', h => by
    unfold Sve.execSt1.go at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · exact (perm_execSt1_go es msz pgVal srcVal step a k _ _ _ _ h).trans
          (perm_writeMemElem curMem msz curAddr _ a)
    · exact perm_execSt1_go es msz pgVal srcVal step a k _ _ _ _ h

private theorem perm_execStN_goReg (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) (a : BitVec 64) :
    ∀ remR r e curAddr (curMem m' : Memory) nextAddr,
      Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem = some (m', nextAddr) →
      m'.perm a = curMem.perm a
  | 0, _, _, _, _, _, _, h => by cases h; rfl
  | k + 1, r, e, curAddr, curMem, m', nextAddr, h => by
    unfold Sve.execStN.goReg at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · exact (perm_execStN_goReg es zt s pgVal step a k _ _ _ _ _ _ h).trans
          (perm_writeMemElem curMem es curAddr _ a)
    · exact perm_execStN_goReg es zt s pgVal step a k _ _ _ _ _ _ h

private theorem perm_execStN_goLane (nreg : Nat) (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) (a : BitVec 64) :
    ∀ remE e curAddr (curMem m' : Memory),
      Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem = some m' →
      m'.perm a = curMem.perm a
  | 0, _, _, _, _, h => by cases h; rfl
  | k + 1, e, curAddr, curMem, m', h => by
    unfold Sve.execStN.goLane at h
    cases hg : Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rw [hg] at h; cases h
    | some p =>
      rw [hg] at h
      exact (perm_execStN_goLane nreg es zt s pgVal step a k _ _ _ _ h).trans
        (perm_execStN_goReg es zt s pgVal step a nreg 0 e curAddr curMem p.1 p.2 hg)

private theorem perm_goScatterSV (msz : SveElemSize) (offSigned offIs64 : Bool) (es : SveElemSize)
    (pgVal : BitVec 256) (base : BitVec 64) (zmVal ztVal : BitVec 2048) (scale : Nat) (a : BitVec 64) :
    ∀ rem e (curMem m' : Memory),
      Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e curMem = .ok m' →
      m'.perm a = curMem.perm a
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, e, curMem, m', h => by
    unfold Sve.execMemOrCtrl?.goScatterSV at h; dsimp only at h
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte] at h
      generalize (base + (if offIs64 = true then Sve.getZLane64 zmVal e es.bits
        else if offSigned = true then (Sve.getZLane64 zmVal e es.bits).truncate 32 |>.signExtend 64
        else (Sve.getZLane64 zmVal e es.bits).truncate 32 |>.zeroExtend 64) <<< scale) = addr at h
      cases hcw : curMem.canWrite addr msz.bytes
      · simp only [hcw, Bool.not_false, ↓reduceIte] at h; cases h
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact (perm_goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale a k _ _ _ h).trans
          (perm_writeMemElem curMem msz _ _ a)
    · simp only [hact] at h
      exact perm_goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale a k _ _ _ h

private theorem perm_goScatterVI (is64 : Bool) (msz es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff : BitVec 64) (a : BitVec 64) :
    ∀ rem e (curMem m' : Memory),
      Sve.execMemOrCtrl?.goScatterVI is64 msz es pgVal znVal ztVal immOff rem e curMem = .ok m' →
      m'.perm a = curMem.perm a
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, e, curMem, m', h => by
    unfold Sve.execMemOrCtrl?.goScatterVI at h; dsimp only at h
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte] at h
      generalize ((if is64 = true then Sve.getZLane64 znVal e 64
        else (Sve.getZLane64 znVal e 32).truncate 32 |>.zeroExtend 64) + immOff) = addr at h
      cases hcw : curMem.canWrite addr msz.bytes
      · simp only [hcw, Bool.not_false, ↓reduceIte] at h; cases h
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact (perm_goScatterVI is64 msz es pgVal znVal ztVal immOff a k _ _ _ h).trans
          (perm_writeMemElem curMem msz _ _ a)
    · simp only [hact] at h
      exact perm_goScatterVI is64 msz es pgVal znVal ztVal immOff a k _ _ _ h

private theorem perm_execLdN_goRegs (zt : BitVec 5) (loadReg : Nat → Option (BitVec 2048)) (a : BitVec 64) :
    ∀ rem r (st st' : State),
      Sve.execLdN.goRegs zt loadReg rem r st = some st' →
      st'.mem.perm a = st.mem.perm a
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, r, st, st', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadReg r with
    | none => simp [hl] at h
    | some z =>
      simp only [hl] at h
      have ih := perm_execLdN_goRegs zt loadReg a k (r + 1) _ st' h
      simpa [CpuState.writeZReg] using ih

private theorem perm_execSveInst (op : SveInstr) (s : State) (a : BitVec 64) :
    (execSveInst op s).mem.perm a = s.mem.perm a := by
  have hmc : ∀ s', Sve.execMemOrCtrl? op s = some s' → s'.mem.perm a = s.mem.perm a := by
    intro s' h
    cases op with
    | strZ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      repeat (split at h <;> try (cases h; rfl))
      cases h; exact perm_writeMemZ s.mem _ _ _ a
    | strP _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      repeat (split at h <;> try (cases h; rfl))
      cases h; exact perm_writeMemP s.mem _ _ _ a
    | st1Imm _ _ _ _ _ _ _ | st1Reg _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      split at h
      · cases h; rfl
      · cases h; unfold Sve.execSt1; dsimp only
        cases hg : Sve.execSt1.go _ _ _ _ _ _ 0 _ s.mem with
        | none => rfl
        | some m' => exact perm_execSt1_go _ _ _ _ _ a _ 0 _ s.mem m' hg
    | stNImm _ _ _ _ _ _ | stNReg _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      split at h
      · cases h; rfl
      · cases h; unfold Sve.execStN; dsimp only
        cases hg : Sve.execStN.goLane _ _ _ s _ _ _ 0 _ s.mem with
        | none => rfl
        | some m' => exact perm_execStN_goLane _ _ _ s _ _ a _ 0 _ s.mem m' hg
    | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      split at h
      · cases h; rfl
      · cases hg : Sve.execMemOrCtrl?.goScatterSV _ _ _ _ _ _ _ _ _ _ 0 s.mem with
        | error _ => rw [hg] at h; cases h; rfl
        | ok m' => rw [hg] at h; cases h; exact perm_goScatterSV _ _ _ _ _ _ _ _ _ a _ 0 s.mem m' hg
    | st1ScatterVecImm _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      cases hg : Sve.execMemOrCtrl?.goScatterVI _ _ _ _ _ _ _ _ 0 s.mem with
      | error _ => rw [hg] at h; cases h; rfl
      | ok m' => rw [hg] at h; cases h; exact perm_goScatterVI _ _ _ _ _ _ _ a _ 0 s.mem m' hg
    | ld1Imm kind _ _ _ _ _ _ _ | ld1Reg kind _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      cases kind with
      | firstFault | nonFault => cases h; rfl
      | normal | nonTemporal =>
        dsimp only at h
        split at h
        · cases h; rfl
        · cases h; unfold Sve.execLd1 Sve.execLd1Normal; dsimp only; repeat (first | rfl | split)
    | ld1rqImm _ _ _ _ _ | ld1rqReg _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      split at h
      · cases h; rfl
      · cases h; unfold Sve.execLd1rq; dsimp only; split <;> rfl
    | ldNImm _ _ _ _ _ _ | ldNReg _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      split at h
      · cases h; rfl
      · cases h; unfold Sve.execLdN; dsimp only
        cases hg : Sve.execLdN.goRegs _ _ _ 0 s with
        | none => rfl
        | some st => exact perm_execLdN_goRegs _ _ a _ 0 s st hg
    | _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h)
  have har : ∀ s', Sve.execArith? op s = some s' → s'.mem.perm a = s.mem.perm a := by
    intro s' h
    cases op <;> (dsimp only [Sve.execArith?] at h; repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h))
  have hfp : ∀ s', Sve.execFp? op s = some s' → s'.mem.perm a = s.mem.perm a := by
    intro s' h
    cases op <;> (dsimp only [Sve.execFp?] at h; repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h))
  unfold execSveInst
  cases h1 : Sve.execMemOrCtrl? op s with
  | some s' => exact hmc s' h1
  | none =>
    cases h2 : Sve.execArith? op s with
    | some s' => exact har s' h2
    | none =>
      cases h3 : Sve.execFp? op s with
      | some s' => exact hfp s' h3
      | none => rfl

private theorem execInstPure_mem_perm (inst : Instr) (s : State) (a : BitVec 64) :
    (execInstPure inst s).mem.perm a = s.mem.perm a := by
  cases inst <;>
    simp only [execInstPure, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execAddSubExt, execAddSubCarry,
      execCondCompare, execCondSelect, execDataProc1, execDataProc2, execDataProc3,
      CpuState.advancePC, CpuState.setPC, CpuState.writeReg64, CpuState.writeReg32,
      CpuState.writeReg, CpuState.writeVReg128, CpuState.writeVReg64, CpuState.writeVReg32,
      CpuState.setPState, CpuState.setFpsr, CpuState.orFpsr, CpuState.setDit,
      CpuState.setStatus, CpuState.setMem, CpuState.stepExclOracle,
      mem_simdLoadRegs, mem_applySimdResult, mem_applySimdSatResult,
      mem_ite_state, perm_ite_mem, perm_ite_pair_fst,
      perm_simdStoreRegs, perm_writeSimdSized, perm_writeSized,
      perm_write64, perm_write32, perm_write16, perm_write8,
      perm_execSveInst,
      ite_self]
  all_goals
    repeat (first
      | rfl
      | (split <;> try simp only [mem_applySimdSatResult, perm_writeSimdSized, perm_writeSized]))

private theorem step_noSyscalls_preserves_perm {s s' : State}
    (hstep : Step Program.noSyscalls s s') (a : BitVec 64) :
    s'.mem.perm a = s.mem.perm a := by
  cases hstep with
  | exec _ _ _ => exact execInstPure_mem_perm _ s a
  | exec_svc _ _ hsvc =>
    rcases hsvc with ⟨r, sve', hr, _, hs'⟩
    simp only [Program.noSyscalls, Program.pureWithSvc, CpuProgram.ofSvc,
      Syscall.none, Syscall.dispatch, List.find?_nil] at hr
    subst hr hs'
    unfold wrapSvcState CpuState.setStatus
    simp only [ite_self]
  | halt_unmapped _ _ => rfl

private theorem spliceCopiesFold_preserves_perm_pc_status {addrState s s' : State}
    {copies : List SliceCopy} {bs : List (BitVec 8)}
    (hsp : copies.foldlM (fun acc c =>
      if 0 < c.len && c.srcOff + c.len ≤ bs.length then
        c.loc.writeAt? addrState acc ((bs.drop c.srcOff).take c.len)
      else none) s = some s') :
    (∀ a, s'.mem.perm a = s.mem.perm a) ∧ s'.pc = s.pc ∧ s'.status = s.status := by
  induction copies generalizing s with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hsp
    subst hsp
    exact ⟨fun _ => rfl, rfl, rfl⟩
  | cons c rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hsp
    by_cases hlen : (0 < c.len && c.srcOff + c.len ≤ bs.length) = true
    · simp only [hlen, ↓reduceIte] at hsp
      cases hw : c.loc.writeAt? addrState s ((bs.drop c.srcOff).take c.len) with
      | none => rw [hw] at hsp; cases hsp
      | some sm =>
        rw [hw] at hsp
        have hstep : (∀ a, sm.mem.perm a = s.mem.perm a) ∧ sm.pc = s.pc ∧ sm.status = s.status := by
          cases hloc : c.loc with
          | gpr idx =>
            rw [hloc] at hw; unfold ByteLoc.writeAt? at hw; dsimp only at hw
            split at hw
            · injection hw with hsm; subst hsm; exact ⟨fun _ => rfl, rfl, rfl⟩
            · cases hw
          | vreg idx =>
            rw [hloc] at hw; unfold ByteLoc.writeAt? at hw; dsimp only at hw
            split at hw
            · injection hw with hsm; subst hsm; exact ⟨fun _ => rfl, rfl, rfl⟩
            · cases hw
          | memReg _ _ =>
            rw [hloc] at hw; unfold ByteLoc.writeAt? at hw; dsimp only at hw
            split at hw
            · injection hw with hsm; subst hsm
              exact ⟨fun a => perm_writeBytes s.mem _ _ a, rfl, rfl⟩
            · cases hw
        have hrest := ih hsp
        exact ⟨fun a => (hrest.1 a).trans (hstep.1 a),
               hrest.2.1.trans hstep.2.1, hrest.2.2.trans hstep.2.2⟩
    · simp [hlen] at hsp

private theorem spliceCopies?_preserves_perm_pc_status {s s' : State}
    {copies : List SliceCopy} {bs : List (BitVec 8)}
    (hsp : spliceCopies? s copies bs = some s') :
    (∀ a, s'.mem.perm a = s.mem.perm a) ∧ s'.pc = s.pc ∧ s'.status = s.status := by
  unfold spliceCopies? at hsp
  split at hsp
  · cases hsp
  · exact spliceCopiesFold_preserves_perm_pc_status hsp

/-! ### Exact Step-Count Invariant via `.pc` Event Counting -/

private def isPcEffect : Effect → Bool
  | .pc _ => true
  | _ => false

private def pcCount (tr : List Effect) : Nat :=
  (tr.filter isPcEffect).length

private theorem pcCount_append (xs ys : List Effect) :
    pcCount (xs ++ ys) = pcCount xs + pcCount ys := by
  simp only [pcCount, List.filter_append, List.length_append]

private theorem pcCount_filter_isNotNonDit (xs : List Effect) :
    pcCount (xs.filter isNotNonDit) = pcCount xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [pcCount, List.filter, isNotNonDit, isPcEffect, List.length_cons] at ih ⊢ <;>
      omega

private theorem pcCount_iovTransferEvents (isRead : Bool) (iovs : List (BitVec 64 × BitVec 64))
    (rem : Nat) : pcCount (iovTransferEvents (DivW := RegWidth) isRead iovs rem) = 0 := by
  induction iovs generalizing rem with
  | nil =>
    cases rem <;> rfl
  | cons p rest ih =>
    rcases p with ⟨base, len⟩
    cases rem with
    | zero => rfl
    | succ r =>
      unfold iovTransferEvents
      dsimp only
      by_cases h0 : min len.toNat (r + 1) > 0
      · simp only [h0, ↓reduceIte, pcCount_append]
        have h1 : pcCount [if isRead = true then Effect.memWrite base (min len.toNat (r + 1))
                            else Effect.memRead base (min len.toNat (r + 1))] = 0 := by
          cases isRead <;> rfl
        rw [h1, Nat.zero_add]
        exact ih _
      · simp only [h0, ↓reduceIte, List.nil_append]
        exact ih _

private theorem pcCount_linuxSvcEffects (s s' : State) :
    pcCount (linuxSvcEffects s s') = 0 := by
  unfold linuxSvcEffects
  cases s'.status <;> dsimp only
  · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      simp only [pcCount, List.filter, List.filter_append, List.length_append, List.length_nil,
        isPcEffect, Nat.add_zero, Nat.zero_add] <;>
      repeat (first
        | rfl
        | exact pcCount_iovTransferEvents _ _ _
        | (split <;> simp only [List.filter, List.filter_append, List.length_append,
            List.length_nil, isPcEffect, Nat.add_zero]))
  · rfl
  · split <;> rfl
  · split <;>
      repeat (first
        | rfl
        | (split <;> simp only [pcCount, List.filter, List.filter_append, List.length_append,
            List.length_nil, isPcEffect, Nat.add_zero, Nat.zero_add]))
  · rfl
  · rfl
  · rfl

private theorem pcCount_filterMap_no_pc {α : Type} (xs : List α)
    (f : α → Option Effect)
    (h : ∀ x e, f x = some e → isPcEffect e = false) :
    pcCount (xs.filterMap f) = 0 := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih
    | some e =>
      simp only [pcCount, List.filter, h a e hf]
      exact ih

private theorem pcCount_instEffectsBase (s s' : State) (inst : Instr) :
    pcCount (instEffectsBase s s' inst) = 0 := by
  cases inst with
  | sve op =>
    cases op <;> first
    | rfl
    | (dsimp only [instEffectsBase]; split <;> first
        | rfl
        | (dsimp only [pcCount, List.filter, isPcEffect];
           exact pcCount_filterMap_no_pc _ _ (fun _ _ hf => by
             repeat (first | (cases hf; rfl) | cases hf | split at hf))))
    | (dsimp only [instEffectsBase, pcCount, List.filter, isPcEffect];
       exact pcCount_filterMap_no_pc _ _ (fun _ _ hf => by
         repeat (first | (cases hf; rfl) | cases hf | split at hf)))
  | _ =>
    simp only [instEffectsBase]
    repeat (first
      | rfl
      | exact pcCount_linuxSvcEffects s s'
      | split
      | simp only [pcCount, List.filter, isPcEffect, List.length_nil, List.filter_append,
          List.length_append, Nat.add_zero, List.zero_add])

private theorem pcCount_instEffects (s s' : State) (inst : Instr) :
    pcCount (instEffects s s' inst) = 0 := by
  unfold instEffects
  dsimp only
  split
  · exact pcCount_instEffectsBase s s' inst
  · split
    · exact pcCount_instEffectsBase s s' inst
    · rw [pcCount_append, pcCount_instEffectsBase]
      rfl

private theorem pcCount_modelStepEffects (model : LeakageModel) (prog : Program) (s s' : State) :
    pcCount (model.stepEffects prog s s') = 1 := by
  have hbase : pcCount (Arm64.stepEffects prog s s') = 1 := by
    unfold Arm64.stepEffects
    cases prog.fetchMem s.mem s.pc with
    | none => rfl
    | some inst =>
      simp only [pcCount, List.filter, isPcEffect, List.length_cons]
      have h0 := pcCount_instEffects s s' inst
      unfold pcCount at h0
      omega
  cases model with
  | armFeatDit _ => exact hbase
  | armFeatDitPlusFmov _ =>
    unfold LeakageModel.stepEffects
    dsimp only
    split
    · rw [pcCount_filter_isNotNonDit]; exact hbase
    · exact hbase
  | classicCt =>
    unfold LeakageModel.stepEffects
    dsimp only
    rw [pcCount_filter_isNotNonDit]
    exact hbase

private theorem pcCount_forcedBranchEffects (model : LeakageModel) (s s' : State) (inst : Instr)
    (taken : Bool) :
    pcCount (forcedBranchEffects model s s' inst taken) = 1 := by
  unfold forcedBranchEffects
  cases model <;> dsimp only
  · split
    · rfl
    · split <;> rfl
  · split
    · rfl
    · split <;> rfl
  · rfl

private theorem pcCount_ctTrace?_some {tr t : List Effect} (h : ctTrace? tr = some t) :
    pcCount t = pcCount tr := by
  induction tr generalizing t with
  | nil =>
    cases h; rfl
  | cons e rest ih =>
    rw [ctTrace?_cons] at h
    cases he : ctEffect? e with
    | none => rw [he] at h; cases h
    | some e' =>
      cases hrest : ctTrace? rest with
      | none => rw [he, hrest] at h; cases h
      | some t' =>
        rw [he, hrest] at h
        cases h
        have his : isPcEffect e' = isPcEffect e := by
          cases e with
          | syscall ev =>
            cases ev with
            | write fd data ret =>
              cases data <;> simp [ctEffect?] at he <;> subst he <;> rfl
            | _ => simp [ctEffect?] at he; subst he; rfl
          | varTime => simp [ctEffect?] at he
          | _ => simp [ctEffect?] at he; subst he; rfl
        have ih' := ih hrest
        simp only [pcCount, List.filter, his] at ih' ⊢
        cases isPcEffect e <;> simp [ih']

private theorem stepsCounted_pcCount {model : LeakageModel} {prog : Program}
    {stop : State → Prop} {s sf : State} {tr : List Effect} {k : Nat}
    (hs : StepsCounted model prog stop s sf tr k) :
    pcCount tr = k := by
  induction hs with
  | done _ => rfl
  | step _ _ _ ih =>
    rw [pcCount_append, pcCount_modelStepEffects, ih]
    omega

/-! ### Simulator Soundness & Exact Step-Count Theorem -/

private theorem isSubroutineStop_iff (st0 s : State) :
    isSubroutineStop st0 s = true ↔ SubroutineStop st0 s := by
  unfold isSubroutineStop SubroutineStop Returned
  cases hs : s.status with
  | Running =>
    simp only [Bool.or_false, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨⟨h1, h2⟩, _⟩; exact Or.inl ⟨h1, h2, trivial⟩
    · rintro (⟨h1, h2, _⟩ | h | ⟨_, h⟩ | h)
      · exact ⟨⟨h1, h2⟩, rfl⟩
      · cases h
      · cases h
      · cases h
  | Panicked => simp
  | Exited _ => simp
  | OutOfMemory => simp
  | Halted =>
    simp only [Bool.or_false, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨_, h⟩; cases h
    · rintro (⟨_, _, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
  | Signaled _ =>
    simp only [Bool.or_false, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨_, h⟩; cases h
    · rintro (⟨_, _, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
  | Exception _ =>
    simp only [Bool.or_false, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨_, h⟩; cases h
    · rintro (⟨_, _, h⟩ | h | ⟨_, h⟩ | h) <;> cases h

private theorem stepNoSyscalls_spec {s : State} (hrun : s.status = .Running) :
    Step Program.noSyscalls s (stepNoSyscalls s) := by
  unfold stepNoSyscalls
  cases hf : Program.noSyscalls.fetchMem s.mem s.pc with
  | none => exact Step.halt_unmapped hrun hf
  | some inst =>
    by_cases hsvc : inst = .system false 0#16
    · subst hsvc
      simp only [beq_self_eq_true, ↓reduceIte]
      refine Step.exec_svc hrun hf ⟨s.setStatus (.Exception "unmodeled syscall (svc)"), s.sve, ?_, rfl, rfl⟩
      simp [Program.noSyscalls, Program.pureWithSvc, CpuProgram.ofSvc, Syscall.none,
        Syscall.dispatch]
    · have hne : (inst == .system false 0#16) = false := beq_false_of_ne hsvc
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact Step.exec hrun hf hsvc

/-- Return-address non-executability condition: misaligned or at least one byte in `[addr, addr + 4)`
    lacks execute permission (`(m.perm a).x = false`). Purely a function of `m.perm`, hence
    invariant across every pure instruction step and `ByteLoc` splice. -/
def NonExecAddr (m : Memory) (addr : BitVec 64) : Prop :=
  addr.toNat % 4 ≠ 0 ∨ ∃ i < 4, (m.perm (addr + BitVec.ofNat 64 i)).x = false

private theorem allPerm_false_of_exists {m : Memory} {p : Option Perm → Bool}
    {addr : BitVec 64} {n : Nat}
    (hex : ∃ i < n, p (m.perm (addr + BitVec.ofNat 64 i)) = false) :
    m.allPerm p addr n = false := by
  induction n generalizing addr with
  | zero => rcases hex with ⟨_, hi, _⟩; omega
  | succ n ih =>
    rcases hex with ⟨i, hi, hp⟩
    unfold Mem.allPerm
    cases i with
    | zero =>
      simp only [BitVec.add_zero] at hp
      simp only [hp, Bool.false_and]
    | succ i' =>
      have haddr : addr + 1#64 + BitVec.ofNat 64 i' = addr + BitVec.ofNat 64 (i' + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      have hrest := ih (addr := addr + 1#64) ⟨i', by omega, by rwa [haddr]⟩
      simp only [hrest, Bool.and_false]

private theorem nonExecAddr_fetchMem_none {prog : Program} {m : Memory} {addr : BitVec 64}
    (hne : NonExecAddr m addr) :
    prog.fetchMem m addr = none := by
  unfold CpuProgram.fetchMem
  rcases hne with halign | hex
  · split
    · rfl
    · contradiction
  · split
    · rfl
    · have hce : m.canExec addr 4 = false := allPerm_false_of_exists hex
      simp only [hce, Bool.not_false, ↓reduceIte]

private theorem nonExecAddr_of_perm_eq {m₁ m₂ : Memory} {addr : BitVec 64}
    (hperm : ∀ a, m₂.perm a = m₁.perm a) (hne : NonExecAddr m₁ addr) :
    NonExecAddr m₂ addr := by
  rcases hne with halign | ⟨i, hi, hp⟩
  · exact Or.inl halign
  · exact Or.inr ⟨i, hi, by rwa [hperm]⟩

private theorem simNoSyscallsLoop_sound_of_declassReaches
    {model : LeakageModel} {sites : CutMap} {done : State → List Effect → Prop}
    {st0 s : State} {vs : List Declass} {acc trace : List Effect}
    (hdone_stop : ∀ sf₀ tr₀, done sf₀ tr₀ → SubroutineStop st0 sf₀)
    (hdone_tr : ∀ sf₀ tr₀, done sf₀ tr₀ → ctTrace? tr₀ = some trace)
    (hreach : DeclassReaches model EnvModel.noSyscalls () sites true done vs s acc)
    (hne : NonExecAddr s.mem (st0.readReg64 Reg.lr)) :
    ∀ (steps fuel : Nat),
      pcCount acc + fuel ≥ pcCount trace →
      simNoSyscallsLoop model sites st0 fuel vs s acc steps =
        some (trace, steps + (pcCount trace - pcCount acc)) := by
  induction hreach with
  | here hdone =>
    intro steps fuel _
    have hstop : isSubroutineStop st0 _ = true := (isSubroutineStop_iff st0 _).2 (hdone_stop _ _ hdone)
    have htr := hdone_tr _ _ hdone
    have hpc : pcCount trace = pcCount _ := pcCount_ctTrace?_some htr
    unfold simNoSyscallsLoop
    simp only [hstop, ↓reduceIte, List.isEmpty_nil, htr, hpc, Nat.sub_self, Nat.add_zero]
  | stepNormal hrun hnoCut hprog hnext ih =>
    rename_i leaks s acc
    intro steps fuel hfuel
    have hnotStop : isSubroutineStop st0 s = false := by
      cases hst : isSubroutineStop st0 s with
      | false => rfl
      | true =>
        exfalso
        have hsub := (isSubroutineStop_iff st0 s).1 hst
        have hret : Returned st0 s := by
          rcases hsub with hr | hp | ⟨_, he⟩ | ho
          · exact hr
          · rw [hrun] at hp; cases hp
          · rw [hrun] at he; cases he
          · rw [hrun] at ho; cases ho
        have hnone : Program.noSyscalls.fetchMem s.mem s.pc = none := by
          rw [hret.1]; exact nonExecAddr_fetchMem_none hne
        have hhalt := hnext { s with status := .Halted } (Step.halt_unmapped hrun hnone)
        cases hhalt with
        | here hd =>
          rcases hdone_stop _ _ hd with ⟨_, _, hst'⟩ | hp | ⟨_, he⟩ | ho
          · cases hst'
          · cases hp
          · cases he
          · cases ho
        | stepNormal hrun' _ _ _ => cases hrun'
        | stepValue hrun' _ _ _ _ => cases hrun'
        | stepBranch hrun' _ _ _ _ _ => cases hrun'
    have hstep := stepNoSyscalls_spec hrun
    have hne' := nonExecAddr_of_perm_eq (step_noSyscalls_preserves_perm hstep) hne
    have hpc1 : pcCount (acc ++ model.stepEffects Program.noSyscalls s (stepNoSyscalls s)) =
        pcCount acc + 1 := by
      rw [pcCount_append, pcCount_modelStepEffects]
    have hle : pcCount acc + 1 ≤ pcCount trace := by
      have ⟨suf, hsuf⟩ := dummy_prefix_ctTrace?_head2 hdone_tr (hnext _ hstep)
      have hct := pcCount_ctTrace?_some hsuf
      rw [pcCount_append, pcCount_append] at hct
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hct
      rw [pcCount_modelStepEffects] at hct
      omega
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold simNoSyscallsLoop
      simp only [hnotStop, Bool.false_eq_true, ↓reduceIte, hrun, hnoCut]
      have hpc1' : pcCount (acc ++ model.stepEffects EnvModel.noSyscalls.prog s (stepNoSyscalls s)) =
          pcCount acc + 1 := hpc1
      have hrec := ih (stepNoSyscalls s) hstep hne' (steps + 1) fuel' (by rw [hpc1']; omega)
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hrec
      rw [hpc1] at hrec
      rw [hrec]
      exact congrArg (fun n => some (trace, n)) (by omega)
  | stepValue hrun hcut hact hprog hnext ih =>
    rename_i bs rest s sCut acc copies
    simp only [↓reduceIte] at hact
    intro steps fuel hfuel
    have ⟨hpermCut, hpcCut, hstCut⟩ := spliceCopies?_preserves_perm_pc_status hact
    have hneCut := nonExecAddr_of_perm_eq hpermCut hne
    have hnotStop : isSubroutineStop st0 s = false := by
      cases hst : isSubroutineStop st0 s with
      | false => rfl
      | true =>
        exfalso
        have hsub := (isSubroutineStop_iff st0 s).1 hst
        have hret : Returned st0 s := by
          rcases hsub with hr | hp | ⟨_, he⟩ | ho
          · exact hr
          · rw [hrun] at hp; cases hp
          · rw [hrun] at he; cases he
          · rw [hrun] at ho; cases ho
        have hnone : Program.noSyscalls.fetchMem sCut.mem sCut.pc = none := by
          rw [hpcCut, hret.1]; exact nonExecAddr_fetchMem_none hneCut
        have hhalt := hnext { sCut with status := .Halted }
          (Step.halt_unmapped (hstCut.trans hrun) hnone)
        cases hhalt with
        | here hd =>
          rcases hdone_stop _ _ hd with ⟨_, _, hst'⟩ | hp | ⟨_, he⟩ | ho
          · cases hst'
          · cases hp
          · cases he
          · cases ho
        | stepNormal hrun' _ _ _ => cases hrun'
        | stepValue hrun' _ _ _ _ => cases hrun'
        | stepBranch hrun' _ _ _ _ _ => cases hrun'
    have hstep := stepNoSyscalls_spec (hstCut.trans hrun)
    have hne' := nonExecAddr_of_perm_eq (step_noSyscalls_preserves_perm hstep) hneCut
    have hpc1 : pcCount (acc ++ model.stepEffects Program.noSyscalls sCut (stepNoSyscalls sCut)) =
        pcCount acc + 1 := by
      rw [pcCount_append, pcCount_modelStepEffects]
    have hle : pcCount acc + 1 ≤ pcCount trace := by
      have ⟨suf, hsuf⟩ := dummy_prefix_ctTrace?_head2 hdone_tr (hnext _ hstep)
      have hct := pcCount_ctTrace?_some hsuf
      rw [pcCount_append, pcCount_append] at hct
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hct
      rw [pcCount_modelStepEffects] at hct
      omega
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold simNoSyscallsLoop
      simp only [hnotStop, Bool.false_eq_true, ↓reduceIte, hrun, hcut, hact]
      have hpc1' : pcCount (acc ++ model.stepEffects EnvModel.noSyscalls.prog sCut (stepNoSyscalls sCut)) =
          pcCount acc + 1 := hpc1
      have hrec := ih (stepNoSyscalls sCut) hstep hne' (steps + 1) fuel' (by rw [hpc1']; omega)
      simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hrec
      rw [hpc1] at hrec
      rw [hrec]
      exact congrArg (fun n => some (trace, n)) (by omega)
  | stepBranch hrun hcut hfetch hbr hchk hnx ih =>
    rename_i b rest s acc invert actual inst offset
    intro steps fuel hfuel
    simp only [EnvModel.noSyscalls, EnvModel.ofProgram] at hfetch
    have hnotStop : isSubroutineStop st0 s = false := by
      cases hst : isSubroutineStop st0 s with
      | false => rfl
      | true =>
        exfalso
        have hsub := (isSubroutineStop_iff st0 s).1 hst
        have hret : Returned st0 s := by
          rcases hsub with hr | hp | ⟨_, he⟩ | ho
          · exact hr
          · rw [hrun] at hp; cases hp
          · rw [hrun] at he; cases he
          · rw [hrun] at ho; cases ho
        have hnone : Program.noSyscalls.fetchMem s.mem s.pc = none := by
          rw [hret.1]; exact nonExecAddr_fetchMem_none hne
        rw [hnone] at hfetch
        cases hfetch
    have hne' : NonExecAddr
        (if (b != invert) = true then s.setPC (s.pc + offset) else s.advancePC).mem
        (st0.readReg64 Reg.lr) := by
      split <;> exact hne
    have hpc1 : pcCount (acc ++ forcedBranchEffects model s
        (if (b != invert) = true then s.setPC (s.pc + offset) else s.advancePC)
        inst (b != invert)) = pcCount acc + 1 := by
      rw [pcCount_append, pcCount_forcedBranchEffects]
    have hle : pcCount acc + 1 ≤ pcCount trace := by
      have ⟨suf, hsuf⟩ := dummy_prefix_ctTrace?_head2 hdone_tr hnx
      have hct := pcCount_ctTrace?_some hsuf
      rw [pcCount_append, pcCount_append, pcCount_forcedBranchEffects] at hct
      omega
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold simNoSyscallsLoop
      simp only [hnotStop, Bool.false_eq_true, ↓reduceIte, hrun, hcut, hfetch, hbr]
      have hrec := ih hne' (steps + 1) fuel' (by rw [hpc1]; omega)
      rw [hpc1] at hrec
      rw [hrec]
      exact congrArg (fun n => some (trace, n)) (by omega)

private theorem stepsCounted_preserves_perm {model : LeakageModel} {stop : State → Prop}
    {s sf : State} {tr : List Effect} {k : Nat}
    (hs : StepsCounted model Program.noSyscalls stop s sf tr k) (a : BitVec 64) :
    sf.mem.perm a = s.mem.perm a := by
  induction hs with
  | done _ => rfl
  | step _ hstep _ ih => exact ih.trans (step_noSyscalls_preserves_perm hstep a)

/-- **Standalone executable step-bounded simulator theorem:**
    For any subroutine satisfying `subroutine_ct_declass_with` under `EnvModel.noSyscalls`, there
    exists a single static `sites : CutMap` (independent of `cenv`, `loc`, `p`, `s`, `s₀`) such
    that for every valid real execution `StepsCounted` terminating in `k` instruction steps with
    projected trace `ctTrace? tr = some t_real` (at a non-executable return address `cenv.lr`),
    and for EVERY dummy entry state `st₀` (with non-executable `cenv.lr`), running the computable
    simulator `simNoSyscalls model sites st₀ (leak p s) fuel` — which NEVER receives the real
    secret `s` — reproduces the EXACT projected trace `t_real` in the EXACT same number of
    instruction steps `k` for every `fuel ≥ k`. -/
theorem simNoSyscalls_exact_step_bounded
    {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : Spec (Layout × Sigma Sec)}
    {leak : (p : Pub) → Sec p → List Declass}
    {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model EnvModel.noSyscalls abi codeLoaded entry_pc
             validLayout spec leak entryInv) :
    ∃ (sites : CutMap),
      ∀ (cenv : CallEnv) (loc : Layout) (p : Pub),
        validLayout cenv.sp loc p →
        ∀ (s s₀ : Sec p) (R R₀ : SepProp) (st st₀ sf : State)
          (tr t_real : List Effect) (k : Nat),
          CtEntryOk model codeLoaded entry_pc entryInv cenv st →
          (st.mem ⊨ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
          NonExecAddr st.mem cenv.lr →
          CtEntryOk model codeLoaded entry_pc entryInv cenv st₀ →
          (st₀.mem ⊨ spec.pre (loc, ⟨p, s₀⟩) st₀ ∗ R₀) →
          NonExecAddr st₀.mem cenv.lr →
          StepsCounted model Program.noSyscalls (SubroutineStop st) st sf tr k →
          ctTrace? tr = some t_real →
          ∀ (fuel : Nat), fuel ≥ k →
            simNoSyscalls model sites st₀ (leak p s) fuel = some (t_real, k) := by
  rcases hct with ⟨sites, hall⟩
  refine ⟨sites, ?_⟩
  intro cenv loc p hlay s s₀ R R₀ st st₀ sf tr t_real k hok hpre hne_st hok₀ hpre₀ hne_st0 hsteps htr fuel hfuel
  have ⟨trace, _, _, hreal, hdummy⟩ := hall () trivial cenv () loc p hlay (leak p s) ⟨s, rfl⟩
  have hrReal := hreal s R st rfl hok rfl hpre
  have hlr_st : st.readReg64 Reg.lr = cenv.lr := congrArg CallEnv.lr hok.2.1
  have hlr_st0 : st₀.readReg64 Reg.lr = cenv.lr := congrArg CallEnv.lr hok₀.2.1
  have hperm_st : ∀ a, sf.mem.perm a = st.mem.perm a :=
    stepsCounted_preserves_perm hsteps
  have hnoex_st : Returned st sf → Program.noSyscalls.fetchMem sf.mem sf.pc = none := by
    intro hret
    rw [hret.1, hlr_st]
    exact nonExecAddr_fetchMem_none (nonExecAddr_of_perm_eq hperm_st hne_st)
  have hdoneReal := declassReaches_real_agrees_with_stepsCounted
    (fun _ _ hd => subroutineOutcomeWith_stop hd.1) hrReal hsteps hnoex_st
  simp only [List.nil_append] at hdoneReal
  have ht_eq : trace = t_real := by
    rw [hdoneReal.2.2.2] at htr
    exact Option.some.inj htr
  have hpc_trace : pcCount trace = k := by
    have h1 := pcCount_ctTrace?_some hdoneReal.2.2.2
    have h2 := stepsCounted_pcCount hsteps
    omega
  have hrDummy := hdummy s₀ R₀ st₀ hok₀ rfl hpre₀
  have hpcNil : pcCount [] = 0 := rfl
  have hsim := simNoSyscallsLoop_sound_of_declassReaches
    (fun _ _ hd => hd.1) (fun _ _ hd => hd.2.2.2) hrDummy
    (by rwa [hlr_st0]) 0 fuel (by rw [hpcNil, Nat.zero_add]; omega)
  unfold simNoSyscalls
  rw [hsim, hpc_trace, ht_eq, hpcNil, Nat.sub_zero, Nat.zero_add]

/-- Companion boundary witness: under the current `Specs.Dsl.Ct`, `CallEnvOk` allows
    `cenv.lr = entry_pc` (an executable return address). At such a state `isSubroutineStop st₀ st₀`
    already holds at step 0, so `simNoSyscalls` stops immediately with `([], 0)` rather than
    executing the subroutine body — demonstrating why `NonExecAddr` (or forbidding executable `lr`
    in `CallEnvOk` / enforcing first-stop in `DeclassReaches`) is necessary for exact simulation. -/
theorem simNoSyscalls_early_stop_when_lr_eq_entry :
    let cenv : CallEnv := { sp := 0x7000#64, lr := codeBase, tpidrEl0 := 0#64, dit := true, exclFails := [] }
    let st₀ := mkEntryState cenv codeBase RegFile.empty (mkCodeMem codeBase ditBeforeSecretBytes)
    (LeakageModel.armFeatDit .callerEnabled).CallEnvOk cenv ∧
    CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded codeBase ditBeforeSecretBytes)
      codeBase WellFormedEntry cenv st₀ ∧
    simNoSyscalls (.armFeatDit .callerEnabled) [] st₀ [] 10 = some ([], 0) := by
  refine ⟨⟨by decide, rfl⟩, mkEntryState_ctEntryOk (by decide) rfl (by decide) (by decide), ?_⟩
  let cenv : CallEnv := { sp := 0x7000#64, lr := codeBase, tpidrEl0 := 0#64, dit := true, exclFails := [] }
  let st₀ := mkEntryState cenv codeBase RegFile.empty (mkCodeMem codeBase ditBeforeSecretBytes)
  have hstop : isSubroutineStop st₀ st₀ = true := by
    unfold isSubroutineStop
    simp only [st₀, mkEntryState, CpuState.readReg64, RegFile.read, RegFile.write]
    decide
  unfold simNoSyscalls simNoSyscallsLoop
  rw [hstop]
  rfl

end ProofLib.Testing.Effects.LeakCorpusTests
