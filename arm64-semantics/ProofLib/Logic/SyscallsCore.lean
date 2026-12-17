/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.Core

/-!
# Architecture-Neutral Persistent-Code-Context Syscall Combinators (`ProofLib.Logic.SyscallsCore`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Core`, zero ISA-specific
  and zero `Iris` imports).
- **Purpose**: Defines the opaque separation-logic `SyscallArch` interface and reusable
  persistent-code-context continuation combinators over any `[IpmLogic Prop_] [SyscallArch Prop_]`
  instance (`or_in_ctx`, `exists_in_ctx`, `pure_in_ctx`, `step_code_in_ctx`,
  `step_syscall_in_ctx`, `step_syscall_halt_in_ctx`, `step_syscall_disj_in_ctx`,
  `step_syscall_exists_in_ctx`, `step_syscall_exists_pure_in_ctx`, and
  `step_syscall_disj_exists_pure_in_ctx`), shared across target architectures.
-/

set_option autoImplicit false

public section

namespace AtomSep

/-- Architecture-generic interface for persistent-code-context syscall Hoare rules over an opaque
    separation-logic proposition `Prop_`. Instantiated by concrete ISA backends (such as AArch64
    `AtomSep.SepProp`) so generic continuation combinators (`step_code_in_ctx`, `or_in_ctx`,
    `exists_in_ctx`, `pure_in_ctx`, and shared syscall wrappers) are proved once. -/
class SyscallArch (Prop_ : Type) [AtomSep.IPM.IpmLogic Prop_] where
  /-- Per-run configuration (e.g., `ProcessOutcome → Prop` on AArch64). -/
  Cfg : Type
  /-- Architectural register bank (e.g., `MachineRegs` on AArch64). -/
  Regs : Type
  /-- Code-execution Hoare judgment at `pc`. -/
  reaches : Cfg → BitVec 64 → Prop_ → (BitVec 64 → Prop_) → Prop
  /-- Byte-slice read-execute code ownership. -/
  codeAt : BitVec 64 → List (BitVec 8) → Prop_
  /-- Architectural register-bank ownership. -/
  regsOwn : Regs → Prop_
  /-- Canonical syscall instruction byte sequence (`leBytes32 0xd4000001#32` vs `[0x0F, 0x05]`). -/
  syscallBytes : List (BitVec 8)
  /-- Syscall instruction length in bytes (e.g., `4` on AArch64). -/
  syscallInsnLen : BitVec 64
  /-- Register bank after a normal-returning syscall at `pc` returning `ret`. -/
  afterRet : Regs → BitVec 64 → BitVec 64 → Regs
  /-- Structural Hoare rules for `reaches`. -/
  reaches_frame : ∀ {cfg : Cfg} {pc : BitVec 64} {P F : Prop_} {post : BitVec 64 → Prop_},
    reaches cfg pc P post →
    reaches cfg pc (AtomSep.IPM.IpmLogic.sepConj P F)
      (fun pc' => AtomSep.IPM.IpmLogic.sepConj (post pc') F)
  reaches_trans : ∀ {cfg : Cfg} {pc : BitVec 64} {P : Prop_} {mid post : BitVec 64 → Prop_},
    reaches cfg pc P mid →
    (∀ pc', reaches cfg pc' (mid pc') post) →
    reaches cfg pc P post
  reaches_mono_pre : ∀ {cfg : Cfg} {pc : BitVec 64} {P P' : Prop_} {post : BitVec 64 → Prop_},
    AtomSep.IPM.IpmLogic.Entails P' P →
    reaches cfg pc P post →
    reaches cfg pc P' post
  reaches_mono_post : ∀ {cfg : Cfg} {pc : BitVec 64} {P : Prop_} {post post' : BitVec 64 → Prop_},
    (∀ pc', AtomSep.IPM.IpmLogic.Entails (post pc') (post' pc')) →
    reaches cfg pc P post →
    reaches cfg pc P post'
  reaches_pure_left : ∀ {φ : Prop} {cfg : Cfg} {pc : BitVec 64} {P : Prop_} {post : BitVec 64 → Prop_},
    (φ → reaches cfg pc P post) →
    reaches cfg pc (AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.pure φ) P) post
  reaches_exists_left : ∀ {α : Type} {cfg : Cfg} {pc : BitVec 64} {Φ : α → Prop_} {post : BitVec 64 → Prop_},
    (∀ x : α, reaches cfg pc (Φ x) post) →
    reaches cfg pc (AtomSep.IPM.IpmLogic.sepExistsT Φ) post
  reaches_or_left : ∀ {cfg : Cfg} {pc : BitVec 64} {P1 P2 : Prop_} {post : BitVec 64 → Prop_},
    reaches cfg pc P1 post →
    reaches cfg pc P2 post →
    reaches cfg pc (AtomSep.IPM.IpmLogic.sepOr P1 P2) post

end AtomSep

namespace AtomSep.SyscallArch

open AtomSep.IPM

section Combinators

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Duplicate a persistent context `ctx` and extract an entailed resource `Q` from it:
    `ctx = Q ∗ ctx`. -/
theorem extract_pers_eq {ctx Q : Prop_}
    (hpers : L.Persistent ctx) (h : L.Entails ctx Q) :
    ctx = L.sepConj Q ctx := by
  have hdup : ctx = L.sepConj ctx ctx := by
    simpa only [L.pers_eq_self ctx hpers] using L.pers_dup_box ctx
  exact L.entails_antisymm
    (L.entails_trans (IpmLogic.entails_of_eq hdup) (IpmLogic.sepConj_mono_left ctx h))
    (IpmLogic.sepConj_elim_right Q ctx)

variable [A : SyscallArch Prop_]

/-- Eliminate a separating disjunction `L.sepOr P1 P2` inside a framed context
    `ctx ∗ (P1 ∨ P2) ∗ R`. -/
theorem or_in_ctx {cfg : A.Cfg} {pc : BitVec 64}
    {ctx P1 P2 R : Prop_} {post : BitVec 64 → Prop_}
    (h1 : A.reaches cfg pc (L.sepConj ctx (L.sepConj P1 R)) post)
    (h2 : A.reaches cfg pc (L.sepConj ctx (L.sepConj P2 R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj (L.sepOr P1 P2) R)) post := by
  rw [IpmLogic.sepConj_left_comm ctx (L.sepOr P1 P2) R, L.sepOr_sepConj_left]
  refine A.reaches_or_left ?_ ?_
  · rw [IpmLogic.sepConj_left_comm P1 ctx R]; exact h1
  · rw [IpmLogic.sepConj_left_comm P2 ctx R]; exact h2

/-- Eliminate a `Type`-level separating existential inside `ctx ∗ (∃ x, Φ x) ∗ R`. -/
theorem exists_in_ctx {α : Type} {cfg : A.Cfg} {pc : BitVec 64}
    {ctx R : Prop_} {Φ : α → Prop_} {post : BitVec 64 → Prop_}
    (h : ∀ x : α, A.reaches cfg pc (L.sepConj ctx (L.sepConj (Φ x) R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj (L.sepExistsT Φ) R)) post := by
  rw [IpmLogic.sepConj_left_comm ctx (L.sepExistsT Φ) R, L.sepExistsT_sepConj_left]
  refine A.reaches_exists_left fun x => ?_
  rw [IpmLogic.sepConj_left_comm (Φ x) ctx R]
  exact h x

/-- Eliminate a pure assertion inside `ctx ∗ (⌜φ⌝ ∗ P) ∗ R`. -/
theorem pure_in_ctx {φ : Prop} {cfg : A.Cfg} {pc : BitVec 64}
    {ctx P R : Prop_} {post : BitVec 64 → Prop_}
    (h : φ → A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj (L.sepConj (L.pure φ) P) R)) post := by
  rw [IpmLogic.sepConj_left_comm ctx (L.sepConj (L.pure φ) P) R, L.sepConj_assoc,
      IpmLogic.sepConj_left_comm P ctx R]
  exact A.reaches_pure_left h

/-- Generic persistent-code-context sequencing combinator for any single-exit `reaches` step
    executing `codeBs` at `pc` and advancing to `nextPc`. -/
theorem step_code_in_ctx {cfg : A.Cfg} {pc nextPc : BitVec 64}
    {ctx P Q R : Prop_} {codeBs : List (BitVec 8)} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc codeBs))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc codeBs) P)
      (fun pc' => L.sepConj (L.pure (pc' = nextPc)) Q))
    (hcont : A.reaches cfg nextPc (L.sepConj ctx (L.sepConj Q R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post := by
  have hpre : L.sepConj ctx (L.sepConj P R) =
      L.sepConj (L.sepConj (A.codeAt pc codeBs) P) (L.sepConj ctx R) := by
    conv => lhs; rw [extract_pers_eq hpers hcode]
    rw [L.sepConj_assoc, IpmLogic.sepConj_left_comm ctx P R, ← L.sepConj_assoc]
  rw [hpre]
  refine A.reaches_trans (A.reaches_frame (F := L.sepConj ctx R) hstep) fun pc' => ?_
  rw [L.sepConj_assoc, IpmLogic.sepConj_left_comm Q ctx R]
  exact A.reaches_pure_left fun heq => heq ▸ hcont

/-- Specialization of `step_code_in_ctx` for a normal-returning syscall instruction at `pc`
    advancing to `pc + A.syscallInsnLen`. -/
theorem step_syscall_in_ctx {cfg : A.Cfg} {pc : BitVec 64}
    {ctx P Q R : Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen)) Q))
    (hcont : A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj Q R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_code_in_ctx hpers hcode hstep hcont

/-- Persistent-code-context combinator for halting syscalls (`exit`, `exit_group`,
    `tkill_deliver`, `rt_sigprocmask_deliver`) whose `reaches` rule holds for arbitrary `post`. -/
theorem step_syscall_halt_in_ctx {cfg : A.Cfg} {pc : BitVec 64}
    {ctx P R : Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post := by
  have hpre : L.sepConj ctx (L.sepConj P R) =
      L.sepConj (L.sepConj (A.codeAt pc A.syscallBytes) P) (L.sepConj ctx R) := by
    conv => lhs; rw [extract_pers_eq hpers hcode]
    rw [L.sepConj_assoc, IpmLogic.sepConj_left_comm ctx P R, ← L.sepConj_assoc]
  rw [hpre]
  exact A.reaches_mono_post (fun _ => L.sepConj_elim_left _ _)
    (A.reaches_frame (F := L.sepConj ctx R) hstep)

/-- Persistent-code-context combinator for a syscall returning a 2-way disjunctive postcondition
    `Q1 ∨ Q2`, splitting directly into two caller continuations `hcont1` and `hcont2`. -/
theorem step_syscall_disj_in_ctx {cfg : A.Cfg} {pc : BitVec 64}
    {ctx P Q1 Q2 R : Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen)) (L.sepOr Q1 Q2)))
    (hcont1 : A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj Q1 R)) post)
    (hcont2 : A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj Q2 R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_in_ctx hpers hcode hstep (or_in_ctx hcont1 hcont2)

/-- Persistent-code-context combinator for a syscall returning an existential postcondition
    `∃ x, Φ x`, unpacking the witness directly into the caller continuation. -/
theorem step_syscall_exists_in_ctx {α : Type} {cfg : A.Cfg} {pc : BitVec 64}
    {ctx P R : Prop_} {Φ : α → Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen)) (L.sepExistsT Φ)))
    (hcont : ∀ x : α,
      A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj (Φ x) R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_in_ctx hpers hcode hstep (exists_in_ctx hcont)

/-- Persistent-code-context combinator for a syscall returning an existential postcondition
    paired with a pure side condition `∃ x, ⌜φ x⌝ ∗ Φ x`. -/
theorem step_syscall_exists_pure_in_ctx {α : Type} {cfg : A.Cfg} {pc : BitVec 64}
    {ctx P R : Prop_} {φ : α → Prop} {Φ : α → Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen))
        (L.sepExistsT fun x : α => L.sepConj (L.pure (φ x)) (Φ x))))
    (hcont : ∀ x : α, φ x →
      A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj (Φ x) R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_exists_in_ctx hpers hcode hstep fun x => pure_in_ctx (hcont x)

/-- Persistent-code-context combinator for a syscall returning either an existential+pure success
    branch `∃ x, ⌜φ x⌝ ∗ Q1 x` or a fallback/error branch `Q2` (matching `mmap` / `mremap`
    success-or-`ENOMEM`). -/
theorem step_syscall_disj_exists_pure_in_ctx {α : Type} {cfg : A.Cfg} {pc : BitVec 64}
    {ctx P Q2 R : Prop_} {φ : α → Prop} {Q1 : α → Prop_} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc A.syscallBytes))
    (hstep : A.reaches cfg pc (L.sepConj (A.codeAt pc A.syscallBytes) P)
      (fun pc' => L.sepConj (L.pure (pc' = pc + A.syscallInsnLen))
        (L.sepOr (L.sepExistsT fun x : α => L.sepConj (L.pure (φ x)) (Q1 x)) Q2)))
    (hcont1 : ∀ x : α, φ x →
      A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj (Q1 x) R)) post)
    (hcont2 : A.reaches cfg (pc + A.syscallInsnLen) (L.sepConj ctx (L.sepConj Q2 R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post :=
  step_syscall_disj_in_ctx hpers hcode hstep
    (exists_in_ctx fun x => pure_in_ctx (hcont1 x)) hcont2

end Combinators

end AtomSep.SyscallArch
